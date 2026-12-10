//! Sound WasmGC (`0xFB`) peephole & local type-refinement pass.
//!
//! Runs on raw function bodies alongside the core `i32`/`i64` window optimizer:
//!   1. `ref.i31; drop` -> `drop` (dead i31 boxing elimination)
//!   2. `i31.get_s; ref.i31` -> (empty) when operand is known non-null `(ref i31)`
//!   3. `i31.get_u; ref.i31` -> (empty) when operand is known non-null `(ref i31)`
//!   4. `local.get X; ref.cast T` -> `local.get X` when local X is already
//!      known to hold a `(ref T)` in the current basic block (from `struct.new T`
//!      or a prior `ref.cast T` into X).
//!   5. `struct.new T; ref.cast T` -> `struct.new T` (redundant cast on fresh struct)
//!   6. `ref.cast T; ref.cast T` -> `ref.cast T` (idempotent cast elimination)
//!   7. `ref.test T` on known non-null `(ref T)` -> `drop; i32.const 1`
//!   8. `ref.func $f; (return_)call_ref $T` -> `(return_)call $f` (direct beta-reduction)
//!   9. Immediate closure allocation + invocation:
//!      `ref.func $f; <env>; struct.new $C; local.tee $c; struct.get $C 1; <arg>;
//!       local.get $c; struct.get $C 0; (return_)call_ref $Fn1`
//!      -> `<env>; <arg>; (return_)call $f` when `$c` is dead after the call, or
//!      devirtualizes `local.get $c; struct.get $C 0; (return_)call_ref $Fn1` -> `(return_)call $f`.
//!  10. `local.get $x; ref.test (ref $T); i32.eqz; if; <err>; end; local.get $x; ref.cast (ref $T)`
//!      -> `block (result (ref $T)); local.get $x; br_on_cast 0 (ref null any) (ref $T);
//!          drop; <err>; unreachable; end` (`br_on_cast` fusion).
//!
//! Every rewritten module is still re-validated by `wasmparser::Validator`.

use std::collections::{HashMap, HashSet};
use wasmparser::{BinaryReader, FunctionBody, Operator};

#[derive(Clone, Default)]
struct ScopeFacts {
    /// Known concrete struct type for locals: local_idx -> (type_idx, non_null)
    ref_type: HashMap<u32, (u32, bool)>,
    /// Known funcref for locals: local_idx -> func_idx
    func_local: HashMap<u32, u32>,
    /// Known closure struct field-0 funcref: local_idx -> (struct_type_idx, func_idx)
    closure_fn: HashMap<u32, (u32, u32)>,
    /// Locals known to hold a non-null `(ref i31)`
    i31_non_null: HashSet<u32>,
}

impl ScopeFacts {
    fn clear(&mut self) {
        self.ref_type.clear();
        self.func_local.clear();
        self.closure_fn.clear();
        self.i31_non_null.clear();
    }

    fn invalidate_local(&mut self, local_index: u32) {
        self.ref_type.remove(&local_index);
        self.func_local.remove(&local_index);
        self.closure_fn.remove(&local_index);
        self.i31_non_null.remove(&local_index);
    }
}

struct ScopeFrame {
    facts: ScopeFacts,
    /// Locals written (`local.set` / `local.tee`) inside this structured block.
    /// Invalidated in the parent scope when this frame is popped at `End`.
    modified: HashSet<u32>,
}

/// Pre-scan a `loop` body (starting after `ops[loop_idx]`) up to its matching `End`
/// and return all locals written by `local.set` or `local.tee`.
fn collect_loop_modified_locals(
    ops: &[(usize, usize, Operator<'_>)],
    loop_idx: usize,
) -> HashSet<u32> {
    let mut modified = HashSet::new();
    let mut depth: usize = 1;
    let mut k = loop_idx + 1;
    while k < ops.len() && depth > 0 {
        match ops[k].2 {
            Operator::Block { .. }
            | Operator::Loop { .. }
            | Operator::If { .. }
            | Operator::TryTable { .. } => {
                depth += 1;
            }
            Operator::End => {
                depth -= 1;
            }
            Operator::LocalSet { local_index } | Operator::LocalTee { local_index } => {
                modified.insert(local_index);
            }
            _ => {}
        }
        k += 1;
    }
    modified
}

#[derive(Debug, Default, Clone, Copy)]
pub struct WasmGcStats {
    pub rewrites: usize,
    pub bytes_saved: usize,
}

fn encode_uleb128(mut v: u32, out: &mut Vec<u8>) {
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

fn encode_sleb128_i32(mut v: i32, out: &mut Vec<u8>) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if done {
            out.push(byte);
            break;
        } else {
            out.push(byte | 0x80);
        }
    }
}

fn is_pure_push_op(op: &Operator<'_>) -> bool {
    matches!(
        op,
        Operator::LocalGet { .. }
            | Operator::GlobalGet { .. }
            | Operator::RefNull { .. }
            | Operator::I32Const { .. }
            | Operator::I64Const { .. }
            | Operator::F32Const { .. }
            | Operator::F64Const { .. }
            | Operator::StructNewDefault { .. }
    )
}

fn is_branch_or_control(op: &Operator<'_>) -> bool {
    matches!(
        op,
        Operator::Block { .. }
            | Operator::Loop { .. }
            | Operator::If { .. }
            | Operator::Else
            | Operator::End
            | Operator::TryTable { .. }
            | Operator::Br { .. }
            | Operator::BrIf { .. }
            | Operator::BrTable { .. }
            | Operator::BrOnNull { .. }
            | Operator::BrOnNonNull { .. }
            | Operator::BrOnCast { .. }
            | Operator::BrOnCastFail { .. }
            | Operator::Return
            | Operator::ReturnCall { .. }
            | Operator::ReturnCallRef { .. }
    )
}

/// Inspect a function body (including local declarations) and apply sound
/// WasmGC peephole & redundant-cast eliminations.
///
/// Returns `(new_body, stats)`. If `stats.rewrites == 0`, returns the original
/// bytes untouched.
pub fn optimize_wasmgc_body(body: &[u8]) -> Result<(Vec<u8>, WasmGcStats), String> {
    optimize_wasmgc_body_with_locals(body, &[])
}

pub fn optimize_wasmgc_body_with_locals(
    body: &[u8],
    local_val_types: &[wasmparser::ValType],
) -> Result<(Vec<u8>, WasmGcStats), String> {
    let fb = FunctionBody::new(BinaryReader::new(body, 0));
    let mut r = fb.get_operators_reader().map_err(|e| e.to_string())?;
    let code_start = r.original_position();

    // Parse all operators with their byte spans [start, end)
    let mut ops: Vec<(usize, usize, Operator<'_>)> = Vec::new();
    while !r.eof() {
        let s = r.original_position();
        let op = r.read().map_err(|e| e.to_string())?;
        let e = r.original_position();
        ops.push((s, e, op));
    }

    // Precompute last `local.get` index per local for dead-closure elimination.
    let mut last_local_get: HashMap<u32, usize> = HashMap::new();
    for (idx, (_, _, op)) in ops.iter().enumerate() {
        if let Operator::LocalGet { local_index } = op {
            last_local_get.insert(*local_index, idx);
        }
    }

    // Collect patches as (byte_start, byte_end, replacement_bytes)
    let mut patches: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    // Dominator scope stack for structured CFG type & non-null propagation
    let mut scopes: Vec<ScopeFrame> = vec![ScopeFrame {
        facts: ScopeFacts::default(),
        modified: HashSet::new(),
    }];
    // Track top-of-stack dynamic concrete struct type: (type_idx, non_null)
    let mut tos_type: Option<(u32, bool)> = None;
    // Track top-of-stack static Wasm concrete struct type: (type_idx, non_null)
    let mut tos_static_type: Option<(u32, bool)> = None;
    // Track top-of-stack funcref if immediately produced
    let mut tos_func: Option<u32> = None;
    // Track whether top-of-stack is guaranteed non-null `(ref i31)`
    let mut tos_non_null_i31 = false;

    let mut i = 0;
    while i < ops.len() {
        let (s, e, ref op) = ops[i];

        // Structured control-flow dominator scoping
        match op {
            Operator::Block { .. } | Operator::If { .. } | Operator::TryTable { .. } => {
                let inherited = scopes.last().unwrap().facts.clone();
                scopes.push(ScopeFrame {
                    facts: inherited,
                    modified: HashSet::new(),
                });
                tos_type = None;
                tos_func = None;
                tos_non_null_i31 = false;
                i += 1;
                continue;
            }
            Operator::Loop { .. } => {
                // Pre-scan the loop body for written locals; preserve all facts
                // for loop-invariant locals across the loop body.
                let loop_modified = collect_loop_modified_locals(&ops, i);
                let mut inherited = scopes.last().unwrap().facts.clone();
                for &loc in &loop_modified {
                    inherited.invalidate_local(loc);
                }
                scopes.push(ScopeFrame {
                    facts: inherited,
                    modified: loop_modified,
                });
                tos_type = None;
                tos_func = None;
                tos_non_null_i31 = false;
                i += 1;
                continue;
            }
            Operator::Else => {
                // `then` does not dominate `else`; restore parent facts while
                // keeping `modified` from `then` so both branches invalidate parent at `End`.
                if scopes.len() >= 2 {
                    let parent_facts = scopes[scopes.len() - 2].facts.clone();
                    scopes.last_mut().unwrap().facts = parent_facts;
                } else {
                    scopes.last_mut().unwrap().facts.clear();
                }
                tos_type = None;
                tos_func = None;
                tos_non_null_i31 = false;
                i += 1;
                continue;
            }
            Operator::End => {
                if scopes.len() > 1 {
                    let popped = scopes.pop().unwrap();
                    let parent = scopes.last_mut().unwrap();
                    for loc in popped.modified {
                        parent.facts.invalidate_local(loc);
                        parent.modified.insert(loc);
                    }
                } else {
                    scopes.last_mut().unwrap().facts.clear();
                }
                tos_type = None;
                tos_func = None;
                tos_non_null_i31 = false;
                i += 1;
                continue;
            }
            Operator::BrIf { .. }
            | Operator::BrOnNull { .. }
            | Operator::BrOnNonNull { .. }
            | Operator::BrOnCast { .. }
            | Operator::BrOnCastFail { .. } => {
                tos_type = None;
                tos_func = None;
                tos_non_null_i31 = false;
                i += 1;
                continue;
            }
            Operator::Br { .. }
            | Operator::BrTable { .. }
            | Operator::Return
            | Operator::ReturnCall { .. }
            | Operator::ReturnCallRef { .. }
            | Operator::Throw { .. }
            | Operator::Unreachable => {
                scopes.last_mut().unwrap().facts.clear();
                tos_type = None;
                tos_func = None;
                tos_non_null_i31 = false;
                i += 1;
                continue;
            }
            _ => {}
        }

        // Pattern 1: ref.i31; drop -> drop
        if matches!(op, Operator::RefI31) && i + 1 < ops.len() && matches!(ops[i + 1].2, Operator::Drop) {
            patches.push((s, e, Vec::new()));
            tos_type = None;
            tos_func = None;
            tos_non_null_i31 = false;
            i += 2;
            continue;
        }

        if matches!(op, Operator::RefI31) {
            tos_type = None;
            tos_func = None;
            tos_non_null_i31 = true;
            i += 1;
            continue;
        }

        // Pattern 2: i31.get_s / i31.get_u followed by ref.i31 -> cancel both
        // ONLY sound when the operand is guaranteed non-null `(ref i31)`;
        // otherwise `i31.get_s/u` traps on null and removing it would drop the trap.
        if tos_non_null_i31
            && matches!(op, Operator::I31GetS | Operator::I31GetU)
            && i + 1 < ops.len()
            && matches!(ops[i + 1].2, Operator::RefI31)
        {
            patches.push((s, ops[i + 1].1, Vec::new()));
            tos_type = None;
            tos_func = None;
            tos_non_null_i31 = true;
            i += 2;
            continue;
        }

        // Pattern 8: ref.func $f; call_ref $T -> call $f  (and return_call_ref -> return_call)
        if let Operator::RefFunc { function_index } = op {
            if i + 1 < ops.len() {
                match ops[i + 1].2 {
                    Operator::CallRef { .. } => {
                        let mut rep = vec![0x10]; // call
                        encode_uleb128(*function_index, &mut rep);
                        patches.push((s, ops[i + 1].1, rep));
                        tos_type = None;
                        tos_func = None;
                        tos_non_null_i31 = false;
                        i += 2;
                        continue;
                    }
                    Operator::ReturnCallRef { .. } => {
                        let mut rep = vec![0x12]; // return_call
                        encode_uleb128(*function_index, &mut rep);
                        patches.push((s, ops[i + 1].1, rep));
                        scopes.last_mut().unwrap().facts.clear();
                        tos_type = None;
                        tos_func = None;
                        tos_non_null_i31 = false;
                        i += 2;
                        continue;
                    }
                    _ => {}
                }
            }

            // Pattern 9a: Immediate closure allocation + invocation beta-reduction
            // ref.func $f; <env>; struct.new $C; local.tee $c; struct.get $C 1; <arg>;
            // local.get $c; struct.get $C 0; (return_)call_ref $Fn1
            // -> <env>; <arg>; (return_)call $f   (when $c is not read after i+6)
            if i + 8 < ops.len()
                && is_pure_push_op(&ops[i + 1].2)
                && is_pure_push_op(&ops[i + 5].2)
            {
                if let (
                    Operator::StructNew { struct_type_index: c_ty },
                    Operator::LocalTee { local_index: c_loc },
                    Operator::StructGet { struct_type_index: c_ty2, field_index: 1 },
                    Operator::LocalGet { local_index: c_loc2 },
                    Operator::StructGet { struct_type_index: c_ty3, field_index: 0 },
                ) = (
                    &ops[i + 2].2,
                    &ops[i + 3].2,
                    &ops[i + 4].2,
                    &ops[i + 6].2,
                    &ops[i + 7].2,
                ) {
                    let is_call_ref = matches!(ops[i + 8].2, Operator::CallRef { .. });
                    let is_ret_call_ref = matches!(ops[i + 8].2, Operator::ReturnCallRef { .. });
                    let arg_uses_c = matches!(ops[i + 5].2, Operator::LocalGet { local_index } if local_index == *c_loc);
                    if (is_call_ref || is_ret_call_ref)
                        && c_ty == c_ty2
                        && c_ty == c_ty3
                        && c_loc == c_loc2
                        && !arg_uses_c
                        && last_local_get.get(c_loc).copied() == Some(i + 6)
                    {
                        let mut rep = Vec::new();
                        rep.extend_from_slice(&body[ops[i + 1].0..ops[i + 1].1]);
                        rep.extend_from_slice(&body[ops[i + 5].0..ops[i + 5].1]);
                        rep.push(if is_ret_call_ref { 0x12 } else { 0x10 });
                        encode_uleb128(*function_index, &mut rep);
                        patches.push((s, ops[i + 8].1, rep));
                        if is_ret_call_ref {
                            scopes.last_mut().unwrap().facts.clear();
                        }
                        tos_type = None;
                        tos_func = None;
                        tos_non_null_i31 = false;
                        i += 9;
                        continue;
                    }
                }
            }

            // Record known closure field-0 funcref when stored into a local:
            // ref.func $f; <env>; struct.new $C; local.set/tee $c
            if i + 3 < ops.len() && is_pure_push_op(&ops[i + 1].2) {
                if let Operator::StructNew { struct_type_index: c_ty } = ops[i + 2].2 {
                    match ops[i + 3].2 {
                        Operator::LocalSet { local_index } => {
                            let cur = scopes.last_mut().unwrap();
                            cur.modified.insert(local_index);
                            cur.facts.ref_type.insert(local_index, (c_ty, true));
                            cur.facts.closure_fn.insert(local_index, (c_ty, *function_index));
                            cur.facts.func_local.remove(&local_index);
                            cur.facts.i31_non_null.remove(&local_index);
                            tos_type = None;
                            tos_func = None;
                            tos_non_null_i31 = false;
                            i += 4;
                            continue;
                        }
                        Operator::LocalTee { local_index } => {
                            let cur = scopes.last_mut().unwrap();
                            cur.modified.insert(local_index);
                            cur.facts.ref_type.insert(local_index, (c_ty, true));
                            cur.facts.closure_fn.insert(local_index, (c_ty, *function_index));
                            cur.facts.func_local.remove(&local_index);
                            cur.facts.i31_non_null.remove(&local_index);
                            tos_type = Some((c_ty, true));
                            tos_func = None;
                            tos_non_null_i31 = false;
                            i += 4;
                            continue;
                        }
                        _ => {}
                    }
                }
            }

            tos_func = Some(*function_index);
            tos_type = None;
            tos_non_null_i31 = false;
            i += 1;
            continue;
        }

        // Pattern 9b & 10: LocalGet-anchored patterns
        if let Operator::LocalGet { local_index } = op {
            // Pattern 8b: local.get $x; (return_)call_ref $T -> (return_)call $f
            if let Some(&fidx) = scopes.last().unwrap().facts.func_local.get(local_index) {
                if i + 1 < ops.len() {
                    match ops[i + 1].2 {
                        Operator::CallRef { .. } => {
                            let mut rep = vec![0x10];
                            encode_uleb128(fidx, &mut rep);
                            patches.push((s, ops[i + 1].1, rep));
                            tos_type = None;
                            tos_func = None;
                            i += 2;
                            continue;
                        }
                        Operator::ReturnCallRef { .. } => {
                            let mut rep = vec![0x12];
                            encode_uleb128(fidx, &mut rep);
                            patches.push((s, ops[i + 1].1, rep));
                            scopes.last_mut().unwrap().facts.clear();
                            tos_type = None;
                            tos_func = None;
                            i += 2;
                            continue;
                        }
                        _ => {}
                    }
                }
            }

            // Pattern 9b: local.get $c; struct.get $C 0; (return_)call_ref $T -> (return_)call $f
            if let Some(&(c_ty, fidx)) = scopes.last().unwrap().facts.closure_fn.get(local_index) {
                if i + 2 < ops.len() {
                    if let Operator::StructGet { struct_type_index, field_index: 0 } = ops[i + 1].2 {
                        if struct_type_index == c_ty {
                            match ops[i + 2].2 {
                                Operator::CallRef { .. } => {
                                    let mut rep = vec![0x10];
                                    encode_uleb128(fidx, &mut rep);
                                    patches.push((s, ops[i + 2].1, rep));
                                    tos_type = None;
                                    tos_func = None;
                                    tos_non_null_i31 = false;
                                    i += 3;
                                    continue;
                                }
                                Operator::ReturnCallRef { .. } => {
                                    let mut rep = vec![0x12];
                                    encode_uleb128(fidx, &mut rep);
                                    patches.push((s, ops[i + 2].1, rep));
                                    scopes.last_mut().unwrap().facts.clear();
                                    tos_type = None;
                                    tos_func = None;
                                    tos_non_null_i31 = false;
                                    i += 3;
                                    continue;
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }

            // Pattern 10: br_on_cast fusion
            // local.get $x; ref.test (ref $T); i32.eqz; if (empty); <err_ops>; end;
            // local.get $x; ref.cast (ref $T)
            // -> block (result (ref $T)); local.get $x; br_on_cast 0 (ref null any) (ref $T);
            //    drop; <err_ops>; unreachable; end
            if i + 5 < ops.len() {
                if let (
                    Operator::RefTestNonNull { hty: wasmparser::HeapType::Concrete(idx) },
                    Operator::I32Eqz,
                    Operator::If { blockty: wasmparser::BlockType::Empty },
                ) = (&ops[i + 1].2, &ops[i + 2].2, &ops[i + 3].2)
                {
                    if let Some(tidx) = idx.as_module_index() {
                        // Scan for matching `end` with no nested control/branch ops
                        // and no writes to the tested local `$x` (which could turn a
                        // failing ref.test into a succeeding ref.cast after `end`).
                        let mut end_idx = None;
                        let mut k = i + 4;
                        while k < ops.len() {
                            if matches!(ops[k].2, Operator::End) {
                                end_idx = Some(k);
                                break;
                            }
                            if is_branch_or_control(&ops[k].2) {
                                break;
                            }
                            if matches!(
                                ops[k].2,
                                Operator::LocalSet { local_index: l }
                                    | Operator::LocalTee { local_index: l }
                                    if l == *local_index
                            ) {
                                break;
                            }
                            k += 1;
                        }
                        if let Some(ei) = end_idx {
                            if ei + 2 < ops.len() {
                                if let (
                                    Operator::LocalGet { local_index: lx2 },
                                    Operator::RefCastNonNull { hty: wasmparser::HeapType::Concrete(idx2) },
                                ) = (&ops[ei + 1].2, &ops[ei + 2].2)
                                {
                                    if lx2 == local_index && idx2.as_module_index() == Some(tidx) {
                                        let mut rep = Vec::new();
                                        // block (result (ref $T))
                                        rep.push(0x02); // block
                                        rep.push(0x64); // (ref $T)
                                        encode_sleb128_i32(tidx as i32, &mut rep);
                                        // local.get $x
                                        rep.extend_from_slice(&body[s..e]);
                                        // br_on_cast 0 (ref null any) (ref $T)
                                        rep.push(0xfb);
                                        rep.push(0x18); // br_on_cast
                                        rep.push(0x01); // flags: rt1 nullable, rt2 non-null
                                        rep.push(0x00); // label 0
                                        rep.push(0x6e); // heaptype: any
                                        encode_sleb128_i32(tidx as i32, &mut rep);
                                        // drop
                                        rep.push(0x1a);
                                        // <err_ops>
                                        if i + 4 < ei {
                                            rep.extend_from_slice(&body[ops[i + 4].0..ops[ei].0]);
                                        }
                                        // unreachable; end
                                        rep.push(0x00);
                                        rep.push(0x0b);

                                        patches.push((s, ops[ei + 2].1, rep));
                                        tos_type = Some((tidx, true));
                                        tos_func = None;
                                        tos_non_null_i31 = false;
                                        i = ei + 3;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Pattern 3: struct.new $T; ref.cast (ref $T) or (ref null $T) -> struct.new $T
        if let Operator::StructNew { struct_type_index } = op {
            if i + 1 < ops.len() {
                if let Operator::RefCastNonNull { hty } | Operator::RefCastNullable { hty } = ops[i + 1].2 {
                    if matches!(hty, wasmparser::HeapType::Concrete(idx) if idx.as_module_index() == Some(*struct_type_index)) {
                        patches.push((ops[i + 1].0, ops[i + 1].1, Vec::new()));
                        tos_type = Some((*struct_type_index, true));
                        tos_static_type = Some((*struct_type_index, true));
                        tos_func = None;
                        tos_non_null_i31 = false;
                        i += 2;
                        continue;
                    }
                }
            }
            tos_type = Some((*struct_type_index, true));
            tos_static_type = Some((*struct_type_index, true));
            tos_func = None;
            tos_non_null_i31 = false;
            i += 1;
            continue;
        }

        // Pattern 7: redundant ref.test $T when TOS is already known non-null (ref $T)
        if let Operator::RefTestNonNull { hty } | Operator::RefTestNullable { hty } = op {
            if let wasmparser::HeapType::Concrete(idx) = hty {
                if let Some(tidx) = idx.as_module_index() {
                    if tos_type == Some((tidx, true)) {
                        // drop; i32.const 1
                        patches.push((s, e, vec![0x1a, 0x41, 0x01]));
                        tos_type = None;
                        tos_static_type = None;
                        tos_func = None;
                        tos_non_null_i31 = false;
                        i += 1;
                        continue;
                    }
                }
            }
        }

        // Pattern 4: redundant ref.cast $T when TOS is known (ref $T) AND static Wasm type is compatible
        if let Operator::RefCastNonNull { hty } | Operator::RefCastNullable { hty } = op {
            let is_non_null = matches!(op, Operator::RefCastNonNull { .. });
            if let Operator::RefCastNonNull {
                hty: wasmparser::HeapType::Abstract { ty: wasmparser::AbstractHeapType::I31, .. },
            } = op
            {
                tos_type = None;
                tos_static_type = None;
                tos_func = None;
                tos_non_null_i31 = true;
                i += 1;
                continue;
            }
            if let wasmparser::HeapType::Concrete(idx) = hty {
                if let Some(tidx) = idx.as_module_index() {
                    let next_accepts_nullable_t = i + 1 < ops.len()
                        && matches!(
                            ops[i + 1].2,
                            Operator::StructGet { struct_type_index, .. }
                            | Operator::StructGetS { struct_type_index, .. }
                            | Operator::StructGetU { struct_type_index, .. }
                                if struct_type_index == tidx
                        );
                    let static_ok = match tos_static_type {
                        Some((t, true)) if t == tidx => true,
                        Some((t, false)) if t == tidx && (!is_non_null || next_accepts_nullable_t) => true,
                        _ => false,
                    };
                    let redundant = static_ok
                        && if is_non_null {
                            tos_type == Some((tidx, true))
                        } else {
                            matches!(tos_type, Some((t, _)) if t == tidx)
                        };
                    if redundant {
                        patches.push((s, e, Vec::new()));
                        tos_func = None;
                        tos_non_null_i31 = false;
                        i += 1;
                        continue;
                    }
                    if i + 1 < ops.len() {
                        if let Operator::RefCastNonNull { hty: hty2 } | Operator::RefCastNullable { hty: hty2 } = ops[i + 1].2 {
                            let next_non_null = matches!(ops[i + 1].2, Operator::RefCastNonNull { .. });
                            if (!next_non_null || is_non_null)
                                && matches!(hty2, wasmparser::HeapType::Concrete(idx2) if idx2.as_module_index() == Some(tidx))
                            {
                                patches.push((ops[i + 1].0, ops[i + 1].1, Vec::new()));
                                tos_type = Some((tidx, is_non_null));
                                tos_static_type = Some((tidx, is_non_null));
                                tos_func = None;
                                tos_non_null_i31 = false;
                                i += 2;
                                continue;
                            }
                        }
                    }
                    tos_type = Some((tidx, is_non_null));
                    tos_static_type = Some((tidx, is_non_null));
                    tos_func = None;
                    tos_non_null_i31 = false;
                    i += 1;
                    continue;
                }
            }
        }

        // Track local.set / local.tee of a known concrete struct type, funcref, or non-null i31
        match op {
            Operator::LocalSet { local_index } => {
                let cur = scopes.last_mut().unwrap();
                cur.modified.insert(*local_index);
                if let Some(t) = tos_type {
                    cur.facts.ref_type.insert(*local_index, t);
                } else {
                    cur.facts.ref_type.remove(local_index);
                }
                if let Some(f) = tos_func {
                    cur.facts.func_local.insert(*local_index, f);
                } else {
                    cur.facts.func_local.remove(local_index);
                }
                if tos_non_null_i31 {
                    cur.facts.i31_non_null.insert(*local_index);
                } else {
                    cur.facts.i31_non_null.remove(local_index);
                }
                cur.facts.closure_fn.remove(local_index);
                tos_type = None;
                tos_static_type = None;
                tos_func = None;
                tos_non_null_i31 = false;
            }
            Operator::LocalTee { local_index } => {
                let cur = scopes.last_mut().unwrap();
                cur.modified.insert(*local_index);
                if let Some(t) = tos_type {
                    cur.facts.ref_type.insert(*local_index, t);
                } else {
                    cur.facts.ref_type.remove(local_index);
                }
                if let Some(f) = tos_func {
                    cur.facts.func_local.insert(*local_index, f);
                } else {
                    cur.facts.func_local.remove(local_index);
                }
                if tos_non_null_i31 {
                    cur.facts.i31_non_null.insert(*local_index);
                } else {
                    cur.facts.i31_non_null.remove(local_index);
                }
                cur.facts.closure_fn.remove(local_index);
                tos_static_type = match local_val_types.get(*local_index as usize) {
                    Some(wasmparser::ValType::Ref(rt)) => match rt.heap_type() {
                        wasmparser::HeapType::Concrete(idx) => {
                            idx.as_module_index().map(|tidx| (tidx, !rt.is_nullable()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
            }
            Operator::LocalGet { local_index } => {
                let cur = scopes.last().unwrap();
                tos_type = cur.facts.ref_type.get(local_index).copied();
                tos_static_type = match local_val_types.get(*local_index as usize) {
                    Some(wasmparser::ValType::Ref(rt)) => match rt.heap_type() {
                        wasmparser::HeapType::Concrete(idx) => {
                            idx.as_module_index().map(|tidx| (tidx, !rt.is_nullable()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                tos_func = cur.facts.func_local.get(local_index).copied();
                tos_non_null_i31 = cur.facts.i31_non_null.contains(local_index);
            }
            _ => {
                tos_type = None;
                tos_static_type = None;
                tos_func = None;
                tos_non_null_i31 = false;
            }
        }

        i += 1;
    }

    if patches.is_empty() {
        return Ok((body.to_vec(), WasmGcStats::default()));
    }

    // Apply patches
    let mut out = Vec::with_capacity(body.len());
    let mut cur = 0usize;
    let mut bytes_saved = 0usize;
    for (ps, pe, rep) in &patches {
        debug_assert!(*ps >= code_start && *ps >= cur);
        out.extend_from_slice(&body[cur..*ps]);
        out.extend_from_slice(rep);
        if pe - ps >= rep.len() {
            bytes_saved += (pe - ps) - rep.len();
        }
        cur = *pe;
    }
    out.extend_from_slice(&body[cur..]);

    Ok((
        out,
        WasmGcStats {
            rewrites: patches.len(),
            bytes_saved,
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasmparser::{Validator, WasmFeatures};

    fn validate_gc(wasm: &[u8]) {
        let mut features = WasmFeatures::default();
        features.set(WasmFeatures::GC, true);
        features.set(WasmFeatures::TAIL_CALL, true);
        features.set(WasmFeatures::FUNCTION_REFERENCES, true);
        let mut v = Validator::new_with_features(features);
        v.validate_all(wasm).expect("rewritten WasmGC module must validate");
    }

    fn section(id: u8, payload: &[u8]) -> Vec<u8> {
        let mut out = vec![id];
        encode_uleb128(payload.len() as u32, &mut out);
        out.extend_from_slice(payload);
        out
    }

    fn build_gc_module(types: &[Vec<u8>], func_type_idxs: &[u32], bodies: &[Vec<u8>]) -> Vec<u8> {
        let mut m = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        // Type section
        let mut ts = Vec::new();
        encode_uleb128(types.len() as u32, &mut ts);
        for t in types {
            ts.extend_from_slice(t);
        }
        m.extend_from_slice(&section(1, &ts));
        // Function section
        let mut fs = Vec::new();
        encode_uleb128(func_type_idxs.len() as u32, &mut fs);
        for &ti in func_type_idxs {
            encode_uleb128(ti, &mut fs);
        }
        m.extend_from_slice(&section(3, &fs));
        // Declarative element section for ref.func 0
        let mut es = Vec::new();
        encode_uleb128(1, &mut es);
        es.push(0x03); // declarative
        es.push(0x00); // elemkind funcref
        encode_uleb128(1, &mut es);
        encode_uleb128(0, &mut es); // func 0
        m.extend_from_slice(&section(9, &es));
        // Code section
        let mut cs = Vec::new();
        encode_uleb128(bodies.len() as u32, &mut cs);
        for b in bodies {
            encode_uleb128(b.len() as u32, &mut cs);
            cs.extend_from_slice(b);
        }
        m.extend_from_slice(&section(10, &cs));
        m
    }

    #[test]
    fn immediate_closure_beta_reduction_validates() {
        // type 0: (func (param i32 i32) (result i32))  -- $Fn1
        let t_fn1 = vec![0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f];
        // type 1: (struct (field (ref null 0)) (field i32)) -- $Closure
        let t_clos = vec![0x5f, 0x02, 0x63, 0x00, 0x00, 0x7f, 0x00];
        // type 2: (func (param i32) (result i32)) -- caller
        let t_caller = vec![0x60, 0x01, 0x7f, 0x01, 0x7f];

        // func 0: (local.get 0) + (local.get 1)
        let f0 = vec![0x00, 0x20, 0x00, 0x20, 0x01, 0x6a, 0x0b];
        // func 1: local 1 is (ref null 1) ($Closure)
        // ref.func 0; i32.const 10; struct.new 1; local.tee 1; struct.get 1 1;
        // local.get 0; local.get 1; struct.get 1 0; call_ref 0; end
        let f1 = vec![
            0x01, 0x01, 0x63, 0x01, // 1 local of (ref null 1)
            0xd2, 0x00, // ref.func 0
            0x41, 0x0a, // i32.const 10
            0xfb, 0x00, 0x01, // struct.new 1
            0x22, 0x01, // local.tee 1
            0xfb, 0x02, 0x01, 0x01, // struct.get 1 1
            0x20, 0x00, // local.get 0
            0x20, 0x01, // local.get 1
            0xfb, 0x02, 0x01, 0x00, // struct.get 1 0
            0x14, 0x00, // call_ref 0
            0x0b, // end
        ];

        let orig = build_gc_module(&[t_fn1.clone(), t_clos.clone(), t_caller.clone()], &[0, 2], &[f0.clone(), f1.clone()]);
        validate_gc(&orig);

        let (opt_f1, stats) = optimize_wasmgc_body(&f1).unwrap();
        assert_eq!(stats.rewrites, 1, "expected immediate closure beta-reduction");
        assert!(stats.bytes_saved > 0);
        // Should contain direct `call 0` (0x10 0x00) and no `struct.new` or `call_ref`
        assert!(opt_f1.windows(2).any(|w| w == [0x10, 0x00]));
        assert!(!opt_f1.windows(2).any(|w| w == [0xfb, 0x00]));

        let opt_mod = build_gc_module(&[t_fn1, t_clos, t_caller], &[0, 2], &[f0, opt_f1]);
        validate_gc(&opt_mod);
    }

    #[test]
    fn redundant_ref_test_eliminated_and_validates() {
        // type 0: (struct (field i32))
        let t_s = vec![0x5f, 0x01, 0x7f, 0x00];
        // type 1: (func (result i32))
        let t_f = vec![0x60, 0x00, 0x01, 0x7f];
        // func 0: i32.const 7; struct.new 0; ref.test (ref 0); end
        let f0 = vec![
            0x00,
            0x41, 0x07, // i32.const 7
            0xfb, 0x00, 0x00, // struct.new 0
            0xfb, 0x14, 0x00, // ref.test (ref 0)
            0x0b,
        ];
        let orig = build_gc_module(&[t_s.clone(), t_f.clone()], &[1], &[f0.clone()]);
        validate_gc(&orig);

        let local_types = vec![
            wasmparser::ValType::I32,
            wasmparser::ValType::Ref(
                wasmparser::RefType::new(
                    true,
                    wasmparser::HeapType::Concrete(wasmparser::UnpackedIndex::Module(0)),
                )
                .unwrap(),
            ),
            wasmparser::ValType::I32,
        ];
        let (opt_f0, stats) = optimize_wasmgc_body_with_locals(&f0, &local_types).unwrap();
        assert_eq!(stats.rewrites, 1);
        let opt_mod = build_gc_module(&[t_s, t_f], &[1], &[opt_f0]);
        validate_gc(&opt_mod);
    }

    #[test]
    fn br_on_cast_fusion_validates() {
        // type 0: (struct (field i32))
        let t_s = vec![0x5f, 0x01, 0x7f, 0x00];
        // type 1: (func (param eqref) (result i32))
        let t_f = vec![0x60, 0x01, 0x6d, 0x01, 0x7f];
        // func 0: local.get 0; ref.test (ref 0); i32.eqz; if; unreachable; end;
        //         local.get 0; ref.cast (ref 0); struct.get 0 0; end
        let f0 = vec![
            0x00,
            0x20, 0x00, // local.get 0
            0xfb, 0x14, 0x00, // ref.test (ref 0)
            0x45, // i32.eqz
            0x04, 0x40, // if
            0x00, // unreachable
            0x0b, // end
            0x20, 0x00, // local.get 0
            0xfb, 0x16, 0x00, // ref.cast (ref 0)
            0xfb, 0x02, 0x00, 0x00, // struct.get 0 0
            0x0b,
        ];
        let orig = build_gc_module(&[t_s.clone(), t_f.clone()], &[1], &[f0.clone()]);
        validate_gc(&orig);

        let local_types = vec![
            wasmparser::ValType::I32,
            wasmparser::ValType::Ref(
                wasmparser::RefType::new(
                    true,
                    wasmparser::HeapType::Concrete(wasmparser::UnpackedIndex::Module(0)),
                )
                .unwrap(),
            ),
            wasmparser::ValType::I32,
        ];
        let (opt_f0, stats) = optimize_wasmgc_body_with_locals(&f0, &local_types).unwrap();
        assert_eq!(stats.rewrites, 1, "expected br_on_cast fusion");
        assert!(opt_f0.windows(2).any(|w| w == [0xfb, 0x18]));
        let opt_mod = build_gc_module(&[t_s, t_f], &[1], &[opt_f0]);
        validate_gc(&opt_mod);
    }

    #[test]
    fn loop_invariant_ref_cast_and_ref_test_eliminated_and_validates() {
        // type 0: (struct (field i32)) -- $Vec
        let t_vec = vec![0x5f, 0x01, 0x7f, 0x00];
        // type 1: (func (param i32) (result i32))
        let t_f = vec![0x60, 0x01, 0x7f, 0x01, 0x7f];
        // func 0:
        //   local 0: i32 (param counter)
        //   local 1: (ref null 0) (loop-invariant $Vec)
        //   local 2: i32 (accumulator)
        let f0 = vec![
            0x02, // 2 local decl groups
            0x01, 0x63, 0x00, // 1 local of (ref null 0)
            0x01, 0x7f, // 1 local of i32
            0x41, 0x2a, // i32.const 42
            0xfb, 0x00, 0x00, // struct.new 0
            0x21, 0x01, // local.set 1
            0x03, 0x40, // loop (empty)
            0x20, 0x01, // local.get 1
            0xfb, 0x16, 0x00, // ref.cast (ref 0)  <-- redundant!
            0xfb, 0x02, 0x00, 0x00, // struct.get 0 0
            0x20, 0x01, // local.get 1
            0xfb, 0x14, 0x00, // ref.test (ref 0)  <-- redundant!
            0x6a, // i32.add
            0x20, 0x02, // local.get 2
            0x6a, // i32.add
            0x21, 0x02, // local.set 2
            0x20, 0x00, // local.get 0
            0x41, 0x01, // i32.const 1
            0x6b, // i32.sub
            0x22, 0x00, // local.tee 0
            0x0d, 0x00, // br_if 0
            0x0b, // end loop
            0x20, 0x02, // local.get 2
            0x0b, // end func
        ];

        let orig = build_gc_module(&[t_vec.clone(), t_f.clone()], &[1], &[f0.clone()]);
        validate_gc(&orig);

        let local_types = vec![
            wasmparser::ValType::I32,
            wasmparser::ValType::Ref(
                wasmparser::RefType::new(
                    true,
                    wasmparser::HeapType::Concrete(wasmparser::UnpackedIndex::Module(0)),
                )
                .unwrap(),
            ),
            wasmparser::ValType::I32,
        ];
        let (opt_f0, stats) = optimize_wasmgc_body_with_locals(&f0, &local_types).unwrap();
        assert_eq!(
            stats.rewrites, 2,
            "expected loop-invariant ref.cast and ref.test to be eliminated"
        );
        assert!(!opt_f0.windows(2).any(|w| w == [0xfb, 0x16]));
        assert!(!opt_f0.windows(2).any(|w| w == [0xfb, 0x14]));

        let opt_mod = build_gc_module(&[t_vec, t_f], &[1], &[opt_f0]);
        validate_gc(&opt_mod);
    }

    #[test]
    fn loop_modified_local_does_not_keep_pre_loop_type() {
        // type 0: (struct (field i32))
        let t_vec = vec![0x5f, 0x01, 0x7f, 0x00];
        // type 1: (func (param i32 (ref null 0)) (result i32))
        let t_f = vec![0x60, 0x02, 0x7f, 0x63, 0x00, 0x01, 0x7f];
        // func 0:
        //   local 0: i32 (counter)
        //   local 1: (ref null 0) (nullable param)
        //   local 2: (ref null 0) (modified inside loop!)
        let f0 = vec![
            0x01, 0x01, 0x63, 0x00, // 1 local of (ref null 0)
            0x41, 0x01, // i32.const 1
            0xfb, 0x00, 0x00, // struct.new 0
            0x21, 0x02, // local.set 2
            0x03, 0x40, // loop (empty)
            0x20, 0x02, // local.get 2
            0xfb, 0x16, 0x00, // ref.cast (ref 0)  <-- MUST NOT be eliminated
            0xfb, 0x02, 0x00, 0x00, // struct.get 0 0
            0x1a, // drop
            0x20, 0x01, // local.get 1 (possibly null)
            0x21, 0x02, // local.set 2 (modifies local 2 in loop!)
            0x20, 0x00, // local.get 0
            0x41, 0x01, // i32.const 1
            0x6b, // i32.sub
            0x22, 0x00, // local.tee 0
            0x0d, 0x00, // br_if 0
            0x0b, // end loop
            0x41, 0x00, // i32.const 0
            0x0b, // end func
        ];

        let orig = build_gc_module(&[t_vec, t_f], &[1], &[f0.clone()]);
        validate_gc(&orig);

        let (_opt_f0, stats) = optimize_wasmgc_body(&f0).unwrap();
        assert_eq!(
            stats.rewrites, 0,
            "loop-modified local must not retain pre-loop type fact"
        );
    }

    #[test]
    fn if_else_scope_isolation() {
        // type 0: (struct (field i32))
        let t_vec = vec![0x5f, 0x01, 0x7f, 0x00];
        // type 1: (func (param i32 (ref null 0)) (result i32))
        let t_f = vec![0x60, 0x02, 0x7f, 0x63, 0x00, 0x01, 0x7f];
        // func 0:
        //   if (local 0):
        //     local.set 1 (struct.new 0 (i32.const 1))
        //   else:
        //     drop (ref.cast (ref 0) (local.get 1))   ;; must NOT be eliminated
        //   end
        //   struct.get 0 0 (ref.cast (ref 0) (local.get 1)) ;; must NOT be eliminated
        let f0 = vec![
            0x00, // 0 extra locals
            0x20, 0x00, // local.get 0
            0x04, 0x40, // if (empty)
            0x41, 0x01, // i32.const 1
            0xfb, 0x00, 0x00, // struct.new 0
            0x21, 0x01, // local.set 1
            0x05, // else
            0x20, 0x01, // local.get 1
            0xfb, 0x16, 0x00, // ref.cast (ref 0)
            0x1a, // drop
            0x0b, // end if
            0x20, 0x01, // local.get 1
            0xfb, 0x16, 0x00, // ref.cast (ref 0)
            0xfb, 0x02, 0x00, 0x00, // struct.get 0 0
            0x0b, // end func
        ];

        let orig = build_gc_module(&[t_vec, t_f], &[1], &[f0.clone()]);
        validate_gc(&orig);

        let (_opt_f0, stats) = optimize_wasmgc_body(&f0).unwrap();
        assert_eq!(
            stats.rewrites, 0,
            "type fact in then-branch must not leak into else-branch or after end"
        );
    }

    #[test]
    fn nullable_i31_roundtrip_is_not_eliminated() {
        // type 0: (func (param i31ref) (result (ref i31)))
        // local.get 0; i31.get_s; ref.i31; end
        // Removing i31.get_s; ref.i31 would drop the null trap and fail typechecking!
        let t_f = vec![0x60, 0x01, 0x6c, 0x01, 0x64, 0x6c];
        let f0 = vec![
            0x00,
            0x20, 0x00, // local.get 0 (nullable i31ref)
            0xfb, 0x1d, // i31.get_s (traps on null)
            0xfb, 0x1c, // ref.i31
            0x0b,
        ];
        let orig = build_gc_module(&[t_f], &[0], &[f0.clone()]);
        validate_gc(&orig);

        let (_opt_f0, stats) = optimize_wasmgc_body(&f0).unwrap();
        assert_eq!(
            stats.rewrites, 0,
            "i31.get_s; ref.i31 must NOT be eliminated on nullable i31ref"
        );
    }

    #[test]
    fn non_null_i31_roundtrip_is_eliminated_and_validates() {
        // type 0: (func (param i32) (result (ref i31)))
        // local.get 0; ref.i31; i31.get_s; ref.i31; end
        let t_f = vec![0x60, 0x01, 0x7f, 0x01, 0x64, 0x6c];
        let f0 = vec![
            0x00,
            0x20, 0x00, // local.get 0
            0xfb, 0x1c, // ref.i31 (known non-null (ref i31))
            0xfb, 0x1d, // i31.get_s
            0xfb, 0x1c, // ref.i31
            0x0b,
        ];
        let orig = build_gc_module(&[t_f.clone()], &[0], &[f0.clone()]);
        validate_gc(&orig);

        let local_types = vec![
            wasmparser::ValType::I32,
            wasmparser::ValType::Ref(
                wasmparser::RefType::new(
                    true,
                    wasmparser::HeapType::Concrete(wasmparser::UnpackedIndex::Module(0)),
                )
                .unwrap(),
            ),
            wasmparser::ValType::I32,
        ];
        let (opt_f0, stats) = optimize_wasmgc_body_with_locals(&f0, &local_types).unwrap();
        assert_eq!(stats.rewrites, 1, "expected non-null i31 round-trip cancellation");
        let opt_mod = build_gc_module(&[t_f], &[0], &[opt_f0]);
        validate_gc(&opt_mod);
    }

    #[test]
    fn br_on_cast_fusion_skipped_when_err_arm_writes_tested_local() {
        // type 0: (struct (field i32))
        let t_s = vec![0x5f, 0x01, 0x7f, 0x00];
        // type 1: (func (param eqref) (result i32))
        let t_f = vec![0x60, 0x01, 0x6d, 0x01, 0x7f];
        // local.get 0; ref.test (ref 0); i32.eqz; if; i32.const 42; struct.new 0; local.set 0; end;
        // local.get 0; ref.cast (ref 0); struct.get 0 0; end
        let f0 = vec![
            0x00,
            0x20, 0x00, // local.get 0
            0xfb, 0x14, 0x00, // ref.test (ref 0)
            0x45, // i32.eqz
            0x04, 0x40, // if
            0x41, 0x2a, // i32.const 42
            0xfb, 0x00, 0x00, // struct.new 0
            0x21, 0x00, // local.set 0  <-- writes tested local!
            0x0b, // end
            0x20, 0x00, // local.get 0
            0xfb, 0x16, 0x00, // ref.cast (ref 0)
            0xfb, 0x02, 0x00, 0x00, // struct.get 0 0
            0x0b,
        ];
        let orig = build_gc_module(&[t_s, t_f], &[1], &[f0.clone()]);
        validate_gc(&orig);

        let (_opt_f0, stats) = optimize_wasmgc_body(&f0).unwrap();
        assert_eq!(
            stats.rewrites, 0,
            "br_on_cast fusion must NOT fire when error arm modifies tested local"
        );
    }
}
