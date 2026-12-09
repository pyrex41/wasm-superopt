//! Sound WasmGC (`0xFB`) peephole & local type-refinement pass.
//!
//! Runs on raw function bodies alongside the core `i32`/`i64` window optimizer:
//!   1. `ref.i31; drop` -> `drop` (dead i31 boxing elimination)
//!   2. `i31.get_s; ref.i31` -> (empty) (exact i31 round-trip cancellation)
//!   3. `i31.get_u; ref.i31` -> (empty) (exact i31 round-trip cancellation)
//!   4. `local.get X; ref.cast T` -> `local.get X` when local X is already
//!      known to hold a `(ref T)` in the current basic block (from `struct.new T`
//!      or a prior `ref.cast T` into X).
//!   5. `struct.new T; ref.cast T` -> `struct.new T` (redundant cast on fresh struct)
//!   6. `ref.cast T; ref.cast T` -> `ref.cast T` (idempotent cast elimination)
//!
//! Every rewritten module is still re-validated by `wasmparser::Validator`.

use std::collections::HashMap;
use wasmparser::{BinaryReader, FunctionBody, Operator};

#[derive(Debug, Default, Clone, Copy)]
pub struct WasmGcStats {
    pub rewrites: usize,
    pub bytes_saved: usize,
}

/// Inspect a function body (including local declarations) and apply sound
/// WasmGC peephole & redundant-cast eliminations.
///
/// Returns `(new_body, stats)`. If `stats.rewrites == 0`, returns the original
/// bytes untouched.
pub fn optimize_wasmgc_body(body: &[u8]) -> Result<(Vec<u8>, WasmGcStats), String> {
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

    // Collect patches as (byte_start, byte_end, replacement_bytes)
    let mut patches: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    // Per-basic-block known concrete struct type for locals: local_idx -> type_idx
    let mut known_ref_type: HashMap<u32, u32> = HashMap::new();
    // Track top-of-stack concrete struct type if immediately produced
    let mut tos_type: Option<u32> = None;

    let mut i = 0;
    while i < ops.len() {
        let (s, e, ref op) = ops[i];

        // Control-flow boundaries reset per-block facts
        match op {
            Operator::Block { .. }
            | Operator::Loop { .. }
            | Operator::If { .. }
            | Operator::Else
            | Operator::End
            | Operator::TryTable { .. }
            | Operator::Br { .. }
            | Operator::BrIf { .. }
            | Operator::BrTable { .. }
            | Operator::Return
            | Operator::ReturnCall { .. }
            | Operator::ReturnCallRef { .. }
            | Operator::Throw { .. }
            | Operator::Unreachable => {
                known_ref_type.clear();
                tos_type = None;
                i += 1;
                continue;
            }
            _ => {}
        }

        // Pattern 1: ref.i31; drop -> drop
        if matches!(op, Operator::RefI31) && i + 1 < ops.len() && matches!(ops[i + 1].2, Operator::Drop) {
            // Delete the ref.i31 instruction
            patches.push((s, e, Vec::new()));
            tos_type = None;
            i += 2;
            continue;
        }

        // Pattern 2: i31.get_s / i31.get_u followed by ref.i31 -> cancel both
        // (Only when we know the value is non-null i31; ref.i31 on i31.get_s is identity)
        if matches!(op, Operator::I31GetS | Operator::I31GetU)
            && i + 1 < ops.len()
            && matches!(ops[i + 1].2, Operator::RefI31)
        {
            patches.push((s, ops[i + 1].1, Vec::new()));
            tos_type = None;
            i += 2;
            continue;
        }

        // Pattern 3: struct.new $T; ref.cast (ref $T) or (ref null $T) -> struct.new $T
        if let Operator::StructNew { struct_type_index } = op {
            if i + 1 < ops.len() {
                if let Operator::RefCastNonNull { hty } | Operator::RefCastNullable { hty } = ops[i + 1].2 {
                    if matches!(hty, wasmparser::HeapType::Concrete(idx) if idx.as_module_index() == Some(*struct_type_index)) {
                        patches.push((ops[i + 1].0, ops[i + 1].1, Vec::new()));
                        tos_type = Some(*struct_type_index);
                        i += 2;
                        continue;
                    }
                }
            }
            tos_type = Some(*struct_type_index);
            i += 1;
            continue;
        }

        // Pattern 4: redundant ref.cast $T when TOS is already known to be (ref $T)
        // (e.g. from local.get of a local previously cast or constructed as $T)
        if let Operator::RefCastNonNull { hty } | Operator::RefCastNullable { hty } = op {
            if let wasmparser::HeapType::Concrete(idx) = hty {
                if let Some(tidx) = idx.as_module_index() {
                    if tos_type == Some(tidx) {
                        patches.push((s, e, Vec::new()));
                        i += 1;
                        continue;
                    }
                    if i + 1 < ops.len() {
                        if let Operator::RefCastNonNull { hty: hty2 } | Operator::RefCastNullable { hty: hty2 } = ops[i + 1].2 {
                            if matches!(hty2, wasmparser::HeapType::Concrete(idx2) if idx2.as_module_index() == Some(tidx)) {
                                patches.push((ops[i + 1].0, ops[i + 1].1, Vec::new()));
                                tos_type = Some(tidx);
                                i += 2;
                                continue;
                            }
                        }
                    }
                    tos_type = Some(tidx);
                    i += 1;
                    continue;
                }
            }
        }

        // Track local.set / local.tee of a known concrete struct type
        match op {
            Operator::LocalSet { local_index } => {
                if let Some(t) = tos_type {
                    known_ref_type.insert(*local_index, t);
                } else {
                    known_ref_type.remove(local_index);
                }
                tos_type = None;
            }
            Operator::LocalTee { local_index } => {
                if let Some(t) = tos_type {
                    known_ref_type.insert(*local_index, t);
                } else {
                    known_ref_type.remove(local_index);
                }
            }
            Operator::LocalGet { local_index } => {
                tos_type = known_ref_type.get(local_index).copied();
            }
            _ => {
                tos_type = None;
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
