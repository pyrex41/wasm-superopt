//! Glue between `wasmparser`/`wasm-encoder` and the dependency-free core in
//! `window.rs`: find every function body in an arbitrary module, hand its
//! bytes and operator offsets to the core, and re-emit the module.

use crate::aegraph::{self, GcTypeInfo};
use crate::learn::Miner;
use crate::window::{self, Rule, Stats, Ty};
use std::collections::HashMap;
use wasm_encoder::{CodeSection, Module, RawSection};
use wasmparser::{CompositeInnerType, Parser, Payload, TypeRef, ValType};

fn to_ty(t: ValType) -> Option<Ty> {
    match t {
        ValType::I32 => Some(Ty::I32),
        ValType::I64 => Some(Ty::I64),
        _ => None,
    }
}

/// One defined function, in code-section order.
pub struct FuncBody<'a> {
    pub index: usize,
    /// Offset of the body within the module (for reporting).
    pub module_offset: usize,
    pub bytes: &'a [u8],
    /// Byte offset of every operator, relative to `bytes`.
    pub op_offsets: Vec<usize>,
    /// Params then declared locals; `None` for anything but i32/i64.
    pub local_types: Vec<Option<Ty>>,
    /// Exact raw wasmparser `ValType` for every local (params then declared locals).
    pub local_val_types: Vec<wasmparser::ValType>,
}

/// The function bodies of a module, plus what the optimizer may assume.
pub struct ModuleInfo<'a> {
    pub funcs: Vec<FuncBody<'a>>,
    /// Memory 0 is an ordinary 32-bit memory (or there is none), so loads
    /// and stores can be modelled. Memory64 addresses are i64: left alone.
    pub model_memory: bool,
    /// WasmGC struct field immutability & arity metadata from the Type section.
    pub gc_types: GcTypeInfo,
}

/// Enumerate the function bodies of any valid module. Nothing about the
/// module has to be "supported": unsupported code simply yields no windows.
pub fn function_bodies(bytes: &[u8]) -> Result<ModuleInfo<'_>, String> {
    wasmparser::validate(bytes).map_err(|e| format!("input is not valid wasm: {}", e))?;
    // Whether memory 0 (imports come first) is a 64-bit memory.
    let mut memory0_is_64: Option<bool> = None;
    // Type index -> params (None for struct/array types, which keep their slot).
    let mut types: Vec<Option<Vec<ValType>>> = Vec::new();
    let mut gc_types = GcTypeInfo::default();
    let mut func_types: Vec<u32> = Vec::new();
    let mut out = Vec::new();
    for payload in Parser::new(0).parse_all(bytes) {
        match payload.map_err(|e| e.to_string())? {
            Payload::TypeSection(reader) => {
                for rec in reader {
                    for sub in rec.map_err(|e| e.to_string())?.into_types() {
                        let ty_idx = types.len() as u32;
                        types.push(match sub.composite_type.inner {
                            CompositeInnerType::Func(f) => Some(f.params().to_vec()),
                            CompositeInnerType::Struct(s) => {
                                let imm: Vec<bool> = s.fields.iter().map(|f| !f.mutable).collect();
                                gc_types.struct_arity.insert(ty_idx, imm.len());
                                gc_types.struct_field_immutable.insert(ty_idx, imm);
                                None
                            }
                            _ => None,
                        });
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader {
                    if let TypeRef::Memory(m) = import.map_err(|e| e.to_string())?.ty {
                        memory0_is_64.get_or_insert(m.memory64);
                    }
                }
            }
            Payload::MemorySection(reader) => {
                for m in reader {
                    let m = m.map_err(|e| e.to_string())?;
                    memory0_is_64.get_or_insert(m.memory64);
                }
            }
            Payload::FunctionSection(reader) => {
                for ty in reader {
                    func_types.push(ty.map_err(|e| e.to_string())?);
                }
            }
            Payload::CodeSectionEntry(body) => {
                let index = out.len();
                let params = func_types
                    .get(index)
                    .and_then(|t| types.get(*t as usize))
                    .and_then(|t| t.as_ref())
                    .ok_or_else(|| format!("function {} has no function type", index))?;
                let mut local_types: Vec<Option<Ty>> = params.iter().map(|t| to_ty(*t)).collect();
                let mut local_val_types: Vec<wasmparser::ValType> = params.to_vec();
                for l in body.get_locals_reader().map_err(|e| e.to_string())? {
                    let (count, vt) = l.map_err(|e| e.to_string())?;
                    local_types.extend(std::iter::repeat(to_ty(vt)).take(count as usize));
                    local_val_types.extend(std::iter::repeat(vt).take(count as usize));
                }
                let base = body.range().start;
                let mut op_offsets = Vec::new();
                let ops = body.get_operators_reader().map_err(|e| e.to_string())?;
                for item in ops.into_iter_with_offsets() {
                    let (_, offset) = item.map_err(|e| e.to_string())?;
                    op_offsets.push(offset - base);
                }
                out.push(FuncBody {
                    index,
                    module_offset: base,
                    bytes: &bytes[body.range()],
                    op_offsets,
                    local_types,
                    local_val_types,
                });
            }
            _ => {}
        }
    }
    Ok(ModuleInfo {
        funcs: out,
        model_memory: memory0_is_64 != Some(true),
        gc_types,
    })
}

/// Re-emit a module with some function bodies replaced; every other section
/// is copied through byte for byte.
pub fn replace_bodies(bytes: &[u8], new_bodies: &HashMap<usize, Vec<u8>>) -> Result<Vec<u8>, String> {
    let mut module = Module::new();
    let mut code_sec = CodeSection::new();
    let mut seen_code = false;
    let mut cur_idx = 0usize;
    for payload in Parser::new(0).parse_all(bytes) {
        match payload.map_err(|e| e.to_string())? {
            Payload::Version { .. } | Payload::End(_) => {}
            Payload::CodeSectionStart { .. } => seen_code = true,
            Payload::CodeSectionEntry(body) => {
                match new_bodies.get(&cur_idx) {
                    Some(new) => code_sec.raw(new),
                    None => code_sec.raw(body.as_bytes()),
                };
                cur_idx += 1;
            }
            other => {
                if seen_code {
                    module.section(&code_sec);
                    seen_code = false;
                }
                if let Some((id, range)) = other.as_section() {
                    module.section(&RawSection { id, data: &bytes[range] });
                }
            }
        }
    }
    if seen_code {
        module.section(&code_sec);
    }
    let out = module.finish();
    wasmparser::validate(&out).map_err(|e| format!("rewritten module failed validation: {}", e))?;
    Ok(out)
}

/// `windows`: print every window that computes something.
pub fn print_windows(bytes: &[u8]) -> Result<(), String> {
    let info = function_bodies(bytes)?;
    println!("(wasm-windows");
    for f in &info.funcs {
        window::scan_windows(f.bytes, &f.op_offsets, &f.local_types, info.model_memory, |start, end, w| {
            if window::is_interesting(&w) {
                println!("{}", window::show_window(f.index, start, end, &w));
            }
        });
    }
    println!(")");
    Ok(())
}

/// `optimize`: rewrite every window of every function with the given rules.
pub fn optimize_module(bytes: &[u8], rules: &[Rule]) -> Result<(Vec<u8>, Stats), String> {
    let mut stats = Stats::default();
    let mut new_bodies = HashMap::new();
    let info = function_bodies(bytes)?;
    for f in &info.funcs {
        let index = f.index;
        let mut warn = |m: String| eprintln!("warning: func {}: {} (window left unchanged)", index, m);
        let win_new = window::optimize_body(
            f.bytes,
            &f.op_offsets,
            &f.local_types,
            rules,
            info.model_memory,
            &mut stats,
            &mut warn,
        );
        let mut current: Option<Vec<u8>> = win_new;
        let mut changed = current.is_some();

        let candidate = current.as_deref().unwrap_or(f.bytes);
        if let Ok((gc_new, gc_stats)) =
            crate::wasmgc::optimize_wasmgc_body_with_locals(candidate, &f.local_val_types)
        {
            if gc_stats.rewrites > 0 {
                if !changed {
                    stats.functions_changed += 1;
                    changed = true;
                }
                stats.windows_rewritten += gc_stats.rewrites;
                stats.bytes_after = stats.bytes_after.saturating_sub(gc_stats.bytes_saved);
                current = Some(gc_new);
            }
        }

        let candidate = current.as_deref().unwrap_or(f.bytes);
        if let Ok((ae_new, ae_stats)) = aegraph::optimize_wasmgc_aegraph_body(candidate, &info.gc_types) {
            if ae_stats.rewrites > 0 {
                if !changed {
                    stats.functions_changed += 1;
                }
                stats.windows_rewritten += ae_stats.rewrites;
                stats.bytes_after = stats.bytes_after.saturating_sub(ae_stats.bytes_saved);
                current = Some(ae_new);
            }
        }

        if let Some(new) = current {
            new_bodies.insert(index, new);
        }
    }
    if new_bodies.is_empty() {
        return Ok((bytes.to_vec(), stats));
    }
    Ok((replace_bodies(bytes, &new_bodies)?, stats))
}

/// `targets` / `propose`: record what the current rules leave behind in
/// this module, for rule synthesis.
pub fn mine_module(bytes: &[u8], rules: &[Rule], miner: &mut Miner) -> Result<(), String> {
    let info = function_bodies(bytes)?;
    for f in &info.funcs {
        window::optimized_windows(f.bytes, &f.op_offsets, &f.local_types, rules, info.model_memory, |w| {
            miner.add_window(w)
        });
    }
    Ok(())
}
