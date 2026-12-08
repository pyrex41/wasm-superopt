//! Glue between `wasmparser`/`wasm-encoder` and the dependency-free core in
//! `window.rs`: find every function body in an arbitrary module, hand its
//! bytes and operator offsets to the core, and re-emit the module.

use crate::window::{self, Rule, Stats, Ty};
use std::collections::HashMap;
use wasm_encoder::{CodeSection, Module, RawSection};
use wasmparser::{CompositeInnerType, Parser, Payload, ValType};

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
}

/// Enumerate the function bodies of any valid module. Nothing about the
/// module has to be "supported": unsupported code simply yields no windows.
pub fn function_bodies(bytes: &[u8]) -> Result<Vec<FuncBody<'_>>, String> {
    wasmparser::validate(bytes).map_err(|e| format!("input is not valid wasm: {}", e))?;
    // Type index -> params (None for struct/array types, which keep their slot).
    let mut types: Vec<Option<Vec<ValType>>> = Vec::new();
    let mut func_types: Vec<u32> = Vec::new();
    let mut out = Vec::new();
    for payload in Parser::new(0).parse_all(bytes) {
        match payload.map_err(|e| e.to_string())? {
            Payload::TypeSection(reader) => {
                for rec in reader {
                    for sub in rec.map_err(|e| e.to_string())?.into_types() {
                        types.push(match sub.composite_type.inner {
                            CompositeInnerType::Func(f) => Some(f.params().to_vec()),
                            _ => None,
                        });
                    }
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
                for l in body.get_locals_reader().map_err(|e| e.to_string())? {
                    let (count, vt) = l.map_err(|e| e.to_string())?;
                    local_types.extend(std::iter::repeat(to_ty(vt)).take(count as usize));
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
                });
            }
            _ => {}
        }
    }
    Ok(out)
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

/// `windows`: print every pure window that computes something.
pub fn print_windows(bytes: &[u8]) -> Result<(), String> {
    println!("(wasm-windows");
    for f in function_bodies(bytes)? {
        window::scan_windows(f.bytes, &f.op_offsets, &f.local_types, |start, end, w| {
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
    for f in function_bodies(bytes)? {
        let index = f.index;
        let mut warn = |m: String| eprintln!("warning: func {}: {} (window left unchanged)", index, m);
        let new = window::optimize_body(
            f.bytes,
            &f.op_offsets,
            &f.local_types,
            rules,
            &mut stats,
            &mut warn,
        );
        if let Some(new) = new {
            new_bodies.insert(index, new);
        }
    }
    if new_bodies.is_empty() {
        return Ok((bytes.to_vec(), stats));
    }
    Ok((replace_bodies(bytes, &new_bodies)?, stats))
}
