mod aegraph;
mod learn;
mod module;
mod wasmgc;
mod window;

use std::env;
use std::fs;
use wasm_encoder::{
    BlockType, CodeSection, Function, Instruction, Module, RawSection, ValType,
};
use wasmparser::{Operator, Parser, Payload, ValType as PValType};

fn pval_to_str(t: PValType) -> Option<&'static str> {
    match t {
        PValType::I32 => Some("i32"),
        PValType::I64 => Some("i64"),
        _ => None,
    }
}

fn op_to_sexpr(op: &Operator) -> Option<String> {
    Some(match op {
        Operator::Nop => "nop".into(),
        Operator::Unreachable => "unreachable".into(),
        Operator::Drop => "drop".into(),
        Operator::Select => "select".into(),
        Operator::Return => "return".into(),
        Operator::LocalGet { local_index } => format!("(local-get {})", local_index),
        Operator::LocalSet { local_index } => format!("(local-set {})", local_index),
        Operator::LocalTee { local_index } => format!("(local-tee {})", local_index),
        Operator::I32Const { value } => format!("(i32-const {})", value),
        Operator::I64Const { value } => format!("(i64-const {})", value),
        Operator::I32Add => "i32-add".into(),
        Operator::I32Sub => "i32-sub".into(),
        Operator::I32Mul => "i32-mul".into(),
        Operator::I32DivS => "i32-div-s".into(),
        Operator::I32DivU => "i32-div-u".into(),
        Operator::I32RemS => "i32-rem-s".into(),
        Operator::I32RemU => "i32-rem-u".into(),
        Operator::I32And => "i32-and".into(),
        Operator::I32Or => "i32-or".into(),
        Operator::I32Xor => "i32-xor".into(),
        Operator::I32Shl => "i32-shl".into(),
        Operator::I32ShrS => "i32-shr-s".into(),
        Operator::I32ShrU => "i32-shr-u".into(),
        Operator::I32Rotl => "i32-rotl".into(),
        Operator::I32Rotr => "i32-rotr".into(),
        Operator::I32Clz => "i32-clz".into(),
        Operator::I32Ctz => "i32-ctz".into(),
        Operator::I32Popcnt => "i32-popcnt".into(),
        Operator::I32Eqz => "i32-eqz".into(),
        Operator::I32Eq => "i32-eq".into(),
        Operator::I32Ne => "i32-ne".into(),
        Operator::I32LtS => "i32-lt-s".into(),
        Operator::I32LtU => "i32-lt-u".into(),
        Operator::I32GtS => "i32-gt-s".into(),
        Operator::I32GtU => "i32-gt-u".into(),
        Operator::I32LeS => "i32-le-s".into(),
        Operator::I32LeU => "i32-le-u".into(),
        Operator::I32GeS => "i32-ge-s".into(),
        Operator::I32GeU => "i32-ge-u".into(),
        Operator::I64Add => "i64-add".into(),
        Operator::I64Sub => "i64-sub".into(),
        Operator::I64Mul => "i64-mul".into(),
        Operator::I64And => "i64-and".into(),
        Operator::I64Or => "i64-or".into(),
        Operator::I64Xor => "i64-xor".into(),
        Operator::I64Shl => "i64-shl".into(),
        Operator::I64ShrS => "i64-shr-s".into(),
        Operator::I64ShrU => "i64-shr-u".into(),
        Operator::I32WrapI64 => "i32-wrap-i64".into(),
        Operator::I64ExtendI32S => "i64-extend-i32-s".into(),
        Operator::I64ExtendI32U => "i64-extend-i32-u".into(),
        Operator::End => return None,
        _ => return None,
    })
}

fn extract_wasm(path: &str) {
    let bytes = fs::read(path).expect("failed to read input .wasm");
    let mut types: Vec<(Vec<PValType>, Vec<PValType>)> = Vec::new();
    let mut func_types: Vec<u32> = Vec::new();
    let mut body_idx = 0usize;

    println!("(wasm-module");
    for payload in Parser::new(0).parse_all(&bytes) {
        match payload.expect("invalid wasm") {
            Payload::TypeSection(reader) => {
                for rec in reader {
                    for sub in rec.expect("bad rec").into_types() {
                        if let wasmparser::CompositeInnerType::Func(f) = sub.composite_type.inner {
                            types.push((f.params().to_vec(), f.results().to_vec()));
                        }
                    }
                }
            }
            Payload::FunctionSection(reader) => {
                for ty in reader {
                    func_types.push(ty.expect("bad func type"));
                }
            }
            Payload::CodeSectionEntry(body) => {
                let ty_idx = func_types[body_idx] as usize;
                let (params, results) = &types[ty_idx];
                let mut locals = Vec::new();
                for l in body.get_locals_reader().expect("bad locals") {
                    let (count, vt) = l.expect("bad local");
                    for _ in 0..count {
                        locals.push(vt);
                    }
                }

                let mut ops = Vec::new();
                let mut supported = params.iter().all(|t| pval_to_str(*t).is_some())
                    && results.iter().all(|t| pval_to_str(*t).is_some())
                    && locals.iter().all(|t| pval_to_str(*t).is_some());

                if supported {
                    let reader = body.get_operators_reader().expect("bad ops");
                    let all_ops: Vec<_> = reader.into_iter().map(|o| o.expect("op")).collect();
                    // Drop trailing function End
                    let slice = if matches!(all_ops.last(), Some(Operator::End)) {
                        &all_ops[..all_ops.len() - 1]
                    } else {
                        &all_ops[..]
                    };
                    for op in slice {
                        if let Some(s) = op_to_sexpr(op) {
                            ops.push(s);
                        } else {
                            supported = false;
                            break;
                        }
                    }
                }

                if supported {
                    let p_str: Vec<_> = params.iter().map(|t| pval_to_str(*t).unwrap()).collect();
                    let r_str: Vec<_> = results.iter().map(|t| pval_to_str(*t).unwrap()).collect();
                    let l_str: Vec<_> = locals.iter().map(|t| pval_to_str(*t).unwrap()).collect();
                    println!(
                        "  (func {} (params {}) (results {}) (locals {}) (body {}))",
                        body_idx,
                        p_str.join(" "),
                        r_str.join(" "),
                        l_str.join(" "),
                        ops.join(" ")
                    );
                }
                body_idx += 1;
            }
            _ => {}
        }
    }
    println!(")");
}

fn encode_instruction(tok: &str) -> Instruction<'static> {
    let t = tok.trim().trim_start_matches('(').trim_end_matches(')');
    let parts: Vec<&str> = t.split_whitespace().collect();
    match parts.as_slice() {
        ["nop"] => Instruction::Nop,
        ["unreachable"] => Instruction::Unreachable,
        ["drop"] => Instruction::Drop,
        ["select"] => Instruction::Select,
        ["return"] => Instruction::Return,
        ["local-get", i] => Instruction::LocalGet(i.parse().unwrap()),
        ["local-set", i] => Instruction::LocalSet(i.parse().unwrap()),
        ["local-tee", i] => Instruction::LocalTee(i.parse().unwrap()),
        ["i32-const", v] => Instruction::I32Const(v.parse().unwrap()),
        ["i64-const", v] => Instruction::I64Const(v.parse().unwrap()),
        ["i32-add"] => Instruction::I32Add,
        ["i32-sub"] => Instruction::I32Sub,
        ["i32-mul"] => Instruction::I32Mul,
        ["i32-div-s"] => Instruction::I32DivS,
        ["i32-div-u"] => Instruction::I32DivU,
        ["i32-rem-s"] => Instruction::I32RemS,
        ["i32-rem-u"] => Instruction::I32RemU,
        ["i32-and"] => Instruction::I32And,
        ["i32-or"] => Instruction::I32Or,
        ["i32-xor"] => Instruction::I32Xor,
        ["i32-shl"] => Instruction::I32Shl,
        ["i32-shr-s"] => Instruction::I32ShrS,
        ["i32-shr-u"] => Instruction::I32ShrU,
        ["i32-rotl"] => Instruction::I32Rotl,
        ["i32-rotr"] => Instruction::I32Rotr,
        ["i32-clz"] => Instruction::I32Clz,
        ["i32-ctz"] => Instruction::I32Ctz,
        ["i32-popcnt"] => Instruction::I32Popcnt,
        ["i32-eqz"] => Instruction::I32Eqz,
        ["i32-eq"] => Instruction::I32Eq,
        ["i32-ne"] => Instruction::I32Ne,
        ["i32-lt-s"] => Instruction::I32LtS,
        ["i32-lt-u"] => Instruction::I32LtU,
        ["i32-gt-s"] => Instruction::I32GtS,
        ["i32-gt-u"] => Instruction::I32GtU,
        ["i32-le-s"] => Instruction::I32LeS,
        ["i32-le-u"] => Instruction::I32LeU,
        ["i32-ge-s"] => Instruction::I32GeS,
        ["i32-ge-u"] => Instruction::I32GeU,
        ["i64-add"] => Instruction::I64Add,
        ["i64-sub"] => Instruction::I64Sub,
        ["i64-mul"] => Instruction::I64Mul,
        ["i64-and"] => Instruction::I64And,
        ["i64-or"] => Instruction::I64Or,
        ["i64-xor"] => Instruction::I64Xor,
        ["i64-shl"] => Instruction::I64Shl,
        ["i64-shr-s"] => Instruction::I64ShrS,
        ["i64-shr-u"] => Instruction::I64ShrU,
        ["i32-wrap-i64"] => Instruction::I32WrapI64,
        ["i64-extend-i32-s"] => Instruction::I64ExtendI32S,
        ["i64-extend-i32-u"] => Instruction::I64ExtendI32U,
        ["if", "i32"] => Instruction::If(BlockType::Result(ValType::I32)),
        ["if", "i64"] => Instruction::If(BlockType::Result(ValType::I64)),
        ["if"] => Instruction::If(BlockType::Empty),
        ["else"] => Instruction::Else,
        ["end"] => Instruction::End,
        _ => panic!("unsupported instruction token: {}", tok),
    }
}

fn patch_wasm(in_path: &str, target_idx: usize, body_file: &str, out_path: &str) {
    let bytes = fs::read(in_path).expect("failed to read input .wasm");
    let body_text = fs::read_to_string(body_file).expect("failed to read body file");

    let mut new_fn = Function::new(vec![]);
    for line in body_text.lines().map(|l| l.trim()).filter(|l| !l.is_empty()) {
        new_fn.instruction(&encode_instruction(line));
    }
    new_fn.instruction(&Instruction::End);

    let mut module = Module::new();
    let mut code_sec = CodeSection::new();
    let mut seen_code = false;
    let mut cur_idx = 0usize;

    for payload in Parser::new(0).parse_all(&bytes) {
        match payload.expect("invalid wasm") {
            Payload::Version { .. } | Payload::End(_) => {}
            Payload::CodeSectionStart { .. } => {
                seen_code = true;
            }
            Payload::CodeSectionEntry(body) => {
                if cur_idx == target_idx {
                    code_sec.function(&new_fn);
                } else {
                    code_sec.raw(body.as_bytes());
                }
                cur_idx += 1;
            }
            other => {
                if seen_code {
                    module.section(&code_sec);
                    seen_code = false;
                }
                if let Some((id, range)) = other.as_section() {
                    module.section(&RawSection {
                        id,
                        data: &bytes[range],
                    });
                }
            }
        }
    }
    if seen_code {
        module.section(&code_sec);
    }

    let out_bytes = module.finish();
    wasmparser::validate(&out_bytes).expect("patched .wasm failed validation!");
    fs::write(out_path, out_bytes).expect("failed to write output .wasm");
    eprintln!("Patched function {} -> {} (validated OK)", target_idx, out_path);
}

const USAGE: &str = "Usage:
  wasm-sexpr-bridge extract <in.wasm>
  wasm-sexpr-bridge patch <in.wasm> <func_idx> <body.sexpr> <out.wasm>
  wasm-sexpr-bridge windows <in.wasm>
  wasm-sexpr-bridge optimize <in.wasm> <out.wasm> [--rules <rules.sexpr>]...
  wasm-sexpr-bridge targets [--rules <rules.sexpr>]... [--top <n>] <in.wasm>...
  wasm-sexpr-bridge propose [--rules <rules.sexpr>]... [--top <n>] <in.wasm>...
  wasm-sexpr-bridge to-shen <rules.sexpr>";

fn fail(msg: String) -> ! {
    eprintln!("error: {}", msg);
    std::process::exit(1);
}

fn load_rules(rule_files: &[String]) -> Vec<window::Rule> {
    let mut rules = Vec::new();
    for path in rule_files {
        let text = fs::read_to_string(path).unwrap_or_else(|e| fail(format!("{}: {}", path, e)));
        rules.extend(window::parse_rules(&text).unwrap_or_else(|e| fail(format!("{}: {}", path, e))));
    }
    rules
}

/// Split `--rules <file>` and `--top <n>` from positional arguments.
fn parse_flags(args: &[String]) -> (Vec<String>, usize, Vec<String>) {
    let (mut rule_files, mut top, mut rest) = (Vec::new(), 200usize, Vec::new());
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--rules" => rule_files.push(it.next().unwrap_or_else(|| fail(USAGE.to_string())).clone()),
            "--top" => {
                let n = it.next().and_then(|n| n.parse().ok());
                top = n.unwrap_or_else(|| fail(USAGE.to_string()));
            }
            _ => rest.push(a.clone()),
        }
    }
    (rule_files, top, rest)
}

fn windows_cmd(in_path: &str) {
    let bytes = fs::read(in_path).expect("failed to read input .wasm");
    module::print_windows(&bytes).unwrap_or_else(|e| fail(e));
}

fn optimize_cmd(in_path: &str, out_path: &str, rule_files: &[String]) {
    let bytes = fs::read(in_path).expect("failed to read input .wasm");
    let rules = load_rules(rule_files);
    let (out, stats) = module::optimize_module(&bytes, &rules).unwrap_or_else(|e| fail(e));
    fs::write(out_path, &out).expect("failed to write output .wasm");
    eprintln!(
        "{} rules; {} functions ({} changed); {} windows ({} rewritten, {} rejected); {} loops collapsed; {} branches folded; code {} -> {} bytes; module {} -> {} bytes (validated OK)",
        rules.len(),
        stats.functions,
        stats.functions_changed,
        stats.windows,
        stats.windows_rewritten,
        stats.windows_rejected,
        stats.loops_collapsed,
        stats.branches_folded,
        stats.bytes_before,
        stats.bytes_after,
        bytes.len(),
        out.len()
    );
}

/// Mine the corpus for what the current rules leave behind.
fn mine(rule_files: &[String], top: usize, inputs: &[String]) -> Vec<learn::Target> {
    if inputs.is_empty() {
        fail(USAGE.to_string());
    }
    let rules = load_rules(rule_files);
    let mut miner = learn::Miner::default();
    for path in inputs {
        let bytes = fs::read(path).unwrap_or_else(|e| fail(format!("{}: {}", path, e)));
        module::mine_module(&bytes, &rules, &mut miner).unwrap_or_else(|e| fail(format!("{}: {}", path, e)));
    }
    miner.targets(top)
}

fn targets_cmd(args: &[String]) {
    let (rule_files, top, inputs) = parse_flags(args);
    for t in mine(&rule_files, top, &inputs) {
        println!("{}", t.show());
    }
}

fn propose_cmd(args: &[String]) {
    let (rule_files, top, inputs) = parse_flags(args);
    let targets = mine(&rule_files, top, &inputs);
    let rules = learn::propose_rules(&targets, 2);
    eprintln!("{} targets; {} candidate rules (unproven: certify them before use)", targets.len(), rules.len());
    for r in rules {
        println!("{}", r);
    }
}

fn to_shen_cmd(path: &str) {
    let rules = load_rules(&[path.to_string()]);
    print!("{}", learn::rules_to_shen(&rules, path));
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str());
    match (cmd, args.len()) {
        (Some("extract"), 3) => extract_wasm(&args[2]),
        (Some("patch"), 6) => patch_wasm(&args[2], args[3].parse().unwrap(), &args[4], &args[5]),
        (Some("windows"), 3) => windows_cmd(&args[2]),
        (Some("optimize"), n) if n >= 4 => {
            let (rule_files, _, rest) = parse_flags(&args[4..]);
            if !rest.is_empty() {
                fail(USAGE.to_string());
            }
            optimize_cmd(&args[2], &args[3], &rule_files)
        }
        (Some("targets"), _) => targets_cmd(&args[2..]),
        (Some("propose"), _) => propose_cmd(&args[2..]),
        (Some("to-shen"), 3) => to_shen_cmd(&args[2]),
        _ => fail(USAGE.to_string()),
    }
}
