use super::*;

const RULES: &str = include_str!("../../rules/generic.sexpr");
const I32: Ty = Ty::I32;
const I64: Ty = Ty::I64;

fn rules() -> Vec<Rule> {
    parse_rules(RULES).expect("rules/generic.sexpr must parse")
}

fn c32(v: i32) -> Op {
    Op::Const(I32, v as u32 as u64)
}

/// Lift, optimize and lower `ops`; scratch locals start after `lt`.
fn roundtrip(ops: &[Op], lt: &[Option<Ty>], rules: &[Rule]) -> (Vec<Op>, Vec<Ty>) {
    let mut w = lift(ops, lt).expect("liftable");
    optimize_window(&mut w, rules, 7).expect("differential test");
    let mut pool = TempPool::new(lt.len() as u32);
    let out = lower(&w, &mut pool).expect("lowerable");
    (out, pool.types)
}

fn run(ops: &[Op], locals: &mut [u64]) -> Option<Vec<u64>> {
    interp(ops, locals, &[], 0)
}

fn n(name: &str) -> Op {
    Op::Num(num_by_name(name).unwrap())
}

#[test]
fn evaluator_matches_wasm_edge_cases() {
    let min = i32::MIN as u32 as u64;
    let m1 = u32::MAX as u64;
    assert_eq!(eval_num(0x6D, &[min, m1]), None); // i32.div_s overflow traps
    assert_eq!(eval_num(0x6F, &[min, m1]), Some(0)); // i32.rem_s does not
    assert_eq!(eval_num(0x6E, &[5, 0]), None);
    assert_eq!(eval_num(0x74, &[1, 33]), Some(2)); // shift count is masked
    assert_eq!(eval_num(0x75, &[min, 31]), Some(m1));
    assert_eq!(eval_num(0x77, &[0x8000_0001, 1]), Some(3));
    assert_eq!(eval_num(0x67, &[0]), Some(32));
    assert_eq!(eval_num(0x7A, &[0]), Some(64));
    assert_eq!(eval_num(0x7F, &[i64::MIN as u64, u64::MAX]), None);
    assert_eq!(eval_num(0x86, &[1, 65]), Some(2));
    assert_eq!(eval_num(0xAC, &[m1]), Some(u64::MAX));
    assert_eq!(eval_num(0xAD, &[m1]), Some(m1));
    assert_eq!(eval_num(0xC0, &[0x80]), Some(0xFFFF_FF80));
    assert_eq!(eval_num(0xC4, &[0x8000_0000]), Some(0xFFFF_FFFF_8000_0000));
    assert_eq!(eval_num(0x48, &[m1, 0]), Some(1)); // -1 <s 0
    assert_eq!(eval_num(0x49, &[m1, 0]), Some(0)); // not unsigned
}

#[test]
fn opcode_names_round_trip() {
    for code in 0u8..=255 {
        match (num_sig(code), num_name(code)) {
            (Some(_), Some(n)) => assert_eq!(num_by_name(&n), Some(code)),
            (None, None) => {}
            _ => panic!("table mismatch at {:#x}", code),
        }
    }
    assert_eq!(num_by_name("i32-add"), Some(0x6A));
    assert_eq!(num_by_name("i64-rotr"), Some(0x8A));
    assert_eq!(num_by_name("i32-ge-u"), Some(0x4F));
    assert_eq!(num_by_name("f32-add"), None);
}

#[test]
fn leb_and_op_encoding_round_trip() {
    let mut rng = Rng(42);
    for _ in 0..2000 {
        let v = rng.value();
        let op = match rng.below(5) {
            0 => Op::Const(I32, v & 0xFFFF_FFFF),
            1 => Op::Const(I64, v),
            2 => Op::LocalGet(v as u32),
            3 => Op::LocalTee(v as u32),
            _ => Op::LocalSet(v as u32),
        };
        let mut b = Vec::new();
        encode_op(&op, &mut b);
        assert_eq!(decode_op(&b, true), Some(op));
    }
    assert_eq!(decode_op(&[0x41, 0x7F], true), Some(c32(-1)));
    assert_eq!(decode_op(&[0x28, 0x02, 0x10], true), Some(Op::Load(0x28, 2, 16)));
    assert_eq!(decode_op(&[0x28, 0x02, 0x10], false), None); // memory not modelled
    assert_eq!(decode_op(&[0x28, 0x42, 0x00, 0x10], true), None); // multi-memory load
    assert_eq!(decode_op(&[0x2A, 0x02, 0x00], true), None); // f32.load is a barrier
    assert_eq!(decode_op(&[0x92], true), None); // f32.add is a barrier
    assert_eq!(decode_op(&[0x1C, 0x01, 0x7F], true), None); // typed select is a barrier
}

#[test]
fn readme_peephole_shrinks() {
    // ((x*8)+0) ^ ((x-x)+(x*4))  ==>  (x<<3) ^ (x<<2)
    let g = Op::LocalGet(0);
    let ops = vec![
        g, c32(8), n("i32-mul"), c32(0), n("i32-add"),
        g, g, n("i32-sub"), g, c32(4), n("i32-mul"), n("i32-add"),
        n("i32-xor"),
    ];
    let (out, temps) = roundtrip(&ops, &[Some(I32)], &rules());
    assert!(temps.is_empty());
    assert_eq!(
        out,
        vec![g, c32(3), n("i32-shl"), g, c32(2), n("i32-shl"), n("i32-xor")]
    );
}

#[test]
fn constants_fold_but_traps_do_not() {
    let (out, _) = roundtrip(&[c32(6), c32(7), n("i32-mul")], &[], &[]);
    assert_eq!(out, vec![c32(42)]);
    let ops = vec![c32(1), c32(0), n("i32-div-u")];
    let (out, _) = roundtrip(&ops, &[], &[]);
    assert_eq!(out, ops);
}

#[test]
fn unused_trapping_value_is_kept() {
    let lt = [Some(I32), Some(I32)];
    let ops = vec![Op::LocalGet(0), Op::LocalGet(1), n("i32-div-u"), Op::Drop, c32(5)];
    let (out, _) = roundtrip(&ops, &lt, &rules());
    assert_eq!(out, ops);
    // ...but a division that provably cannot trap is dead code.
    let ops = vec![Op::LocalGet(0), c32(3), n("i32-div-u"), Op::Drop, c32(5)];
    let (out, _) = roundtrip(&ops, &lt, &rules());
    assert_eq!(out, vec![c32(5)]);
}

#[test]
fn rules_never_delete_a_trap() {
    // (x / y) & 0 must still trap when y == 0, so and-zero may not fire...
    let lt = [Some(I32), Some(I32)];
    let ops = vec![Op::LocalGet(0), Op::LocalGet(1), n("i32-div-s"), c32(0), n("i32-and")];
    let (out, _) = roundtrip(&ops, &lt, &rules());
    assert_eq!(out, ops);
    // ...and neither may sub-self.
    let d = [Op::LocalGet(0), Op::LocalGet(1), n("i32-rem-u")];
    let mut ops = d.to_vec();
    ops.extend(d);
    ops.push(n("i32-sub"));
    let (out, _) = roundtrip(&ops, &lt, &rules());
    assert!(out.contains(&n("i32-rem-u")));
    for (x, y) in [(7u64, 0u64), (7, 2)] {
        let (mut a, mut b) = (vec![x, y], vec![x, y, 0, 0]);
        assert_eq!(run(&ops, &mut a), run(&out, &mut b));
    }
}

#[test]
fn parallel_assignment_is_preserved() {
    // swap(l0, l1) through the stack: both reads must precede both writes.
    let lt = [Some(I32), Some(I32)];
    let ops = vec![Op::LocalGet(0), Op::LocalGet(1), Op::LocalSet(0), Op::LocalSet(1)];
    let (out, _) = roundtrip(&ops, &lt, &[]);
    let (mut a, mut b) = (vec![1, 2], vec![1, 2]);
    run(&ops, &mut a).unwrap();
    run(&out, &mut b).unwrap();
    assert_eq!(a, vec![2, 1]);
    assert_eq!(b, vec![2, 1]);
}

#[test]
fn tee_pattern_survives() {
    let lt = [Some(I32), Some(I32)];
    let ops = vec![Op::LocalGet(0), c32(1), n("i32-add"), Op::LocalTee(1)];
    let (out, temps) = roundtrip(&ops, &lt, &[]);
    assert_eq!(out, ops);
    assert!(temps.is_empty());
}

#[test]
fn rule_file_is_sound_under_testing() {
    // Not a proof (Z3 does that), but every shipped rule must survive 20k
    // concrete inputs, including trap behaviour.
    let mut rng = Rng(0xC0FFEE);
    for rule in rules() {
        let mut dag = Dag::default();
        let binds: Vec<Option<usize>> = rule
            .vars
            .iter()
            .enumerate()
            .map(|(i, (_, t))| Some(dag.intern(Node::Input(i as u32, *t))))
            .collect();
        fn inst(d: &mut Dag, p: &Pat, b: &[Option<usize>]) -> usize {
            match p {
                Pat::Var(v) => b[*v].unwrap(),
                Pat::Const(t, v) => d.intern(Node::Const(*t, *v)),
                Pat::Num(c, ps) => {
                    let a = ps.iter().map(|p| inst(d, p, b)).collect();
                    d.intern(Node::Num(*c, a))
                }
                Pat::Select(ps) => {
                    let a: Vec<usize> = ps.iter().map(|p| inst(d, p, b)).collect();
                    d.intern(Node::Select(a[0], a[1], a[2]))
                }
            }
        }
        let l = inst(&mut dag, &rule.lhs, &binds);
        let r = inst(&mut dag, &rule.rhs, &binds);
        for _ in 0..20_000 {
            let vals: Vec<u64> = rule.vars.iter().map(|_| rng.value()).collect();
            let all = dag.eval_all(&|n| if let Node::Input(i, _) = n { vals[*i as usize] } else { 0 }, 0);
            assert_eq!(all[l], all[r], "rule {} is wrong for {:x?}", rule.name, vals);
        }
    }
}

#[test]
fn unsound_rule_is_caught_by_differential_test() {
    let bad = parse_rules("(rule bad ((x i32)) (i32-shr-s x (i32-const 1)) (i32-shr-u x (i32-const 1)))")
        .unwrap();
    let mut w = lift(&[Op::LocalGet(0), c32(1), n("i32-shr-s")], &[Some(I32)]).unwrap();
    let before = w.stack.clone();
    assert!(optimize_window(&mut w, &bad, 1).is_err());
    assert_eq!(w.stack, before);
}

#[test]
fn rule_parser_rejects_bad_rules() {
    assert!(parse_rules("(rule a ((x i32)) (i32-add x (i64-const 0)) x)").is_err());
    assert!(parse_rules("(rule a ((x i32)) (i32-add x x) (i64-extend-i32-s x))").is_err());
    assert!(parse_rules("(rule a ((x i32)) (i32-add x x) y)").is_err());
    assert!(parse_rules("(rule a ((x i32)) x x)").is_err());
    assert!(parse_rules("(rule a ((x f32)) (i32-add x x) x)").is_err());
    assert!(parse_rules("(rule a ((x i32)) (i32-frob x x) x)").is_err());
    assert!(parse_rules("(rule a ((x i32)) (i32-add x x) x").is_err());
}


#[test]
fn shared_values_use_scratch_locals_and_decls_grow() {
    // (a*b + 1) used twice: one scratch local, one tee, one get.
    let lt = [Some(I64), Some(I64)];
    let e = [Op::LocalGet(0), Op::LocalGet(1), n("i64-mul"), Op::Const(I64, 1), n("i64-add")];
    let mut ops = e.to_vec();
    ops.extend(e);
    ops.push(n("i64-rotl"));
    let (out, temps) = roundtrip(&ops, &lt, &[]);
    assert_eq!(temps, vec![I64]);
    let mut want = e.to_vec();
    want.extend([Op::LocalTee(2), Op::LocalGet(2), n("i64-rotl")]);
    assert_eq!(out, want);

    assert_eq!(extend_local_decls(&[0x00], &[I64, I64, I32]), Some(vec![0x02, 0x02, 0x7E, 0x01, 0x7F]));
    assert_eq!(
        extend_local_decls(&[0x01, 0x03, 0x7C], &[I32]),
        Some(vec![0x02, 0x03, 0x7C, 0x01, 0x7F])
    );
}

// ---------------------------------------------------------------------------
// Windows that use values already on the stack, and loads
// ---------------------------------------------------------------------------

/// A random well-typed program over the given locals. It may consume the
/// values in `stack` (the operand stack on entry) and read memory.
fn random_program(rng: &mut Rng, lt: &[Ty], stack: &[Ty], len: usize, loads: bool) -> Vec<Op> {
    let nums: Vec<u8> = (0u8..=255).filter(|c| num_sig(*c).is_some()).collect();
    let mut st: Vec<Ty> = stack.to_vec();
    let mut ops = Vec::new();
    let mut tries = 0;
    while ops.len() < len && tries < 10_000 {
        tries += 1;
        let n = st.len();
        match rng.below(14) {
            0 | 1 | 2 => {
                let i = rng.below(lt.len());
                st.push(lt[i]);
                ops.push(Op::LocalGet(i as u32));
            }
            3 => {
                let t = if rng.below(2) == 0 { I32 } else { I64 };
                let v = if rng.below(2) == 0 { rng.below(9) as u64 } else { rng.value() };
                st.push(t);
                ops.push(Op::Const(t, v & t.mask()));
            }
            4 if n > 0 => {
                let locals: Vec<usize> = (0..lt.len()).filter(|i| lt[*i] == st[n - 1]).collect();
                let i = locals[rng.below(locals.len())] as u32;
                if rng.below(2) == 0 {
                    st.pop();
                    ops.push(Op::LocalSet(i));
                } else {
                    ops.push(Op::LocalTee(i));
                }
            }
            5 if n > 0 && rng.below(3) == 0 => {
                st.pop();
                ops.push(Op::Drop);
            }
            6 if n >= 3 && st[n - 1] == I32 && st[n - 2] == st[n - 3] => {
                st.truncate(n - 2);
                ops.push(Op::Select);
            }
            7 if loads && n > 0 && st[n - 1] == I32 => {
                const CODES: [u8; 6] = [0x28, 0x29, 0x2C, 0x2D, 0x2F, 0x35];
                let code = CODES[rng.below(CODES.len())];
                st[n - 1] = load_ty(code).unwrap();
                ops.push(Op::Load(code, 0, rng.below(3) as u32 * 4));
            }
            _ => {
                let code = nums[rng.below(nums.len())];
                let (ar, at, rt) = num_sig(code).unwrap();
                if n >= ar && st[n - ar..].iter().all(|t| *t == at) {
                    st.truncate(n - ar);
                    st.push(rt);
                    ops.push(Op::Num(code));
                }
            }
        }
    }
    ops
}

#[test]
fn random_programs_keep_their_meaning() {
    let lt = [I32, I64, I32, I64];
    let opt_lt: Vec<Option<Ty>> = lt.iter().map(|t| Some(*t)).collect();
    let rules = rules();
    let mut rng = Rng(0x5EED);
    let (mut shrunk, mut trapped, mut in_place, mut unlowerable, mut untyped_select) = (0, 0, 0, 0, 0);
    for case in 0..6000 {
        let len = 1 + rng.below(40);
        // Half the cases start with values already on the stack.
        let depth = if case % 2 == 0 { 0 } else { rng.below(5) };
        let entry: Vec<Ty> = (0..depth).map(|_| if rng.below(2) == 0 { I32 } else { I64 }).collect();
        let ops = random_program(&mut rng, &lt, &entry, len, case % 3 == 0);

        // The only op the lifter may refuse here is a `select` between two
        // entry values nothing has typed yet (they could be floats).
        let Some(mut w) = lift(&ops, &opt_lt) else {
            assert!(depth >= 2 && ops.contains(&Op::Select));
            untyped_select += 1;
            continue;
        };
        assert!(w.consumed as usize <= depth);
        optimize_window(&mut w, if case % 4 == 0 { &[] } else { &rules }, 7).expect("differential test");
        let mut pool = TempPool::new(lt.len() as u32);
        let Some(out) = lower(&w, &mut pool) else {
            // Only legal when an entry value of unknown type would have to move.
            assert!((0..w.consumed as usize).any(|k| w.dag.stackin_ty[k].is_none()));
            unlowerable += 1;
            continue;
        };
        let temps = pool.types;
        if w.consumed > 0 && temps.is_empty() {
            in_place += 1;
        }
        if encode_ops(&out).len() < encode_ops(&ops).len() {
            shrunk += 1;
        }
        for trial in 0..30 {
            let init: Vec<u64> = lt.iter().map(|t| rng.value() & t.mask()).collect();
            let stack: Vec<u64> = entry.iter().map(|t| rng.value() & t.mask()).collect();
            let mut a = init.clone();
            let mut b = init.clone();
            b.resize(lt.len() + temps.len(), 0xDEAD);
            let ra = interp(&ops, &mut a, &stack, trial);
            let rb = interp(&out, &mut b, &stack, trial);
            assert_eq!(ra, rb, "stack differs\n in: {:?}\nout: {:?}\ninit: {:x?} {:x?}", ops, out, init, stack);
            if ra.is_some() {
                assert_eq!(a[..], b[..lt.len()], "locals differ\n in: {:?}\nout: {:?}", ops, out);
            } else {
                trapped += 1;
            }
        }
    }
    assert!(shrunk > 1000, "optimizer should usually win on random code ({})", shrunk);
    assert!(trapped > 1000, "test should exercise traps ({})", trapped);
    assert!(in_place > 500, "entry values should usually be used where they lie ({})", in_place);
    assert!(unlowerable < 300, "{}", unlowerable);
    assert!(untyped_select < 300, "{}", untyped_select);
}

#[test]
fn values_from_barriers_are_used_in_place() {
    // <call result>; 8; mul; 0; add   ==>   3; shl      (no scratch local)
    let lt = [Some(I32)];
    let ops = [c32(8), n("i32-mul"), c32(0), n("i32-add")];
    let (out, temps) = roundtrip(&ops, &lt, &rules());
    assert_eq!(out, vec![c32(3), n("i32-shl")]);
    assert!(temps.is_empty());

    // [a b] sub; l0; add: both entry values, in order, then a local.
    let ops = [n("i32-sub"), Op::LocalGet(0), n("i32-add"), c32(0), n("i32-or")];
    let (out, temps) = roundtrip(&ops, &lt, &rules());
    assert_eq!(out, vec![n("i32-sub"), Op::LocalGet(0), n("i32-add")]);
    assert!(temps.is_empty());

    // An entry value that is just dropped needs no type.
    let w = lift(&[Op::Drop, c32(1), c32(2), n("i32-add")], &lt).unwrap();
    assert_eq!((w.consumed, w.dag.stackin_ty[0]), (1, None));
    let (out, _) = roundtrip(&[Op::Drop, c32(1), c32(2), n("i32-add")], &lt, &[]);
    assert_eq!(out, vec![Op::Drop, c32(3)]);

    // [a b] used in the wrong order: they have to go through scratch locals.
    let ops = [Op::LocalSet(0), c32(1), n("i32-add"), Op::LocalGet(0), n("i32-sub"), c32(0), n("i32-add")];
    let w = lift(&ops, &lt).unwrap();
    assert_eq!(w.consumed, 2);
    let (out, _) = roundtrip(&ops, &lt, &rules());
    for (a, b) in [(5u64, 9u64), (0, u32::MAX as u64)] {
        let (mut x, mut y) = (vec![0], vec![0, 0, 0, 0]);
        assert_eq!(interp(&ops, &mut x, &[a, b], 0), interp(&out, &mut y, &[a, b], 0));
        assert_eq!(x[0], y[0]);
    }
}

#[test]
fn equal_loads_are_loaded_once_and_unused_loads_stay() {
    let lt = [Some(I32), Some(I32)];
    let load = [Op::LocalGet(0), Op::Load(0x28, 2, 8)];
    // a[2] + a[2]
    let mut ops = load.to_vec();
    ops.extend(load);
    ops.push(n("i32-add"));
    let (out, temps) = roundtrip(&ops, &lt, &[]);
    assert_eq!(temps, vec![I32]);
    assert_eq!(out, vec![load[0], load[1], Op::LocalTee(2), Op::LocalGet(2), n("i32-add")]);
    // A load whose value is unused can still trap, so it stays.
    let ops = [load[0], load[1], Op::Drop, c32(1)];
    let (out, _) = roundtrip(&ops, &lt, &rules());
    assert_eq!(out, ops.to_vec());
    // x & 0 may not delete it either.
    let ops = [load[0], load[1], c32(0), n("i32-and"), Op::LocalSet(1)];
    let (out, _) = roundtrip(&ops, &lt, &rules());
    assert!(out.contains(&load[1]));
}

// ---------------------------------------------------------------------------
// Whole bodies: a tiny assembler and a reference interpreter
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum It {
    P(Op),
    Raw(Vec<u8>),
}

fn p(ops: &[Op]) -> Vec<It> {
    ops.iter().map(|o| It::P(*o)).collect()
}

fn raw(bytes: &[u8]) -> It {
    It::Raw(bytes.to_vec())
}

/// Assemble a body: local declarations, one operator per item, final `end`.
fn assemble(decls: &[u8], items: &[It]) -> (Vec<u8>, Vec<usize>) {
    let mut body = decls.to_vec();
    let mut offs = Vec::new();
    for it in items {
        offs.push(body.len());
        match it {
            It::P(op) => encode_op(op, &mut body),
            It::Raw(r) => body.extend(r),
        }
    }
    offs.push(body.len());
    body.push(0x0B);
    (body, offs)
}

fn optimize(body: &[u8], offs: &[usize], lt: &[Option<Ty>]) -> (Option<Vec<u8>>, Stats) {
    let mut stats = Stats::default();
    let mut warnings = Vec::new();
    let out = optimize_body(body, offs, lt, &rules(), true, &mut stats, &mut |m| warnings.push(m));
    assert!(warnings.is_empty(), "{:?}", warnings);
    (out, stats)
}

const MEM_SIZE: usize = 256;

#[derive(Clone, PartialEq, Debug)]
struct Machine {
    locals: Vec<u64>,
    mem: Vec<u8>,
}

#[derive(PartialEq, Debug)]
enum Stop {
    Trap,
    OutOfFuel,
}

/// Length in bytes of the operator at the start of `b` (test subset only).
fn op_len(b: &[u8]) -> usize {
    let leb = |from: usize| read_uleb(&b[from..]).unwrap().1;
    match b[0] {
        0x02..=0x04 => 2,
        0x0C | 0x0D | 0x10 | 0x20..=0x24 => 1 + leb(1),
        0x28..=0x3E => 1 + leb(1) + leb(1 + leb(1)),
        0x41 | 0x42 => 1 + read_sleb(&b[1..]).unwrap().1,
        0x44 => 9,
        _ => 1,
    }
}

/// Run a body (after its local declarations) on a little machine with real
/// memory, structured control flow, and two "imported" functions:
/// `call 1` scrambles memory, `call 2` maps an i32 to another.
fn execute(code: &[u8], m: &mut Machine, mut fuel: usize) -> Result<Vec<u64>, Stop> {
    let mut starts = Vec::new();
    let mut at = 0;
    while at < code.len() {
        starts.push(at);
        at += op_len(&code[at..]);
    }
    // Matching `else` / `end` for each block start.
    let mut ends = vec![0usize; starts.len()];
    let mut elses = vec![usize::MAX; starts.len()];
    let mut open = Vec::new();
    for (i, s) in starts.iter().enumerate() {
        match code[*s] {
            0x02..=0x04 => open.push(i),
            0x05 => elses[*open.last().unwrap()] = i,
            0x0B => {
                if let Some(o) = open.pop() {
                    ends[o] = i;
                }
            }
            _ => {}
        }
    }
    let mut st: Vec<u64> = Vec::new();
    let mut labels: Vec<(usize, usize, usize)> = Vec::new(); // (start op, stack height, arity)
    let mut pc = 0;
    while pc < starts.len() {
        fuel = fuel.checked_sub(1).ok_or(Stop::OutOfFuel)?;
        let b = &code[starts[pc]..];
        let imm = |from: usize| read_uleb(&b[from..]).unwrap().0;
        let arity = |bt: u8| (bt != 0x40) as usize;
        let mut branch = None;
        match b[0] {
            0x01 => {}
            0x02 | 0x03 => labels.push((pc, st.len(), arity(b[1]))),
            0x04 => {
                let c = st.pop().unwrap() as u32;
                labels.push((pc, st.len(), arity(b[1])));
                if c == 0 {
                    if elses[pc] != usize::MAX {
                        pc = elses[pc];
                    } else {
                        labels.pop();
                        pc = ends[pc];
                    }
                }
            }
            0x05 => {
                let (start, _, _) = labels.pop().unwrap();
                pc = ends[start];
            }
            0x0B => {
                labels.pop();
            }
            0x0C => branch = Some(imm(1) as usize),
            0x0D => {
                if st.pop().unwrap() as u32 != 0 {
                    branch = Some(imm(1) as usize);
                }
            }
            0x10 => match imm(1) {
                1 => m.mem.iter_mut().for_each(|x| *x = x.wrapping_mul(31).wrapping_add(7)),
                _ => {
                    let x = st.pop().unwrap() as u32;
                    st.push(x.wrapping_mul(3).wrapping_add(1) as u64);
                }
            },
            0x1A => {
                st.pop();
            }
            0x1B => {
                let c = st.pop().unwrap();
                let y = st.pop().unwrap();
                let x = st.pop().unwrap();
                st.push(if c as u32 != 0 { x } else { y });
            }
            0x20 => st.push(m.locals[imm(1) as usize]),
            0x21 => m.locals[imm(1) as usize] = st.pop().unwrap(),
            0x22 => m.locals[imm(1) as usize] = *st.last().unwrap(),
            0x28..=0x35 => {
                let Some(Op::Load(code, _, off)) = decode_op(&b[..op_len(b)], true) else { panic!() };
                let ea = (st.pop().unwrap() as u32 as usize) + off as usize;
                let width = load_width(code) as usize;
                if ea + width > MEM_SIZE {
                    return Err(Stop::Trap);
                }
                let mut v = 0u64;
                for k in 0..width {
                    v |= (m.mem[ea + k] as u64) << (8 * k);
                }
                let bits = 8 * width as u32;
                let signed = matches!(code, 0x2C | 0x2E | 0x30 | 0x32 | 0x34);
                if signed && bits < 64 {
                    v = ((v << (64 - bits)) as i64 >> (64 - bits)) as u64;
                }
                st.push(v & load_ty(code).unwrap().mask());
            }
            0x36..=0x3E => {
                let (_, off) = parse_memarg(&b[1..op_len(b)]).unwrap();
                let v = st.pop().unwrap();
                let ea = (st.pop().unwrap() as u32 as usize) + off as usize;
                let width = store_info(b[0]).unwrap().0 as usize;
                if ea + width > MEM_SIZE {
                    return Err(Stop::Trap);
                }
                for k in 0..width {
                    m.mem[ea + k] = (v >> (8 * k)) as u8;
                }
            }
            0x41 | 0x42 => {
                let v = read_sleb(&b[1..]).unwrap().0;
                st.push(if b[0] == 0x41 { v as u32 as u64 } else { v as u64 });
            }
            0x44 => st.push(u64::from_le_bytes(b[1..9].try_into().unwrap())),
            c => {
                let (ar, _, _) = num_sig(c).unwrap_or_else(|| panic!("opcode {:#x}", c));
                let from = st.len() - ar;
                let r = eval_num(c, &st[from..]).ok_or(Stop::Trap)?;
                st.truncate(from);
                st.push(r);
            }
        }
        if let Some(depth) = branch {
            if depth >= labels.len() {
                return Ok(st); // branch out of the function
            }
            labels.truncate(labels.len() - depth);
            let (start, height, arity) = *labels.last().unwrap();
            if code[starts[start]] == 0x03 {
                st.truncate(height);
                pc = start; // re-enter the loop (its label stays)
            } else {
                let keep = st.split_off(st.len() - arity);
                st.truncate(height);
                st.extend(keep);
                labels.pop();
                pc = ends[start];
            }
        }
        pc += 1;
    }
    Ok(st)
}

/// Both bodies on the same inputs: same result, same memory, same trap.
fn assert_same_behaviour(old: &[u8], new: &[u8], lt: &[Option<Ty>], rng: &mut Rng, trials: usize) -> usize {
    let skip_decls = |b: &[u8]| {
        let (groups, mut at) = read_uleb(b).unwrap();
        for _ in 0..groups {
            at += read_uleb(&b[at..]).unwrap().1 + 1;
        }
        at
    };
    let extra = {
        let (g_old, _) = read_uleb(old).unwrap();
        let (g_new, mut at) = read_uleb(new).unwrap();
        let mut count = 0;
        for g in 0..g_new {
            let (c, len) = read_uleb(&new[at..]).unwrap();
            at += len + 1;
            if g >= g_old {
                count += c as usize;
            }
        }
        count
    };
    let mut compared = 0;
    for _ in 0..trials {
        let small = rng.below(3) > 0;
        let locals: Vec<u64> = lt
            .iter()
            .map(|t| {
                let v = if small { rng.below(70) as u64 } else { rng.value() };
                v & t.map_or(u64::MAX, |t| t.mask())
            })
            .collect();
        let mem: Vec<u8> = (0..MEM_SIZE).map(|_| rng.next() as u8).collect();
        let mut a = Machine { locals: locals.clone(), mem: mem.clone() };
        let mut b = a.clone();
        b.locals.resize(lt.len() + extra, 0);
        let ra = execute(&old[skip_decls(old)..], &mut a, 200_000);
        if ra == Err(Stop::OutOfFuel) {
            continue; // e.g. a loop that really does run 2^32 times
        }
        let rb = execute(&new[skip_decls(new)..], &mut b, 400_000);
        assert_eq!(ra, rb, "result differs for locals {:x?}\nold {:02x?}\nnew {:02x?}", locals, old, new);
        assert_eq!(a.mem, b.mem, "memory differs for locals {:x?}\nold {:02x?}\nnew {:02x?}", locals, old, new);
        if ra.is_ok() {
            assert_eq!(a.locals[..], b.locals[..lt.len()], "locals differ\nold {:02x?}\nnew {:02x?}", old, new);
        }
        compared += 1;
    }
    compared
}

const LT8: [Option<Ty>; 8] =
    [Some(I32), Some(I32), Some(I64), Some(I64), Some(I32), Some(I32), Some(I64), None];
/// Declarations for locals 4..8 of `LT8`: 2 x i32, 1 x i64, 1 x f64.
const DECLS8: [u8; 7] = [0x03, 0x02, 0x7F, 0x01, 0x7E, 0x01, 0x7C];

fn check(items: &[It], seed: u64) -> (Option<Vec<u8>>, Stats) {
    let (body, offs) = assemble(&DECLS8, items);
    let (out, stats) = optimize(&body, &offs, &LT8);
    if let Some(new) = &out {
        let compared = assert_same_behaviour(&body, new, &LT8, &mut Rng(seed), 60);
        assert!(compared > 20, "too few comparable runs ({})", compared);
    }
    (out, stats)
}

fn expect(items: &[It], want: &[It]) -> Stats {
    let (out, stats) = check(items, 99);
    let got = out.expect("body should have been rewritten");
    assert_eq!(got[..DECLS8.len()], DECLS8, "no scratch locals expected");
    assert_eq!(got[DECLS8.len()..], assemble(&[], want).0[..], "old {:02x?}", assemble(&DECLS8, items).0);
    stats
}

#[test]
fn arithmetic_on_call_results_and_around_barriers() {
    let call2 = raw(&[0x10, 0x02]);
    let call1 = raw(&[0x10, 0x01]);
    // f(l0) * 8 + 0, kept on the stack across another call, then used.
    let mut items = p(&[Op::LocalGet(0)]);
    items.push(call2.clone());
    items.extend(p(&[c32(8), n("i32-mul"), c32(0), n("i32-add")]));
    items.push(call1.clone());
    items.extend(p(&[Op::LocalGet(1), Op::LocalGet(1), n("i32-xor"), n("i32-add"), Op::LocalSet(4)]));
    let mut want = p(&[Op::LocalGet(0)]);
    want.push(call2);
    want.extend(p(&[c32(3), n("i32-shl")]));
    want.push(call1);
    want.extend(p(&[Op::LocalSet(4)]));
    let stats = expect(&items, &want);
    assert_eq!(stats.windows_rewritten, 2);
}

#[test]
fn short_pure_ifs_become_selects() {
    // l4 = l0 ? l1 + 1 : l1 * 2;   then  l4 + 0
    let mut items = p(&[Op::LocalGet(0)]);
    items.push(raw(&[0x04, 0x7F]));
    items.extend(p(&[Op::LocalGet(1), c32(1), n("i32-add")]));
    items.push(raw(&[0x05]));
    items.extend(p(&[Op::LocalGet(1), c32(2), n("i32-mul")]));
    items.push(raw(&[0x0B]));
    items.extend(p(&[c32(0), n("i32-add"), Op::LocalSet(4)]));
    let want = p(&[
        Op::LocalGet(1), c32(1), n("i32-add"),
        Op::LocalGet(1), c32(1), n("i32-shl"),
        Op::LocalGet(0), Op::Select, Op::LocalSet(4),
    ]);
    expect(&items, &want);

    // if (!l0) l4 = 7;      ==>  l4 = l0 ? l4 : 7
    let mut items = p(&[Op::LocalGet(0), n("i32-eqz")]);
    items.push(raw(&[0x04, 0x40]));
    items.extend(p(&[c32(7), Op::LocalSet(4)]));
    items.push(raw(&[0x0B]));
    let want = p(&[Op::LocalGet(4), c32(7), Op::LocalGet(0), Op::Select, Op::LocalSet(4)]);
    expect(&items, &want);

    // An arm that can trap must stay conditional.
    let mut items = p(&[Op::LocalGet(0)]);
    items.push(raw(&[0x04, 0x7F]));
    items.extend(p(&[Op::LocalGet(1), Op::LocalGet(0), n("i32-div-u")]));
    items.push(raw(&[0x05]));
    items.extend(p(&[c32(0)]));
    items.push(raw(&[0x0B]));
    items.extend(p(&[Op::LocalSet(4)]));
    let (out, _) = check(&items, 5);
    assert!(out.is_none());
}

#[test]
fn branches_on_constants_are_folded() {
    let call1 = raw(&[0x10, 0x01]);
    let store = raw(&[0x36, 0x02, 0x00]);
    let then_arm = || {
        let mut v = p(&[c32(0), Op::LocalGet(1)]);
        v.push(store.clone());
        v
    };
    let else_arm = || vec![call1.clone()];
    for (cond, taken) in [(5, true), (0, false)] {
        // (l0 ^ l0) + cond  is a constant
        let mut items = p(&[Op::LocalGet(0), Op::LocalGet(0), n("i32-xor"), c32(cond), n("i32-add")]);
        items.push(raw(&[0x04, 0x40]));
        items.extend(then_arm());
        items.push(raw(&[0x05]));
        items.extend(else_arm());
        items.push(raw(&[0x0B]));
        let mut want = vec![raw(&[0x02, 0x40])];
        want.extend(if taken { then_arm() } else { else_arm() });
        want.push(raw(&[0x0B]));
        let stats = expect(&items, &want);
        assert_eq!(stats.branches_folded, 1);
    }
    // No else arm and a false condition: the whole `if` goes.
    let mut items = p(&[c32(0)]);
    items.push(raw(&[0x04, 0x40]));
    items.push(call1.clone());
    items.push(raw(&[0x0B]));
    items.push(call1.clone());
    expect(&items, &[call1.clone()]);

    // br_if on a constant inside a block.
    for (cond, taken) in [(1, true), (0, false)] {
        let mut items = vec![raw(&[0x02, 0x40]), call1.clone()];
        items.extend(p(&[c32(cond)]));
        items.push(raw(&[0x0D, 0x00]));
        items.extend([call1.clone(), raw(&[0x0B])]);
        let mut want = vec![raw(&[0x02, 0x40]), call1.clone()];
        if taken {
            want.push(raw(&[0x0C, 0x00]));
        }
        want.extend([call1.clone(), raw(&[0x0B])]);
        expect(&items, &want);
    }

    // `x != 0` and `!!x` as a condition are just `x`.
    let mut items = p(&[Op::LocalGet(0), c32(0), n("i32-ne"), n("i32-eqz"), n("i32-eqz")]);
    items.extend([raw(&[0x04, 0x40]), call1.clone(), raw(&[0x0B])]);
    let mut want = p(&[Op::LocalGet(0)]);
    want.extend([raw(&[0x04, 0x40]), call1.clone(), raw(&[0x0B])]);
    expect(&items, &want);
}

#[test]
fn stores_forward_to_loads_until_something_may_overwrite_them() {
    let store = |off: u8| raw(&[0x36, 0x02, off]);
    let load = |off: u32| Op::Load(0x28, 2, off);
    // a[1] = l1; l4 = a[1]          ==>  a[1] = l1; l4 = l1
    let mut items = p(&[Op::LocalGet(0), Op::LocalGet(1)]);
    items.push(store(4));
    items.extend(p(&[Op::LocalGet(0), load(4), Op::LocalSet(4)]));
    let mut want = p(&[Op::LocalGet(0), Op::LocalGet(1)]);
    want.push(store(4));
    want.extend(p(&[Op::LocalGet(1), Op::LocalSet(4)]));
    expect(&items, &want);

    // A store to the same base at a disjoint offset does not disturb it...
    let mut items = p(&[Op::LocalGet(0), Op::LocalGet(1)]);
    items.push(store(4));
    items.extend(p(&[Op::LocalGet(0), c32(9)]));
    items.push(store(8));
    items.extend(p(&[Op::LocalGet(0), load(4), Op::LocalSet(4)]));
    let (out, _) = check(&items, 1);
    assert!(out.is_some());

    // ...but an overlapping one, a store through another pointer, a call, a
    // change to the pointer itself, or a store to an unknown address all do.
    let spoilers: Vec<Vec<It>> = vec![
        [p(&[Op::LocalGet(0), c32(9)]), vec![store(6)]].concat(),
        [p(&[Op::LocalGet(4), c32(9)]), vec![store(4)]].concat(),
        vec![raw(&[0x10, 0x01])],
        p(&[Op::LocalGet(0), c32(4), n("i32-add"), Op::LocalSet(0)]),
        // a store through a pointer that was itself just loaded
        [p(&[Op::LocalGet(4), load(0), c32(9)]), vec![store(4)]].concat(),
        // the pointer changes, and the load comes after an unrelated barrier
        [p(&[Op::LocalGet(0), c32(4), n("i32-add"), Op::LocalSet(0)]), vec![raw(&[0x44, 0, 0, 0, 0, 0, 0, 0, 0]), raw(&[0x21, 0x07])]].concat(),
    ];
    for spoiler in spoilers {
        let mut items = p(&[Op::LocalGet(0), Op::LocalGet(1)]);
        items.push(store(4));
        items.extend(spoiler);
        items.extend(p(&[Op::LocalGet(0), load(4), Op::LocalSet(4)]));
        let (body, offs) = assemble(&DECLS8, &items);
        let (out, _) = optimize(&body, &offs, &LT8);
        let kept = out.unwrap_or(body);
        assert!(kept.windows(3).any(|w| w == [0x28, 0x02, 0x04]), "load must stay: {:02x?}", kept);
    }

    // A second load of the same slot reuses the first when it is in a local.
    let mut items = p(&[Op::LocalGet(0), load(0), Op::LocalSet(4)]);
    items.push(raw(&[0x44, 0, 0, 0, 0, 0, 0, 0, 0])); // f64.const: a barrier
    items.push(raw(&[0x21, 0x07]));
    items.extend(p(&[Op::LocalGet(0), load(0), Op::LocalSet(5)]));
    let mut want = p(&[Op::LocalGet(0), load(0), Op::LocalSet(4)]);
    want.push(raw(&[0x44, 0, 0, 0, 0, 0, 0, 0, 0]));
    want.push(raw(&[0x21, 0x07]));
    want.extend(p(&[Op::LocalGet(4), Op::LocalSet(5)]));
    expect(&items, &want);
}

/// `loop body; <counter update leaving the condition>; br_if 0 end`
fn post_loop(body: &[Op]) -> Vec<It> {
    let mut v = vec![raw(&[0x03, 0x40])];
    v.extend(p(body));
    v.extend([raw(&[0x0D, 0x00]), raw(&[0x0B])]);
    v
}

/// `block loop <test>; br_if 1; body; br 0 end end`
fn pre_loop(test: &[Op], body: &[Op]) -> Vec<It> {
    let mut v = vec![raw(&[0x02, 0x40]), raw(&[0x03, 0x40])];
    v.extend(p(test));
    v.push(raw(&[0x0D, 0x01]));
    v.extend(p(body));
    v.extend([raw(&[0x0C, 0x00]), raw(&[0x0B]), raw(&[0x0B])]);
    v
}

fn has_loop(body: &[u8]) -> bool {
    // 0x03 0x40 cannot occur inside the immediates these tests use.
    body.windows(2).any(|w| w == [0x03, 0x40])
}

#[test]
fn counted_loops_become_closed_forms() {
    let (g, s, t) = (Op::LocalGet, Op::LocalSet, Op::LocalTee);
    let dec = [g(5), c32(1), n("i32-sub"), t(5)]; // i -= 1; continue while i != 0
    let bound = [g(1), c32(63), n("i32-and"), c32(1), n("i32-add"), s(5)]; // i = (l1 & 63) + 1
    let cases: Vec<(&str, Vec<It>)> = vec![
        ("sum of a counter", {
            let mut v = p(&bound);
            v.extend(post_loop(&[&[g(0), g(5), n("i32-add"), s(0)][..], &dec].concat()));
            v
        }),
        ("parity / xor toggle", {
            let mut v = p(&bound);
            v.extend(post_loop(&[&[g(0), g(4), n("i32-xor"), s(0)][..], &dec].concat()));
            v
        }),
        ("i64 accumulator with an invariant step", {
            let mut v = p(&bound);
            v.extend(post_loop(&[&[g(2), g(3), n("i64-add"), s(2)][..], &dec].concat()));
            v
        }),
        ("affine summand and a derived temporary", {
            let mut v = p(&bound);
            let body = [
                g(5), c32(2), n("i32-shl"), g(1), n("i32-add"), t(4), // l4 = i*4 + l1
                g(0), n("i32-add"), s(0),                              // l0 += l4
            ];
            v.extend(post_loop(&[&body[..], &dec].concat()));
            v
        }),
        ("count up with a signed bound", {
            let mut v = p(&[c32(0), s(5)]);
            let body = [g(0), g(5), n("i32-sub"), s(0), g(5), c32(1), n("i32-add"), t(5), g(1), n("i32-lt-s")];
            v.extend(post_loop(&body));
            v
        }),
        ("count up while <= a constant", {
            let mut v = p(&[g(1), c32(7), n("i32-and"), s(5)]);
            let body = [g(0), g(5), n("i32-add"), s(0), g(5), c32(1), n("i32-add"), t(5), c32(9), n("i32-le-s")];
            v.extend(post_loop(&body));
            v
        }),
        ("count down while >= a constant, unsigned", {
            let mut v = p(&[g(1), c32(7), n("i32-and"), c32(20), n("i32-add"), s(5)]);
            let body = [g(0), c32(2), n("i32-add"), s(0), g(5), c32(1), n("i32-sub"), s(5)];
            v.extend(pre_loop(&[g(5), c32(15), n("i32-ge-u"), n("i32-eqz")], &body));
            v
        }),
        ("pre-test countdown", {
            let mut v = p(&[g(1), c32(63), n("i32-and"), s(5)]);
            let body = [g(0), c32(3), n("i32-add"), s(0), g(5), c32(1), n("i32-sub"), s(5)];
            v.extend(pre_loop(&[g(5), n("i32-eqz")], &body));
            v
        }),
        ("pre-test count up, unsigned", {
            let mut v = p(&[c32(2), s(5)]);
            let body = [g(0), g(5), n("i32-add"), s(0), g(5), c32(1), n("i32-add"), s(5), g(5), s(4)];
            v.extend(pre_loop(&[g(5), g(1), n("i32-ge-u")], &body));
            v
        }),
    ];
    for (name, items) in cases {
        let (out, stats) = check(&items, 0xA11CE);
        let new = out.unwrap_or_else(|| panic!("{}: not rewritten", name));
        assert!(!has_loop(&new), "{}: loop survived {:02x?}", name, new);
        assert_eq!(stats.loops_collapsed, 1, "{}", name);
    }

    // A constant trip count folds all the way: 10 iterations of l0 += 3.
    let mut items = p(&[c32(10), s(5)]);
    items.extend(post_loop(&[&[g(0), c32(3), n("i32-add"), s(0)][..], &dec].concat()));
    let want = p(&[g(0), c32(30), n("i32-add"), s(0), c32(0), s(5)]);
    expect(&items, &want);
}

#[test]
fn loops_outside_the_supported_class_are_left_alone() {
    let (g, s, t) = (Op::LocalGet, Op::LocalSet, Op::LocalTee);
    let dec = [g(5), c32(1), n("i32-sub"), t(5)];
    let bodies: Vec<Vec<Op>> = vec![
        vec![g(0), c32(3), n("i32-mul"), s(0)],                // geometric
        vec![g(0), g(4), n("i32-add"), s(0), g(0), s(4)],      // fibonacci-like
        vec![g(0), g(0), n("i32-add"), s(0)],                  // doubles itself
        vec![g(0), g(1), n("i32-div-u"), s(0)],                // may trap
        vec![g(0), Op::Load(0x28, 2, 0), g(1), n("i32-add"), s(1)], // reads memory
        vec![g(2), g(5), n("i64-extend-i32-u"), n("i64-add"), s(2)], // widened counter
    ];
    for body in bodies {
        let mut items = p(&[g(1), c32(63), n("i32-and"), c32(1), n("i32-add"), s(5)]);
        items.extend(post_loop(&[&body[..], &dec].concat()));
        let (out, stats) = check(&items, 3);
        assert_eq!(stats.loops_collapsed, 0, "{:?}", body);
        assert!(has_loop(&out.unwrap_or(assemble(&DECLS8, &items).0)), "{:?}", body);
    }
    // Steps other than +-1, and `<=` against a variable (may never end).
    let odd_steps: Vec<Vec<Op>> = vec![
        vec![g(0), c32(1), n("i32-add"), s(0), g(5), c32(2), n("i32-sub"), t(5)],
        vec![g(0), c32(1), n("i32-add"), s(0), g(5), c32(1), n("i32-add"), t(5), g(1), n("i32-le-s")],
    ];
    for body in odd_steps {
        let mut items = p(&[c32(0), s(5)]);
        items.extend(post_loop(&body));
        let (body_bytes, offs) = assemble(&DECLS8, &items);
        let (_, stats) = optimize(&body_bytes, &offs, &LT8);
        assert_eq!(stats.loops_collapsed, 0);
    }
}

#[test]
fn closed_forms_are_exact_at_the_wraparound() {
    // The self-check inside the optimizer only runs short loops, so check
    // the algebra itself at trip counts near 2^32 against exact arithmetic.
    let (g, s, t) = (Op::LocalGet, Op::LocalSet, Op::LocalTee);
    let lt = [Some(I32), Some(I32), Some(I64), Some(I64), Some(I32), Some(I32)];
    // l0 += i*5 + l1;  l2 += l3;  l4 ^= l1;  i -= 1;  while i != 0
    let body = [
        g(0), g(5), c32(5), n("i32-mul"), g(1), n("i32-add"), n("i32-add"), s(0),
        g(2), g(3), n("i64-add"), s(2),
        g(4), g(1), n("i32-xor"), s(4),
        g(5), c32(1), n("i32-sub"), t(5),
    ];
    let sum = summarize_loop(&body, &[], true, &lt, &rules()).expect("summarized");
    let mut rng = Rng(77);
    let starts = [0u32, 1, 2, 3, u32::MAX, u32::MAX - 1, 0x8000_0000, 0x8000_0001, 0x7FFF_FFFF, 12345];
    for i0 in starts {
        let init: Vec<u64> = (0..6).map(|k| if k == 5 { i0 as u64 } else { rng.value() & lt[k].unwrap().mask() }).collect();
        // Exact: the loop runs T = i0 times, or 2^32 times when i0 == 0.
        let trips: u128 = if i0 == 0 { 1 << 32 } else { i0 as u128 };
        // sum over t < T of (i0 - t) = T*i0 - T(T-1)/2
        let s_exact = trips * i0 as u128 + (1u128 << 100) - trips * (trips - 1) / 2;
        let want0 = (init[0] as u128 + 5 * s_exact + trips * init[1] as u128) as u32;
        let want2 = (init[2] as u128).wrapping_add(trips.wrapping_mul(init[3] as u128)) as u64;
        let want4 = if trips % 2 == 1 { init[4] ^ init[1] } else { init[4] };
        let vals = sum.dag.eval_all(&|n| if let Node::Input(k, _) = n { init[*k as usize] } else { 0 }, 0);
        let get = |k: u32| vals[sum.finals.iter().find(|f| f.0 == k).unwrap().1].unwrap();
        assert_eq!(get(0) as u32, want0, "sum, i0 = {:#x}", i0);
        assert_eq!(get(2), want2, "i64, i0 = {:#x}", i0);
        assert_eq!(get(4), want4, "xor, i0 = {:#x}", i0);
        assert_eq!(get(5), 0, "counter, i0 = {:#x}", i0);
    }

    // Count up to a signed bound, pre-test, from negative to positive.
    let test = [g(5), g(1), n("i32-ge-s")];
    let body = [g(0), g(5), n("i32-add"), s(0), g(5), c32(1), n("i32-add"), s(5)];
    let sum = summarize_loop(&test, &body, false, &lt, &rules()).expect("summarized");
    for (i0, bound) in [(-5i32, 7i32), (7, -5), (i32::MIN, i32::MAX), (i32::MAX, i32::MAX), (-1, 0), (3, 3)] {
        let mut init = vec![1000u64, bound as u32 as u64, 0, 0, 0, i0 as u32 as u64];
        let trips = (bound as i128 - i0 as i128).max(0);
        let s_exact = trips * i0 as i128 + trips * (trips - 1) / 2;
        let want0 = (1000i128 + s_exact) as u32;
        let want5 = if trips > 0 { bound } else { i0 } as u32;
        init[0] = 1000;
        let vals = sum.dag.eval_all(&|n| if let Node::Input(k, _) = n { init[*k as usize] } else { 0 }, 0);
        let get = |k: u32| vals[sum.finals.iter().find(|f| f.0 == k).unwrap().1].unwrap();
        assert_eq!(get(0) as u32, want0, "sum {} .. {}", i0, bound);
        assert_eq!(get(5) as u32, want5, "counter {} .. {}", i0, bound);
    }
}

// ---------------------------------------------------------------------------
// Random whole bodies
// ---------------------------------------------------------------------------

const LT7: [Ty; 7] = [I32, I32, I64, I64, I32, I32, I64];

fn types_after(ops: &[Op], st: &mut Vec<Ty>) {
    for op in ops {
        match *op {
            Op::LocalGet(i) => st.push(LT7[i as usize]),
            Op::Const(t, _) => st.push(t),
            Op::LocalSet(_) | Op::Drop => {
                st.pop();
            }
            Op::Select => {
                let n = st.len();
                st.truncate(n - 2);
            }
            Op::Num(code) => {
                let (ar, _, rt) = num_sig(code).unwrap();
                let n = st.len();
                st.truncate(n - ar);
                st.push(rt);
            }
            Op::Load(code, ..) => *st.last_mut().unwrap() = load_ty(code).unwrap(),
            _ => {}
        }
    }
}

/// A short expression leaving one i32; sometimes impure or trapping.
fn random_arm(rng: &mut Rng) -> Vec<It> {
    let ilocal = |rng: &mut Rng| Op::LocalGet([0u32, 1, 4, 5][rng.below(4)]);
    let bin = ["i32-add", "i32-sub", "i32-mul", "i32-and", "i32-xor", "i32-shl", "i32-lt-s"];
    match rng.below(8) {
        0 => p(&[c32(rng.below(5) as i32)]),
        1 => p(&[ilocal(rng)]),
        2 => p(&[ilocal(rng), ilocal(rng), n("i32-div-u")]),
        3 => [p(&[ilocal(rng)]), vec![raw(&[0x10, 0x02])]].concat(),
        _ => p(&[ilocal(rng), c32(rng.below(9) as i32), n(bin[rng.below(bin.len())])]),
    }
}

fn random_cond(rng: &mut Rng) -> Vec<Op> {
    match rng.below(6) {
        0 => vec![c32(0)],
        1 => vec![c32(1 + rng.below(3) as i32)],
        2 => vec![Op::LocalGet(0), n("i32-eqz")],
        3 => vec![Op::LocalGet(1), c32(0), n("i32-ne")],
        4 => vec![Op::LocalGet(4), Op::LocalGet(4), n("i32-sub")],
        _ => vec![Op::LocalGet(rng.below(2) as u32)],
    }
}

fn random_loop(rng: &mut Rng) -> Vec<It> {
    let (g, s, t) = (Op::LocalGet, Op::LocalSet, Op::LocalTee);
    let bodies: Vec<Vec<Op>> = vec![
        vec![g(0), g(5), n("i32-add"), s(0)],
        vec![g(0), c32(1 + rng.below(7) as i32), n("i32-sub"), s(0)],
        vec![g(2), g(3), n("i64-add"), s(2)],
        vec![g(6), g(3), n("i64-xor"), s(6)],
        vec![g(0), g(1), n("i32-xor"), s(0)],
        vec![g(5), c32(3), n("i32-mul"), g(1), n("i32-add"), t(4), g(0), n("i32-add"), s(0)],
        vec![g(0), c32(3), n("i32-mul"), s(0)],
        vec![g(0), g(4), n("i32-add"), s(0), g(0), s(4)],
        vec![g(1), g(5), c32(1), n("i32-shl"), n("i32-sub"), s(1), g(6), c32(1), Op::Num(0xAD), n("i64-add"), s(6)],
    ];
    let shape = rng.below(4);
    let body = loop {
        // Shapes 1 and 3 keep their bound in local 4: the body must not
        // move it, or the loop may run for billions of iterations.
        let b = &bodies[rng.below(bodies.len())];
        let moves_bound = b.iter().any(|o| matches!(o, Op::LocalSet(4) | Op::LocalTee(4)));
        if !(moves_bound && shape % 2 == 1) {
            break b.clone();
        }
    };
    let extra = (rng.below(2) == 0) as i32;
    let mut v = Vec::new();
    match shape {
        0 => {
            v.extend(p(&[g(1), c32(31), n("i32-and"), c32(1), n("i32-add"), s(5)]));
            v.extend(post_loop(&[&body[..], &[g(5), c32(1), n("i32-sub"), t(5)]].concat()));
        }
        1 => {
            v.extend(p(&[c32(extra), s(5), g(1), c32(31), n("i32-and"), s(4)]));
            let test = [g(5), c32(1), n("i32-add"), t(5), g(4), n(["i32-lt-s", "i32-lt-u"][rng.below(2)])];
            v.extend(post_loop(&[&body[..], &test].concat()));
        }
        2 => {
            v.extend(p(&[g(1), c32(31), n("i32-and"), s(5)]));
            let dec = [g(5), c32(1), n("i32-sub"), s(5)];
            v.extend(pre_loop(&[g(5), n("i32-eqz")], &[&body[..], &dec].concat()));
        }
        _ => {
            v.extend(p(&[c32(extra), s(5), g(1), c32(31), n("i32-and"), s(4)]));
            let inc = [g(5), c32(1), n("i32-add"), s(5)];
            let test = [g(5), g(4), n(["i32-ge-s", "i32-ge-u"][rng.below(2)])];
            v.extend(pre_loop(&test, &[&body[..], &inc].concat()));
        }
    }
    v
}

/// A random valid body over `LT8` that leaves one i32 (a digest of the
/// integer locals), mixing everything the optimizer knows about with
/// barriers it must leave alone.
fn random_body(rng: &mut Rng) -> Vec<It> {
    let mut items: Vec<It> = Vec::new();
    let mut st: Vec<Ty> = Vec::new();
    let ilocal = |rng: &mut Rng| [0u32, 1, 4, 5][rng.below(4)];
    let addr = |rng: &mut Rng| vec![Op::LocalGet([0u32, 1][rng.below(2)]), c32(0xF0), n("i32-and")];
    for _ in 0..3 + rng.below(12) {
        match rng.below(16) {
            0..=3 => {
                let len = 1 + rng.below(10);
                let ops = random_program(rng, &LT7, &st, len, false);
                // Keep most bodies from trapping in their first few ops.
                let ops: Vec<Op> = ops.into_iter().filter(|o| !matches!(o, Op::Num(c) if is_div_rem(*c)) || rng.below(4) == 0).collect();
                // Dropping a division changes the stack, so re-check the types.
                if lift_types_ok(&ops, &st) {
                    types_after(&ops, &mut st);
                    items.extend(p(&ops));
                }
            }
            4 | 5 => {
                let code = [0x28u8, 0x28, 0x29, 0x2D][rng.below(4)];
                let mut ops = addr(rng);
                ops.push(Op::Load(code, 0, rng.below(3) as u32 * 4));
                types_after(&ops, &mut st);
                items.extend(p(&ops));
            }
            6 | 7 => {
                let wide = rng.below(3) == 0;
                items.extend(p(&addr(rng)));
                items.extend(p(&[Op::LocalGet(if wide { 2 + rng.below(2) as u32 } else { ilocal(rng) })]));
                let code = if wide { 0x37 } else { [0x36u8, 0x36, 0x3A][rng.below(3)] };
                items.push(raw(&[code, 0x00, rng.below(3) as u8 * 4]));
            }
            8 if rng.below(2) == 0 => items.push(raw(&[0x10, 0x01])),
            8 => {
                // store; maybe something that could overwrite it; load it back
                let base = Op::LocalGet(rng.below(2) as u32);
                let off = rng.below(3) as u8 * 4;
                items.extend(p(&[base, Op::LocalGet(ilocal(rng))]));
                items.push(raw(&[0x36, 0x02, off]));
                match rng.below(8) {
                    0 => items.push(raw(&[0x10, 0x01])),
                    1 | 2 => {
                        items.extend(p(&[Op::LocalGet(rng.below(2) as u32), Op::LocalGet(ilocal(rng))]));
                        items.push(raw(&[[0x36u8, 0x3A][rng.below(2)], 0x00, rng.below(12) as u8]));
                    }
                    3 => items.extend(p(&[Op::LocalGet(0), c32(1), n("i32-add"), Op::LocalSet(0)])),
                    4 => items.extend(p(&[Op::LocalGet(1), c32(4), n("i32-xor"), Op::LocalSet(4)])),
                    5 => {
                        // a store through a pointer only known at run time
                        items.extend(p(&[c32(rng.below(4) as i32 * 4), Op::Load(0x2D, 0, 0), c32(0x0F), n("i32-and")]));
                        items.extend(p(&[Op::LocalGet(ilocal(rng))]));
                        items.push(raw(&[0x36, 0x00, 0x00]));
                    }
                    _ => {}
                }
                if rng.below(3) == 0 {
                    // a barrier that says nothing about memory
                    items.push(raw(&[0x44, 0, 0, 0, 0, 0, 0, 0xF8, 0x3F]));
                    items.push(raw(&[0x21, 0x07]));
                }
                items.extend(p(&[base, Op::Load(0x28, 2, off as u32)]));
                if rng.below(3) > 0 {
                    items.extend(p(&[Op::LocalSet([4u32, 5][rng.below(2)])]));
                } else {
                    st.push(I32);
                }
            }
            9 => {
                if st.last() != Some(&I32) {
                    items.extend(p(&[Op::LocalGet(ilocal(rng))]));
                    st.push(I32);
                }
                items.push(raw(&[0x10, 0x02]));
            }
            10 => {
                items.extend(p(&random_cond(rng)));
                items.push(raw(&[0x04, 0x7F]));
                items.extend(random_arm(rng));
                items.push(raw(&[0x05]));
                items.extend(random_arm(rng));
                items.push(raw(&[0x0B]));
                st.push(I32);
            }
            11 => {
                items.extend(p(&random_cond(rng)));
                items.push(raw(&[0x04, 0x40]));
                for arm in 0..1 + rng.below(2) {
                    if arm == 1 {
                        items.push(raw(&[0x05]));
                    }
                    if rng.below(4) == 0 {
                        items.push(raw(&[0x10, 0x01]));
                    }
                    items.extend(random_arm(rng));
                    items.extend(p(&[Op::LocalSet(ilocal(rng))]));
                }
                items.push(raw(&[0x0B]));
            }
            12 => {
                items.push(raw(&[0x02, 0x40]));
                if rng.below(2) == 0 {
                    items.push(raw(&[0x10, 0x01]));
                }
                if rng.below(3) > 0 {
                    items.extend(p(&random_cond(rng)));
                    items.push(raw(&[0x0D, 0x00]));
                }
                items.extend(p(&[Op::LocalGet(ilocal(rng)), c32(2), n("i32-mul"), Op::LocalSet(ilocal(rng))]));
                items.push(raw(&[0x0B]));
            }
            13 | 14 => items.extend(random_loop(rng)),
            _ => {
                items.push(raw(&[0x44, 0, 0, 0, 0, 0, 0, 0xF8, 0x3F]));
                items.push(raw(&[0x21, 0x07]));
            }
        }
        while st.len() > 5 {
            st.pop();
            items.extend(p(&[Op::Drop]));
        }
    }
    for _ in st.drain(..) {
        items.extend(p(&[Op::Drop]));
    }
    let (g, x32, x64) = (Op::LocalGet, n("i32-xor"), n("i64-xor"));
    items.extend(p(&[g(0), g(1), x32, g(4), x32, g(5), x32, g(2), g(3), x64, g(6), x64, n("i32-wrap-i64"), x32]));
    items
}

/// Would these ops type-check on a stack of these types?
fn lift_types_ok(ops: &[Op], st: &[Ty]) -> bool {
    let mut st = st.to_vec();
    for op in ops {
        let n = st.len();
        let ok = match *op {
            Op::LocalSet(i) | Op::LocalTee(i) => n >= 1 && st[n - 1] == LT7[i as usize],
            Op::Drop => n >= 1,
            Op::Select => n >= 3 && st[n - 1] == I32 && st[n - 2] == st[n - 3],
            Op::Num(code) => {
                let (ar, at, _) = num_sig(code).unwrap();
                n >= ar && st[n - ar..].iter().all(|t| *t == at)
            }
            _ => true,
        };
        if !ok {
            return false;
        }
        types_after(&[*op], &mut st);
    }
    true
}

#[test]
fn random_bodies_keep_their_meaning() {
    // WASM_FUZZ_CASES=20000 for a longer run.
    let cases: usize = std::env::var("WASM_FUZZ_CASES").ok().and_then(|c| c.parse().ok()).unwrap_or(400);
    let rules = rules();
    let mut rng = Rng(0xB0D1E5);
    let mut total = Stats::default();
    let (mut changed, mut compared) = (0, 0);
    for case in 0..cases {
        let items = random_body(&mut rng);
        let (body, offs) = assemble(&DECLS8, &items);
        let mut stats = Stats::default();
        let mut warnings = Vec::new();
        let out = optimize_body(&body, &offs, &LT8, &rules, case % 5 != 0, &mut stats, &mut |m| warnings.push(m));
        assert!(warnings.is_empty(), "{:?}", warnings);
        total.windows_rewritten += stats.windows_rewritten;
        total.loops_collapsed += stats.loops_collapsed;
        total.branches_folded += stats.branches_folded;
        if let Some(new) = out {
            changed += 1;
            compared += assert_same_behaviour(&body, &new, &LT8, &mut rng, 12);
        }
    }
    assert!(changed * 5 > cases * 4, "{} of {}", changed, cases);
    assert!(compared > cases * 6, "{}", compared);
    assert!(total.loops_collapsed * 8 > cases, "{:?}", total);
    assert!(total.branches_folded * 8 > cases, "{:?}", total);
}

/// Wrap bodies in complete modules for an external engine to validate and
/// run: `WASM_FUZZ_DIR=out cargo test -- --ignored dump_fuzz_modules`, then
/// `node fuzz/check.mjs out`.
#[test]
#[ignore]
fn dump_fuzz_modules() {
    let dir = std::env::var("WASM_FUZZ_DIR").expect("set WASM_FUZZ_DIR");
    let count: usize = std::env::var("WASM_FUZZ_COUNT").ok().and_then(|c| c.parse().ok()).unwrap_or(500);
    let section = |id: u8, payload: Vec<u8>, out: &mut Vec<u8>| {
        out.push(id);
        write_uleb(payload.len() as u64, out);
        out.extend(payload);
    };
    let module = |f: &[u8]| {
        let mut m = b"\0asm\x01\0\0\0".to_vec();
        // (i32 i32 i64 i64) -> i32, () -> (), (i32) -> i32
        section(1, vec![3, 0x60, 4, 0x7F, 0x7F, 0x7E, 0x7E, 1, 0x7F, 0x60, 0, 0, 0x60, 1, 0x7F, 1, 0x7F], &mut m);
        section(3, vec![3, 0, 1, 2], &mut m);
        section(5, vec![1, 0, 1], &mut m);
        section(7, vec![2, 1, b'f', 0, 0, 3, b'm', b'e', b'm', 2, 0], &mut m);
        let scramble = [0u8, 0x41, 0, 0x41, 0, 0x28, 2, 0, 0x41, 31, 0x6C, 0x41, 7, 0x6A, 0x36, 2, 0, 0x0B];
        let g = [0u8, 0x20, 0, 0x41, 3, 0x6C, 0x41, 1, 0x6A, 0x0B];
        let mut code = vec![3];
        for body in [f, &scramble[..], &g[..]] {
            write_uleb(body.len() as u64, &mut code);
            code.extend(body);
        }
        section(10, code, &mut m);
        m
    };
    let mut rng = Rng(0xF00D);
    let mut written = 0;
    while written < count {
        let items = random_body(&mut rng);
        let (body, offs) = assemble(&DECLS8, &items);
        let mut stats = Stats::default();
        let out = optimize_body(&body, &offs, &LT8, &rules(), true, &mut stats, &mut |m| panic!("{}", m));
        let Some(new) = out else { continue };
        std::fs::write(format!("{}/{:05}.orig.wasm", dir, written), module(&body)).unwrap();
        std::fs::write(format!("{}/{:05}.opt.wasm", dir, written), module(&new)).unwrap();
        written += 1;
    }
}

#[test]
fn window_rendering_is_readable() {
    // <something on the stack>; l0; i32.load offset=8; add;  l1 = ~l0
    let ops = [
        Op::LocalGet(0), Op::Load(0x28, 2, 8), n("i32-add"),
        Op::LocalGet(0), c32(-1), n("i32-xor"), Op::LocalSet(1),
    ];
    let w = lift(&ops, &[Some(I32), Some(I32)]).unwrap();
    assert!(is_interesting(&w));
    assert_eq!(
        show_window(3, 10, 20, &w),
        "(window (func 3) (bytes 10 20)\n  (inputs (l0 i32) (s0 i32))\n  \
         (stack (i32 (i32-add s0 (i32-load 8 l0))))\n  \
         (locals (1 i32 (i32-xor l0 (i32-const -1))))\n  (effects ))"
    );
}
