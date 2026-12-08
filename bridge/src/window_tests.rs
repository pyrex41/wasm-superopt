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

/// Lift, optimize and lower `ops`; scratch locals start at `base`.
fn roundtrip(ops: &[Op], lt: &[Option<Ty>], rules: &[Rule]) -> (Vec<Op>, Vec<Ty>) {
    let mut w = lift(ops, lt).expect("liftable");
    optimize_window(&mut w, rules, 7).expect("differential test");
    let mut temps = Vec::new();
    let base = lt.len() as u32;
    let out = lower(&w, &mut |t| {
        temps.push(t);
        base + temps.len() as u32 - 1
    });
    (out, temps)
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
        assert_eq!(decode_op(&b), Some(op));
    }
    assert_eq!(decode_op(&[0x41, 0x7F]), Some(c32(-1)));
    assert_eq!(decode_op(&[0x28, 0x02, 0x00]), None); // i32.load is a barrier
    assert_eq!(decode_op(&[0x92]), None); // f32.add is a barrier
    assert_eq!(decode_op(&[0x1C, 0x01, 0x7F]), None); // typed select is a barrier
}

#[test]
fn readme_peephole_shrinks() {
    // ((x*8)+0) ^ ((x-x)+(x*4))  ==>  (x<<3) ^ (x<<2)
    let g = Op::LocalGet(0);
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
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
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
    let (out, _) = roundtrip(&[c32(6), c32(7), n("i32-mul")], &[], &[]);
    assert_eq!(out, vec![c32(42)]);
    let ops = vec![c32(1), c32(0), n("i32-div-u")];
    let (out, _) = roundtrip(&ops, &[], &[]);
    assert_eq!(out, ops);
}

#[test]
fn unused_trapping_value_is_kept() {
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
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
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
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
        assert_eq!(interp(&ops, &mut a), interp(&out, &mut b));
    }
}

#[test]
fn parallel_assignment_is_preserved() {
    // swap(l0, l1) through the stack: both reads must precede both writes.
    let lt = [Some(I32), Some(I32)];
    let ops = vec![Op::LocalGet(0), Op::LocalGet(1), Op::LocalSet(0), Op::LocalSet(1)];
    let (out, _) = roundtrip(&ops, &lt, &[]);
    let (mut a, mut b) = (vec![1, 2], vec![1, 2]);
    interp(&ops, &mut a).unwrap();
    interp(&out, &mut b).unwrap();
    assert_eq!(a, vec![2, 1]);
    assert_eq!(b, vec![2, 1]);
}

#[test]
fn tee_pattern_survives() {
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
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
            let all = dag.eval_all(&|i, _| vals[i as usize]);
            assert_eq!(all[l], all[r], "rule {} is wrong for {:x?}", rule.name, vals);
        }
    }
}

#[test]
fn unsound_rule_is_caught_by_differential_test() {
    let bad = parse_rules("(rule bad ((x i32)) (i32-shr-s x (i32-const 1)) (i32-shr-u x (i32-const 1)))")
        .unwrap();
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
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

/// A random well-typed pure program over the given locals.
fn random_program(rng: &mut Rng, lt: &[Ty], len: usize) -> Vec<Op> {
    let nums: Vec<u8> = (0u8..=255).filter(|c| num_sig(*c).is_some()).collect();
    let mut st: Vec<Ty> = Vec::new();
    let mut ops = Vec::new();
    while ops.len() < len {
        let n = st.len();
        match rng.below(12) {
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
            5 if n > 0 && rng.below(4) == 0 => {
                st.pop();
                ops.push(Op::Drop);
            }
            6 if n >= 3 && st[n - 1] == I32 && st[n - 2] == st[n - 3] => {
                st.truncate(n - 2);
                ops.push(Op::Select);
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
    let (mut shrunk, mut trapped) = (0, 0);
    for case in 0..4000 {
        let len = 1 + rng.below(40);
        let ops = random_program(&mut rng, &lt, len);
        let (out, temps) = roundtrip(&ops, &opt_lt, if case % 4 == 0 { &[] } else { &rules });
        if encode_ops(&out).len() < encode_ops(&ops).len() {
            shrunk += 1;
        }
        // The output must itself be a valid pure window of the same shape.
        let mut out_lt = opt_lt.clone();
        out_lt.extend(temps.iter().map(|t| Some(*t)));
        let w_in = lift(&ops, &opt_lt).unwrap();
        let w_out = lift(&out, &out_lt).unwrap_or_else(|| panic!("invalid output for {:?}", ops));
        assert_eq!(w_in.stack.len(), w_out.stack.len());
        for (a, b) in w_in.stack.iter().zip(&w_out.stack) {
            assert_eq!(w_in.dag.ty(*a), w_out.dag.ty(*b));
        }
        for _ in 0..40 {
            let init: Vec<u64> = lt.iter().map(|t| rng.value() & t.mask()).collect();
            let mut a = init.clone();
            let mut b = init.clone();
            b.resize(lt.len() + temps.len(), 0xDEAD);
            let ra = interp(&ops, &mut a);
            let rb = interp(&out, &mut b);
            assert_eq!(ra, rb, "stack differs\n in: {:?}\nout: {:?}\ninit: {:x?}", ops, out, init);
            if ra.is_some() {
                assert_eq!(a[..], b[..lt.len()], "locals differ\n in: {:?}\nout: {:?}", ops, out);
            } else {
                trapped += 1;
            }
        }
    }
    assert!(shrunk > 500, "optimizer should usually win on random code ({})", shrunk);
    assert!(trapped > 100, "test should exercise traps ({})", trapped);
}

/// Hand-assembled body: one i32 local, then windows split by `call 0`.
#[test]
fn optimize_body_splices_windows_around_barriers() {
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
    let w1 = encode_ops(&[Op::LocalGet(0), c32(8), n("i32-mul"), c32(0), n("i32-add")]);
    let call = [0x10u8, 0x00];
    let w2 = encode_ops(&[Op::LocalGet(1), Op::LocalGet(1), n("i32-xor"), n("i32-add")]);
    let w3 = encode_ops(&[Op::LocalTee(1), Op::LocalGet(1), n("i32-mul")]);
    let mut body = vec![0x01, 0x01, 0x7F]; // 1 group: 1 x i32
    let mut offs = Vec::new();
    for chunk in [&w1[..], &call[..], &w2[..], &call[..], &w3[..], &[0x0B][..]] {
        let mut at = 0;
        while at < chunk.len() {
            offs.push(body.len() + at);
            at += match chunk[at] {
                0x20..=0x22 | 0x41 | 0x10 => 2,
                _ => 1,
            };
        }
        body.extend_from_slice(chunk);
    }
    let lt = [Some(I32), Some(I32)];
    let mut stats = Stats::default();
    let mut warnings = Vec::new();
    let out = optimize_body(&body, &offs, &lt, &rules(), &mut stats, &mut |m| warnings.push(m))
        .expect("smaller body");
    assert!(warnings.is_empty(), "{:?}", warnings);

    let w1_new = encode_ops(&[Op::LocalGet(0), c32(3), n("i32-shl")]);
    // `l1 l1 xor` folds to 0; the trailing add needs the call's result, so it
    // is outside the window and stays.
    let w2_new = encode_ops(&[c32(0), n("i32-add")]);
    let mut want = vec![0x01, 0x01, 0x7F];
    for chunk in [&w1_new[..], &call[..], &w2_new[..], &call[..], &w3[..], &[0x0B][..]] {
        want.extend_from_slice(chunk);
    }
    assert_eq!(out, want);
    assert_eq!(stats.windows_rewritten, 2);
    assert_eq!(stats.functions_changed, 1);
    assert_eq!(stats.bytes_before - stats.bytes_after, body.len() - out.len());
}

#[test]
fn non_integer_locals_are_barriers() {
    // local 0 is f64: `local.get 0` cannot be lifted, the i32 code after can.
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
    let tail = encode_ops(&[Op::LocalGet(1), c32(0), n("i32-add"), Op::Drop]);
    let mut body = vec![0x00, 0x20, 0x00, 0x1A];
    let mut offs = vec![1, 3];
    let start = body.len();
    body.extend_from_slice(&tail);
    offs.extend([start, start + 2, start + 4, start + 5, start + 6]);
    body.push(0x0B);
    let mut seen = Vec::new();
    scan_windows(&body, &offs, &[None, Some(I32)], |s, e, w| seen.push((s, e, w.stack.len())));
    assert_eq!(seen, vec![(start, start + 6, 0)]);
}

#[test]
fn shared_values_use_scratch_locals_and_decls_grow() {
    // (a*b + 1) used twice: one scratch local, one tee, one get.
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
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

#[test]
fn window_rendering_is_readable() {
    let n = |name: &str| Op::Num(num_by_name(name).unwrap());
    let ops = [Op::LocalGet(0), c32(-1), n("i32-xor"), Op::LocalSet(1), Op::LocalGet(0)];
    let w = lift(&ops, &[Some(I32), Some(I32)]).unwrap();
    assert!(is_interesting(&w));
    assert_eq!(
        show_window(3, 10, 20, &w),
        "(window (func 3) (bytes 10 20)\n  (inputs (l0 i32))\n  (stack (i32 l0))\n  \
         (locals (1 i32 (i32-xor l0 (i32-const -1))))\n  (effects ))"
    );
}
