use super::*;
use crate::window::{lift, optimize_window, parse_rules, Op};

const RULES: &str = include_str!("../../rules/generic.sexpr");

fn n(name: &str) -> Op {
    Op::Num(num_by_name(name).unwrap())
}

fn c32(v: i32) -> Op {
    Op::Const(Ty::I32, v as u32 as u64)
}

/// Parse `(x0 i32 ...) expr` into a target via the rule parser.
fn target(params: &str, expr: &str) -> Target {
    let text = format!("(rule t ({}) {} {})", params, expr, expr);
    let r = parse_rules(&text).unwrap_or_else(|e| panic!("{}: {}", text, e)).remove(0);
    fn ops(p: &Pat) -> usize {
        match p {
            Pat::Num(_, a) | Pat::Select(a) => 1 + a.iter().map(ops).sum::<usize>(),
            _ => 0,
        }
    }
    let ty = match &r.lhs {
        Pat::Num(code, _) => num_sig(*code).unwrap().2,
        _ => Ty::I32,
    };
    Target { vars: r.vars.iter().map(|v| v.1).collect(), ops: ops(&r.lhs), expr: r.lhs, ty, count: 1 }
}

#[test]
fn search_finds_cheaper_equivalents() {
    let cases = [
        // (params, target, expected replacement)
        ("(x0 i32)", "(i32-add (i32-shl x0 (i32-const 1)) x0)", "(i32-mul x0 (i32-const 3))"),
        ("(x0 i32) (x1 i32)", "(i32-sub (i32-const 0) (i32-sub x0 x1))", "(i32-sub x1 x0)"),
        ("(x0 i32) (x1 i32)", "(i32-xor (i32-xor x0 x1) x1)", "x0"),
        ("(x0 i32)", "(i32-and (i32-shr-u x0 (i32-const 31)) (i32-const 1))", "(i32-shr-u x0 (i32-const 31))"),
        ("(x0 i64)", "(i64-shr-u (i64-shl x0 (i64-const 32)) (i64-const 32))", "(i64-and x0 (i64-const 4294967295))"),
        ("(x0 i32)", "(i32-wrap-i64 (i64-shr-u (i64-shl (i64-extend-i32-u x0) (i64-const 3)) (i64-const 3)))", "x0"),
        ("(x0 i32) (x1 i32)", "(i32-eqz (i32-eqz (i32-lt-s x0 x1)))", "(i32-lt-s x0 x1)"),
        ("(x0 i32)", "(i32-mul (i32-mul x0 (i32-const 4)) (i32-const 2))", "(i32-shl x0 (i32-const 3))"),
    ];
    for (params, lhs, want) in cases {
        let t = target(params, lhs);
        let got = propose(&t, 2).unwrap_or_else(|| panic!("nothing found for {}", lhs));
        // Any replacement of the same size that survives 4096 inputs is
        // acceptable; the expected one documents what the search aims at.
        let want_ops = want.matches('(').filter(|_| true).count() - want.matches("-const").count();
        let got_text = show_pat(&got);
        let got_ops = got_text.matches('(').count() - got_text.matches("-const").count();
        assert!(got_ops <= want_ops, "{}: got {} (wanted something like {})", lhs, got_text, want);
        assert!(got_ops < t.ops, "{} is not cheaper than {}", got_text, lhs);
    }
}

#[test]
fn search_respects_traps_and_gives_up_honestly() {
    // x / x is 1 only when x != 0: the trap must survive, so no constant.
    let t = target("(x0 i32)", "(i32-div-u x0 x0)");
    assert!(propose(&t, 2).is_none());
    // (x / y) * 0 still traps on y == 0, so it is not 0. Whatever replaces
    // it must keep that trap (the search finds `y % y`).
    let t = target("(x0 i32) (x1 i32)", "(i32-mul (i32-div-u x0 x1) (i32-const 0))");
    let got = propose(&t, 2).expect("a one-operator equivalent exists");
    assert!(!matches!(got, Pat::Const(..) | Pat::Var(_)));
    assert_eq!(eval_pat(&got, &[7, 0]), None);
    assert_eq!(eval_pat(&got, &[7, 5]), Some(0));
    // Nothing cheaper than a single add exists.
    let t = target("(x0 i32) (x1 i32)", "(i32-add x0 x1)");
    assert!(propose(&t, 2).is_none());
}

#[test]
fn proposals_are_valid_rules_that_fire() {
    let t = target("(x0 i32)", "(i32-add (i32-shl x0 (i32-const 1)) x0)");
    let lines = propose_rules(&[t], 2);
    assert_eq!(lines.len(), 1);
    assert!(lines[0].starts_with("(rule learned-"), "{}", lines[0]);
    let rules = parse_rules(&lines[0]).expect("candidate must parse as a rule");

    // (l0 << 1) + l0 is rewritten by the learned rule and nothing else.
    let lt = [Some(Ty::I32)];
    let ops = [Op::LocalGet(0), c32(1), n("i32-shl"), Op::LocalGet(0), n("i32-add")];
    let mut w = lift(&ops, &lt).unwrap();
    optimize_window(&mut w, &rules, 1).expect("the learned rule is sound");
    assert_eq!(w.dag.show(w.stack[0]), "(i32-mul l0 (i32-const 3))");
}

#[test]
fn mining_finds_what_the_rules_leave_behind() {
    let rules = parse_rules(RULES).unwrap();
    let lt = [Some(Ty::I32), Some(Ty::I32)];
    let mut miner = Miner::default();
    // Three windows; `(a << 1) + a` appears in all of them, and `x * 8`
    // disappears because the shipped rules already handle it.
    let programs: [&[Op]; 3] = [
        &[Op::LocalGet(0), c32(1), n("i32-shl"), Op::LocalGet(0), n("i32-add")],
        &[Op::LocalGet(1), c32(1), n("i32-shl"), Op::LocalGet(1), n("i32-add"), c32(8), n("i32-mul")],
        &[Op::LocalGet(0), Op::Load(0x28, 2, 0), Op::LocalTee(1), c32(1), n("i32-shl"), Op::LocalGet(1), n("i32-add")],
    ];
    for ops in programs {
        let mut w = lift(ops, &lt).unwrap();
        optimize_window(&mut w, &rules, 1).unwrap();
        miner.add_window(&w);
    }
    let targets = miner.targets(10);
    let top = &targets[0];
    assert_eq!(top.show().split_once(' ').unwrap().0, "(target");
    assert_eq!(show_pat(&top.expr), "(i32-add (i32-shl x0 (i32-const 1)) x0)");
    assert_eq!((top.count, top.ops, top.vars.clone()), (3, 2, vec![Ty::I32]));
    let all: Vec<String> = targets.iter().map(|t| show_pat(&t.expr)).collect();
    assert!(!all.iter().any(|t| t.contains("i32-mul")), "{:?}", all);
    assert!(all.contains(&"(i32-shl x0 (i32-const 1))".to_string()));
    // Mined, proposed, parsed back, applied: the loop closes. Each round
    // mines what the previous round's rules leave behind.
    let mut known = rules.clone();
    let mut shown = Vec::new();
    for _round in 0..2 {
        let mut miner = Miner::default();
        for ops in programs {
            let mut w = lift(ops, &lt).unwrap();
            optimize_window(&mut w, &known, 1).unwrap();
            miner.add_window(&w);
        }
        let learned = parse_rules(&propose_rules(&miner.targets(10), 2).join("\n")).unwrap();
        assert!(!learned.is_empty());
        known.extend(learned);
        let mut w = lift(programs[1], &lt).unwrap();
        optimize_window(&mut w, &known, 1).unwrap();
        shown.push(w.dag.show(w.stack[0]));
    }
    // ((a << 1) + a) * 8:  round 1 learns a*3, round 2 learns (a*3) << 3.
    assert_eq!(shown, ["(i32-shl (i32-mul l1 (i32-const 3)) (i32-const 3))", "(i32-mul l1 (i32-const 24))"]);
}

#[test]
fn shen_export_matches_the_hand_written_syntax() {
    let rules = parse_rules(
        "(rule learned-1 ((x0 i32) (x1 i64)) (i32-add (i32-wrap-i64 x1) (i32-add x0 (i32-const -1))) (i32-sub x0 x0))",
    )
    .unwrap();
    let text = rules_to_shen(&rules, "rules/learned.sexpr");
    assert!(text.contains("(define wasm.learned-rules\n  -> [[rule learned-1 [[x0 i32] [x1 i64]]\n        [i32-add [i32-wrap-i64 [var x1]] [i32-add [var x0] [i32-const -1]]]\n        [i32-sub [var x0] [var x0]]]])\n"), "{}", text);
    assert!(rules_to_shen(&[], "x").ends_with("  -> [])\n"));
}
