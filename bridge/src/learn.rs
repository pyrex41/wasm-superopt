//! Rule learning: the bridge's half of the Rosette + Shen loop.
//!
//! 1. **Mine.** Run the optimizer with the current rules over a corpus and
//!    collect the expressions that are still there, abstracted to patterns
//!    over typed variables and ranked by how much code they account for.
//!    These are the *targets*.
//! 2. **Propose.** For each target, search bottom-up for a cheaper
//!    expression that agrees with it on a few dozen inputs (pruning terms
//!    that behave identically), then re-test survivors on thousands more.
//!    The result is a *candidate* rule: very likely right, not yet proven.
//!
//! Nothing here is trusted. `rosette/synth-rules.rkt` attacks the same
//! targets with solver-backed sketches (it can invent constants this search
//! never tries), `rosette/certify-rules.rkt` proves or rejects every
//! candidate in Z3, and only proven rules reach `rules/learned.sexpr` and
//! the Shen rule base.

use crate::window::{eval_num, num_by_name, num_name, num_sig, Node, Pat, Rng, Rule, Ty, Window};
use std::collections::{HashMap, HashSet};

/// Largest pattern (in operators) worth mining.
const MAX_TARGET_OPS: usize = 6;
const MAX_TARGET_VARS: usize = 4;
/// Inputs used to tell terms apart during the search...
const SEARCH_VECTORS: usize = 48;
/// ...and to re-test a hit before it is proposed.
const CONFIRM_VECTORS: usize = 4096;
/// Terms kept per search level, so one target cannot run away.
const MAX_LEVEL_TERMS: usize = 6000;

#[derive(Clone, Debug)]
pub struct Target {
    pub vars: Vec<Ty>,
    pub expr: Pat,
    pub ty: Ty,
    pub ops: usize,
    /// How many times the pattern was seen in the corpus.
    pub count: usize,
}

fn var_name(i: usize) -> String {
    format!("x{}", i)
}

pub fn show_pat(p: &Pat) -> String {
    match p {
        Pat::Var(i) => var_name(*i),
        Pat::Const(Ty::I32, v) => format!("(i32-const {})", *v as u32 as i32),
        Pat::Const(Ty::I64, v) => format!("(i64-const {})", *v as i64),
        Pat::Num(code, args) => {
            let parts: Vec<String> = args.iter().map(show_pat).collect();
            format!("({} {})", num_name(*code).unwrap(), parts.join(" "))
        }
        Pat::Select(args) => {
            let parts: Vec<String> = args.iter().map(show_pat).collect();
            format!("(select {})", parts.join(" "))
        }
    }
}

fn show_params(vars: &[Ty]) -> String {
    let parts: Vec<String> =
        vars.iter().enumerate().map(|(i, t)| format!("({} {})", var_name(i), t.name())).collect();
    format!("({})", parts.join(" "))
}

/// Stable short name for a rule, derived from its left-hand side.
fn rule_name(lhs: &str) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in lhs.bytes() {
        h = (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("learned-{:08x}", (h ^ (h >> 32)) as u32)
}

impl Target {
    pub fn show(&self) -> String {
        let lhs = show_pat(&self.expr);
        format!("(target {} {} {} {})", rule_name(&lhs), self.count, show_params(&self.vars), lhs)
    }
}

/// `None` = trap.
fn eval_pat(p: &Pat, vals: &[u64]) -> Option<u64> {
    match p {
        Pat::Var(i) => Some(vals[*i]),
        Pat::Const(_, v) => Some(*v),
        Pat::Num(code, args) => {
            let mut a = [0u64; 2];
            for (k, arg) in args.iter().enumerate() {
                a[k] = eval_pat(arg, vals)?;
            }
            eval_num(*code, &a[..args.len()])
        }
        Pat::Select(args) => {
            let (x, y, c) = (eval_pat(&args[0], vals)?, eval_pat(&args[1], vals)?, eval_pat(&args[2], vals)?);
            Some(if c as u32 != 0 { x } else { y })
        }
    }
}

fn mask(t: Ty) -> u64 {
    match t {
        Ty::I32 => 0xFFFF_FFFF,
        Ty::I64 => u64::MAX,
    }
}

// ---------------------------------------------------------------------------
// Mining
// ---------------------------------------------------------------------------

#[derive(Default)]
pub struct Miner {
    seen: HashMap<String, Target>,
}

impl Miner {
    /// Abstract the value `id` to a pattern: operators down to `depth`,
    /// everything below (and every non-arithmetic value) as a variable.
    fn pattern(w: &Window, id: usize, depth: usize, vars: &mut Vec<(usize, Ty)>, ops: &mut usize) -> Option<Pat> {
        let d = &w.dag;
        match &d.nodes[id] {
            Node::Const(t, v) => return Some(Pat::Const(*t, *v)),
            Node::Num(code, args) if depth > 0 => {
                *ops += 1;
                let sub: Option<Vec<Pat>> =
                    args.iter().map(|a| Self::pattern(w, *a, depth - 1, vars, ops)).collect();
                return Some(Pat::Num(*code, sub?));
            }
            Node::Select(a, b, c) if depth > 0 => {
                *ops += 1;
                let sub: Option<Vec<Pat>> =
                    [*a, *b, *c].iter().map(|x| Self::pattern(w, *x, depth - 1, vars, ops)).collect();
                return Some(Pat::Select(sub?));
            }
            _ => {}
        }
        let ty = d.ty(id)?;
        let index = vars.iter().position(|v| v.0 == id).unwrap_or_else(|| {
            vars.push((id, ty));
            vars.len() - 1
        });
        Some(Pat::Var(index))
    }

    /// Record every pattern of every value this (already optimized) window
    /// still computes.
    pub fn add_window(&mut self, w: &Window) {
        let d = &w.dag;
        let mut live = HashSet::new();
        let mut work: Vec<usize> =
            w.stack.iter().chain(w.writes.iter().map(|x| &x.1)).chain(&w.effects).copied().collect();
        while let Some(id) = work.pop() {
            if !live.insert(id) {
                continue;
            }
            match &d.nodes[id] {
                Node::Num(_, a) => work.extend(a),
                Node::Select(a, b, c) => work.extend([*a, *b, *c]),
                Node::Load(_, _, _, a) => work.push(*a),
                _ => {}
            }
        }
        let mut ids: Vec<usize> = live.into_iter().collect();
        ids.sort();
        for id in ids {
            if !matches!(d.nodes[id], Node::Num(..) | Node::Select(..)) {
                continue;
            }
            let mut last = String::new();
            for depth in 1..=3 {
                let (mut vars, mut ops) = (Vec::new(), 0);
                let Some(expr) = Self::pattern(w, id, depth, &mut vars, &mut ops) else { break };
                if ops > MAX_TARGET_OPS || vars.is_empty() || vars.len() > MAX_TARGET_VARS {
                    break;
                }
                let key = format!("{} {}", show_params(&vars.iter().map(|v| v.1).collect::<Vec<_>>()), show_pat(&expr));
                if key == last {
                    break; // deeper cut changed nothing
                }
                last = key.clone();
                let Some(ty) = d.ty(id) else { break };
                let vars = vars.iter().map(|v| v.1).collect();
                self.seen.entry(key).or_insert(Target { vars, expr, ty, ops, count: 0 }).count += 1;
            }
        }
    }

    /// Targets, most valuable first: frequent and large.
    pub fn targets(&self, top: usize) -> Vec<Target> {
        let mut all: Vec<(&String, &Target)> = self.seen.iter().collect();
        all.sort_by(|a, b| (b.1.count * b.1.ops).cmp(&(a.1.count * a.1.ops)).then(a.0.cmp(b.0)));
        all.into_iter().take(top).map(|x| x.1.clone()).collect()
    }
}

// ---------------------------------------------------------------------------
// Proposing
// ---------------------------------------------------------------------------

struct Term {
    pat: Pat,
    ty: Ty,
    fp: Vec<Option<u64>>,
}

/// Constants worth trying: the target's own, and what they usually turn
/// into (`x * 8` wants a 3, `x % 8` wants a 7, ...).
fn constant_pool(target: &Target) -> Vec<(Ty, u64)> {
    fn collect(p: &Pat, out: &mut Vec<(Ty, u64)>) {
        match p {
            Pat::Const(t, v) => out.push((*t, *v)),
            Pat::Num(_, a) | Pat::Select(a) => a.iter().for_each(|x| collect(x, out)),
            Pat::Var(_) => {}
        }
    }
    let mut own = Vec::new();
    collect(&target.expr, &mut own);
    let mut types: Vec<Ty> = target.vars.clone();
    types.push(target.ty);
    let mut pool = Vec::new();
    for t in [Ty::I32, Ty::I64] {
        if !types.contains(&t) {
            continue;
        }
        let m = mask(t);
        let bits: u64 = if t == Ty::I32 { 32 } else { 64 };
        pool.extend([0, 1, m, bits - 1].map(|v| (t, v)));
        for (_, c) in &own {
            let c = c & m;
            pool.extend([c, c.wrapping_sub(1) & m, c.wrapping_add(1) & m, c.wrapping_neg() & m, !c & m].map(|v| (t, v)));
            if c.is_power_of_two() {
                pool.push((t, c.trailing_zeros() as u64));
            }
            if c < bits {
                let p = 1u64 << c;
                pool.extend([p, p.wrapping_sub(1), p.wrapping_add(1), bits - c].map(|v| (t, v & m)));
            }
            // Two constants in a row usually combine into one.
            for (_, d) in &own {
                let d = d & m;
                let sh = (d % bits) as u32;
                pool.extend(
                    [c.wrapping_add(d), c.wrapping_mul(d), c.wrapping_sub(d), c << sh, c >> sh, c & d, c | d, c ^ d]
                        .map(|v| (t, v & m)),
                );
            }
        }
    }
    let mut seen = HashSet::new();
    pool.retain(|c| seen.insert(*c));
    pool
}

fn test_inputs(vars: &[Ty], n: usize, rng: &mut Rng) -> Vec<Vec<u64>> {
    (0..n).map(|_| vars.iter().map(|t| rng.value() & mask(*t)).collect()).collect()
}

/// Search for an expression with fewer operators than `target` that behaves
/// identically (values and traps) on every test input. At most `max_ops`
/// operators are tried.
pub fn propose(target: &Target, max_ops: usize) -> Option<Pat> {
    let mut rng = Rng(0x5EA2C4 ^ target.ops as u64 ^ (target.vars.len() as u64) << 8);
    let inputs = test_inputs(&target.vars, SEARCH_VECTORS, &mut rng);
    let confirm = test_inputs(&target.vars, CONFIRM_VECTORS, &mut rng);
    let want: Vec<Option<u64>> = inputs.iter().map(|v| eval_pat(&target.expr, v)).collect();
    let confirmed = |p: &Pat| confirm.iter().all(|v| eval_pat(p, v) == eval_pat(&target.expr, v));
    let codes: Vec<u8> = (0u8..=255).filter(|c| num_sig(*c).is_some()).collect();

    let mut seen: HashSet<(Ty, Vec<Option<u64>>)> = HashSet::new();
    let mut levels: Vec<Vec<Term>> = vec![Vec::new()];
    let mut leaves: Vec<(Pat, Ty)> = target.vars.iter().enumerate().map(|(i, t)| (Pat::Var(i), *t)).collect();
    leaves.extend(constant_pool(target).into_iter().map(|(t, v)| (Pat::Const(t, v), t)));
    for (pat, ty) in leaves {
        let fp: Vec<Option<u64>> = inputs.iter().map(|v| eval_pat(&pat, v)).collect();
        if ty == target.ty && fp == want && confirmed(&pat) {
            return Some(pat);
        }
        if seen.insert((ty, fp.clone())) {
            levels[0].push(Term { pat, ty, fp });
        }
    }

    for ops in 1..=max_ops.min(target.ops.saturating_sub(1)) {
        let mut level: Vec<Term> = Vec::new();
        // Split the remaining `ops - 1` operators between the operands.
        let mut shapes: Vec<(usize, Option<usize>)> = vec![(ops - 1, None)];
        shapes.extend((0..ops).map(|a| (a, Some(ops - 1 - a))));
        for (la, lb) in shapes {
            for a in &levels[la] {
                let seconds: &[Term] = match lb {
                    Some(lb) => &levels[lb],
                    None => &[],
                };
                for &code in &codes {
                    let (arity, arg_ty, ret_ty) = num_sig(code).unwrap();
                    if a.ty != arg_ty || (arity == 2) != lb.is_some() {
                        continue;
                    }
                    let mut try_term = |pat: Pat, fp: Vec<Option<u64>>| -> Option<Pat> {
                        if ret_ty == target.ty && fp == want && confirmed(&pat) {
                            return Some(pat);
                        }
                        // A term that always traps is never a useful operand.
                        if fp.iter().any(|v| v.is_some()) && level.len() < MAX_LEVEL_TERMS && seen.insert((ret_ty, fp.clone())) {
                            level.push(Term { pat, ty: ret_ty, fp });
                        }
                        None
                    };
                    if arity == 1 {
                        let fp = a.fp.iter().map(|x| x.and_then(|x| eval_num(code, &[x]))).collect();
                        if let Some(hit) = try_term(Pat::Num(code, vec![a.pat.clone()]), fp) {
                            return Some(hit);
                        }
                        continue;
                    }
                    for b in seconds.iter().filter(|b| b.ty == arg_ty) {
                        let fp = a
                            .fp
                            .iter()
                            .zip(&b.fp)
                            .map(|(x, y)| match (x, y) {
                                (Some(x), Some(y)) => eval_num(code, &[*x, *y]),
                                _ => None,
                            })
                            .collect();
                        if let Some(hit) = try_term(Pat::Num(code, vec![a.pat.clone(), b.pat.clone()]), fp) {
                            return Some(hit);
                        }
                    }
                }
            }
        }
        levels.push(level);
    }
    None
}

/// One `(rule ...)` line per target that has a cheaper equivalent.
/// These are candidates: they must go through `certify-rules.rkt`.
pub fn propose_rules(targets: &[Target], max_ops: usize) -> Vec<String> {
    let mut out = Vec::new();
    for t in targets {
        if let Some(rhs) = propose(t, max_ops) {
            let lhs = show_pat(&t.expr);
            out.push(format!("(rule {} {} {} {})", rule_name(&lhs), show_params(&t.vars), lhs, show_pat(&rhs)));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Shen
// ---------------------------------------------------------------------------

fn shen_pat(p: &Pat, vars: &[(String, Ty)]) -> String {
    match p {
        Pat::Var(i) => format!("[var {}]", vars[*i].0),
        Pat::Const(Ty::I32, v) => format!("[i32-const {}]", *v as u32 as i32),
        Pat::Const(Ty::I64, v) => format!("[i64-const {}]", *v as i64),
        Pat::Num(code, args) => {
            let parts: Vec<String> = args.iter().map(|a| shen_pat(a, vars)).collect();
            format!("[{} {}]", num_name(*code).unwrap(), parts.join(" "))
        }
        Pat::Select(args) => {
            let parts: Vec<String> = args.iter().map(|a| shen_pat(a, vars)).collect();
            format!("[select {}]", parts.join(" "))
        }
    }
}

/// Render certified rules as the Shen definition `wasm.learned-rules`, in
/// the same list syntax as the hand-written `wasm.rules`.
pub fn rules_to_shen(rules: &[Rule], source: &str) -> String {
    let mut out = format!(
        "\\\\ Generated by `wasm-sexpr-bridge to-shen` from {}. Do not edit by hand:\n\\\\ these rules were synthesized and then certified by Z3 (scripts/learn.sh).\n\n(define wasm.learned-rules\n  -> [",
        source
    );
    for (i, r) in rules.iter().enumerate() {
        let params: Vec<String> = r.vars.iter().map(|(v, t)| format!("[{} {}]", v, t.name())).collect();
        if i > 0 {
            out.push_str("\n\n      ");
        }
        out.push_str(&format!(
            "[rule {} [{}]\n        {}\n        {}]",
            r.name,
            params.join(" "),
            shen_pat(&r.lhs, &r.vars),
            shen_pat(&r.rhs, &r.vars)
        ));
    }
    out.push_str("])\n");
    out
}

#[allow(dead_code)]
fn _names_are_linked() {
    // Keeps `num_by_name` in the import list honest for the test module.
    let _ = num_by_name("i32-add");
}

#[cfg(test)]
#[path = "learn_tests.rs"]
mod tests;
