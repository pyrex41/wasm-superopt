//! Window-based superoptimization core for arbitrary Wasm functions.
//!
//! This module has no dependencies. It works on the raw bytes of a function
//! body plus the byte offset of each operator (which the caller gets from
//! `wasmparser`), so it never needs to understand the full opcode space:
//!
//! 1. **Scan**: every operator that is not a pure integer / local / constant
//!    op is a *barrier* (memory, calls, globals, floats, SIMD, control flow,
//!    GC, ...). The maximal runs between barriers are *windows*.
//! 2. **Lift**: a window is abstractly interpreted from the stack machine
//!    into a hash-consed dataflow DAG. Its meaning is: the values it leaves
//!    on the operand stack, the locals it writes, and whether it traps.
//! 3. **Optimize**: constant folding plus the Z3-certified rewrite rules
//!    (`rules.sexpr`, as exported from `shen/rules.shen`), applied bottom-up
//!    with trap preservation, then checked by differential testing.
//! 4. **Lower**: the DAG is stackified back to Wasm, sharing subexpressions
//!    through locals, and spliced in only if it is strictly smaller.

// `interp` and `lift` are the reference semantics used by the tests.
#![allow(dead_code)]

use std::collections::{HashMap, HashSet};

// ---------------------------------------------------------------------------
// Types and the pure integer operator table
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Ty {
    I32,
    I64,
}

impl Ty {
    pub fn name(self) -> &'static str {
        match self {
            Ty::I32 => "i32",
            Ty::I64 => "i64",
        }
    }
    fn byte(self) -> u8 {
        match self {
            Ty::I32 => 0x7F,
            Ty::I64 => 0x7E,
        }
    }
    fn mask(self) -> u64 {
        match self {
            Ty::I32 => 0xFFFF_FFFF,
            Ty::I64 => u64::MAX,
        }
    }
}

const CMP: [&str; 10] = [
    "eq", "ne", "lt-s", "lt-u", "gt-s", "gt-u", "le-s", "le-u", "ge-s", "ge-u",
];
const ARITH: [&str; 18] = [
    "clz", "ctz", "popcnt", "add", "sub", "mul", "div-s", "div-u", "rem-s", "rem-u", "and", "or",
    "xor", "shl", "shr-s", "shr-u", "rotl", "rotr",
];

/// `(arity, operand type, result type)` of a pure integer operator, keyed by
/// its one-byte opcode. Everything else (floats included) is `None`.
pub fn num_sig(code: u8) -> Option<(usize, Ty, Ty)> {
    use Ty::*;
    Some(match code {
        0x45 => (1, I32, I32),
        0x46..=0x4F => (2, I32, I32),
        0x50 => (1, I64, I32),
        0x51..=0x5A => (2, I64, I32),
        0x67..=0x69 => (1, I32, I32),
        0x6A..=0x78 => (2, I32, I32),
        0x79..=0x7B => (1, I64, I64),
        0x7C..=0x8A => (2, I64, I64),
        0xA7 => (1, I64, I32),
        0xAC | 0xAD => (1, I32, I64),
        0xC0 | 0xC1 => (1, I32, I32),
        0xC2..=0xC4 => (1, I64, I64),
        _ => return None,
    })
}

/// S-expression name of an operator, in the repo's `i32-div-s` style.
pub fn num_name(code: u8) -> Option<String> {
    Some(match code {
        0x45 => "i32-eqz".into(),
        0x46..=0x4F => format!("i32-{}", CMP[(code - 0x46) as usize]),
        0x50 => "i64-eqz".into(),
        0x51..=0x5A => format!("i64-{}", CMP[(code - 0x51) as usize]),
        0x67..=0x78 => format!("i32-{}", ARITH[(code - 0x67) as usize]),
        0x79..=0x8A => format!("i64-{}", ARITH[(code - 0x79) as usize]),
        0xA7 => "i32-wrap-i64".into(),
        0xAC => "i64-extend-i32-s".into(),
        0xAD => "i64-extend-i32-u".into(),
        0xC0 => "i32-extend8-s".into(),
        0xC1 => "i32-extend16-s".into(),
        0xC2 => "i64-extend8-s".into(),
        0xC3 => "i64-extend16-s".into(),
        0xC4 => "i64-extend32-s".into(),
        _ => return None,
    })
}

pub fn num_by_name(name: &str) -> Option<u8> {
    (0x45u8..=0xC4).find(|c| num_name(*c).as_deref() == Some(name))
}

fn is_commutative(code: u8) -> bool {
    matches!(
        code,
        0x46 | 0x47 | 0x51 | 0x52 | 0x6A | 0x6C | 0x71 | 0x72 | 0x73 | 0x7C | 0x7E | 0x83 | 0x84 | 0x85
    )
}

/// div_s, div_u, rem_s, rem_u for either width: the only pure ops that trap.
fn is_div_rem(code: u8) -> bool {
    matches!(code, 0x6D..=0x70 | 0x7F..=0x82)
}

/// Exact Wasm semantics. i32 values are kept zero-extended in a `u64`.
/// `None` means the operator traps.
pub fn eval_num(code: u8, args: &[u64]) -> Option<u64> {
    let a = args[0];
    let b = args.get(1).copied().unwrap_or(0);
    let b32 = |c: bool| Some(c as u64);
    let (a32, c32) = (a as u32, b as u32);
    let (s32, t32) = (a32 as i32, c32 as i32);
    let (s64, t64) = (a as i64, b as i64);
    let w = |v: u32| Some(v as u64);
    match code {
        0x45 => b32(a32 == 0),
        0x46 => b32(a32 == c32),
        0x47 => b32(a32 != c32),
        0x48 => b32(s32 < t32),
        0x49 => b32(a32 < c32),
        0x4A => b32(s32 > t32),
        0x4B => b32(a32 > c32),
        0x4C => b32(s32 <= t32),
        0x4D => b32(a32 <= c32),
        0x4E => b32(s32 >= t32),
        0x4F => b32(a32 >= c32),
        0x50 => b32(a == 0),
        0x51 => b32(a == b),
        0x52 => b32(a != b),
        0x53 => b32(s64 < t64),
        0x54 => b32(a < b),
        0x55 => b32(s64 > t64),
        0x56 => b32(a > b),
        0x57 => b32(s64 <= t64),
        0x58 => b32(a <= b),
        0x59 => b32(s64 >= t64),
        0x5A => b32(a >= b),
        0x67 => w(a32.leading_zeros()),
        0x68 => w(a32.trailing_zeros()),
        0x69 => w(a32.count_ones()),
        0x6A => w(a32.wrapping_add(c32)),
        0x6B => w(a32.wrapping_sub(c32)),
        0x6C => w(a32.wrapping_mul(c32)),
        0x6D => {
            if c32 == 0 || (s32 == i32::MIN && t32 == -1) {
                None
            } else {
                w(s32.wrapping_div(t32) as u32)
            }
        }
        0x6E => (c32 != 0).then(|| (a32 / c32) as u64),
        0x6F => (c32 != 0).then(|| s32.wrapping_rem(t32) as u32 as u64),
        0x70 => (c32 != 0).then(|| (a32 % c32) as u64),
        0x71 => w(a32 & c32),
        0x72 => w(a32 | c32),
        0x73 => w(a32 ^ c32),
        0x74 => w(a32.wrapping_shl(c32)),
        0x75 => w(s32.wrapping_shr(c32) as u32),
        0x76 => w(a32.wrapping_shr(c32)),
        0x77 => w(a32.rotate_left(c32 & 31)),
        0x78 => w(a32.rotate_right(c32 & 31)),
        0x79 => Some(a.leading_zeros() as u64),
        0x7A => Some(a.trailing_zeros() as u64),
        0x7B => Some(a.count_ones() as u64),
        0x7C => Some(a.wrapping_add(b)),
        0x7D => Some(a.wrapping_sub(b)),
        0x7E => Some(a.wrapping_mul(b)),
        0x7F => {
            if b == 0 || (s64 == i64::MIN && t64 == -1) {
                None
            } else {
                Some(s64.wrapping_div(t64) as u64)
            }
        }
        0x80 => (b != 0).then(|| a / b),
        0x81 => (b != 0).then(|| s64.wrapping_rem(t64) as u64),
        0x82 => (b != 0).then(|| a % b),
        0x83 => Some(a & b),
        0x84 => Some(a | b),
        0x85 => Some(a ^ b),
        0x86 => Some(a.wrapping_shl(b as u32)),
        0x87 => Some(s64.wrapping_shr(b as u32) as u64),
        0x88 => Some(a.wrapping_shr(b as u32)),
        0x89 => Some(a.rotate_left((b & 63) as u32)),
        0x8A => Some(a.rotate_right((b & 63) as u32)),
        0xA7 => w(a32),
        0xAC => Some(s32 as i64 as u64),
        0xAD => Some(a32 as u64),
        0xC0 => w(a as u8 as i8 as i32 as u32),
        0xC1 => w(a as u16 as i16 as i32 as u32),
        0xC2 => Some(a as u8 as i8 as i64 as u64),
        0xC3 => Some(a as u16 as i16 as i64 as u64),
        0xC4 => Some(s32 as i64 as u64),
        _ => panic!("eval_num: not a pure integer opcode: {:#x}", code),
    }
}

// ---------------------------------------------------------------------------
// Flat operators: decode / encode / reference interpreter
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Nop,
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    Const(Ty, u64),
    Num(u8),
}

pub fn read_uleb(b: &[u8]) -> Option<(u64, usize)> {
    let mut v = 0u64;
    for (i, byte) in b.iter().enumerate().take(10) {
        v |= ((byte & 0x7F) as u64) << (7 * i);
        if byte & 0x80 == 0 {
            return Some((v, i + 1));
        }
    }
    None
}

pub fn read_sleb(b: &[u8]) -> Option<(i64, usize)> {
    let mut v = 0i64;
    for (i, byte) in b.iter().enumerate().take(10) {
        let shift = 7 * i as u32;
        v |= ((byte & 0x7F) as i64) << shift;
        if byte & 0x80 == 0 {
            if shift + 7 < 64 && byte & 0x40 != 0 {
                v |= -1i64 << (shift + 7);
            }
            return Some((v, i + 1));
        }
    }
    None
}

pub fn write_uleb(mut v: u64, out: &mut Vec<u8>) {
    loop {
        let byte = (v & 0x7F) as u8;
        v >>= 7;
        if v == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

pub fn write_sleb(mut v: i64, out: &mut Vec<u8>) {
    loop {
        let byte = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && byte & 0x40 == 0) || (v == -1 && byte & 0x40 != 0);
        if done {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

/// Decode exactly one operator from its bytes. `None` means "not a pure op":
/// the caller treats it as a barrier and leaves its bytes untouched.
pub fn decode_op(b: &[u8]) -> Option<Op> {
    let (&code, rest) = b.split_first()?;
    match code {
        0x01 if rest.is_empty() => Some(Op::Nop),
        0x1A if rest.is_empty() => Some(Op::Drop),
        0x1B if rest.is_empty() => Some(Op::Select),
        0x20..=0x22 => {
            let (v, n) = read_uleb(rest)?;
            if n != rest.len() || v > u32::MAX as u64 {
                return None;
            }
            let i = v as u32;
            Some(match code {
                0x20 => Op::LocalGet(i),
                0x21 => Op::LocalSet(i),
                _ => Op::LocalTee(i),
            })
        }
        0x41 => {
            let (v, n) = read_sleb(rest)?;
            (n == rest.len()).then(|| Op::Const(Ty::I32, v as u32 as u64))
        }
        0x42 => {
            let (v, n) = read_sleb(rest)?;
            (n == rest.len()).then(|| Op::Const(Ty::I64, v as u64))
        }
        _ if rest.is_empty() && num_sig(code).is_some() => Some(Op::Num(code)),
        _ => None,
    }
}

pub fn encode_op(op: &Op, out: &mut Vec<u8>) {
    match *op {
        Op::Nop => out.push(0x01),
        Op::Drop => out.push(0x1A),
        Op::Select => out.push(0x1B),
        Op::LocalGet(i) => {
            out.push(0x20);
            write_uleb(i as u64, out)
        }
        Op::LocalSet(i) => {
            out.push(0x21);
            write_uleb(i as u64, out)
        }
        Op::LocalTee(i) => {
            out.push(0x22);
            write_uleb(i as u64, out)
        }
        Op::Const(Ty::I32, v) => {
            out.push(0x41);
            write_sleb(v as u32 as i32 as i64, out)
        }
        Op::Const(Ty::I64, v) => {
            out.push(0x42);
            write_sleb(v as i64, out)
        }
        Op::Num(code) => out.push(code),
    }
}

pub fn encode_ops(ops: &[Op]) -> Vec<u8> {
    let mut out = Vec::new();
    for op in ops {
        encode_op(op, &mut out);
    }
    out
}

/// Reference stack-machine interpreter (used for testing the lifter/lowerer).
/// Returns the final operand stack, or `None` on trap.
pub fn interp(ops: &[Op], locals: &mut [u64]) -> Option<Vec<u64>> {
    let mut st: Vec<u64> = Vec::new();
    for op in ops {
        match *op {
            Op::Nop => {}
            Op::Drop => {
                st.pop();
            }
            Op::Select => {
                let c = st.pop().unwrap();
                let b = st.pop().unwrap();
                let a = st.pop().unwrap();
                st.push(if c as u32 != 0 { a } else { b });
            }
            Op::LocalGet(i) => st.push(locals[i as usize]),
            Op::LocalSet(i) => locals[i as usize] = st.pop().unwrap(),
            Op::LocalTee(i) => locals[i as usize] = *st.last().unwrap(),
            Op::Const(_, v) => st.push(v),
            Op::Num(code) => {
                let (ar, _, _) = num_sig(code).unwrap();
                let at = st.len() - ar;
                let r = eval_num(code, &st[at..])?;
                st.truncate(at);
                st.push(r);
            }
        }
    }
    Some(st)
}

// ---------------------------------------------------------------------------
// Dataflow DAG
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    /// Value of a local on entry to the window.
    Input(u32, Ty),
    Const(Ty, u64),
    Num(u8, Vec<usize>),
    /// `Select(a, b, c)` is `a` if `c != 0`, else `b` (all three evaluated).
    Select(usize, usize, usize),
}

/// Hash-consed, so structural equality is id equality, and ids are in
/// topological order (children before parents).
#[derive(Default, Clone)]
pub struct Dag {
    pub nodes: Vec<Node>,
    index: HashMap<Node, usize>,
}

impl Dag {
    pub fn intern(&mut self, n: Node) -> usize {
        if let Some(&id) = self.index.get(&n) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(n.clone());
        self.index.insert(n, id);
        id
    }

    pub fn ty(&self, id: usize) -> Ty {
        match &self.nodes[id] {
            Node::Input(_, t) | Node::Const(t, _) => *t,
            Node::Num(code, _) => num_sig(*code).unwrap().2,
            Node::Select(a, _, _) => self.ty(*a),
        }
    }

    fn children(&self, id: usize) -> Vec<usize> {
        match &self.nodes[id] {
            Node::Num(_, a) => a.clone(),
            Node::Select(a, b, c) => vec![*a, *b, *c],
            _ => vec![],
        }
    }

    fn is_leaf(&self, id: usize) -> bool {
        matches!(self.nodes[id], Node::Input(..) | Node::Const(..))
    }

    fn reach_into(&self, root: usize, seen: &mut HashSet<usize>) {
        let mut work = vec![root];
        while let Some(n) = work.pop() {
            if seen.insert(n) {
                work.extend(self.children(n));
            }
        }
    }

    fn reach(&self, roots: impl IntoIterator<Item = usize>) -> HashSet<usize> {
        let mut seen = HashSet::new();
        for r in roots {
            self.reach_into(r, &mut seen);
        }
        seen
    }

    /// Evaluate every node for one assignment of the inputs. `None` = trap.
    fn eval_all(&self, input: &dyn Fn(u32, Ty) -> u64) -> Vec<Option<u64>> {
        let mut vals: Vec<Option<u64>> = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            let v = match n {
                Node::Input(i, t) => Some(input(*i, *t) & t.mask()),
                Node::Const(_, v) => Some(*v),
                Node::Num(code, args) => {
                    let mut a = [0u64; 2];
                    let mut ok = true;
                    for (k, id) in args.iter().enumerate() {
                        match vals[*id] {
                            Some(v) => a[k] = v,
                            None => ok = false,
                        }
                    }
                    if ok {
                        eval_num(*code, &a[..args.len()])
                    } else {
                        None
                    }
                }
                Node::Select(a, b, c) => match (vals[*a], vals[*b], vals[*c]) {
                    (Some(x), Some(y), Some(z)) => Some(if z as u32 != 0 { x } else { y }),
                    _ => None,
                },
            };
            vals.push(v);
        }
        vals
    }

    pub fn show(&self, id: usize) -> String {
        match &self.nodes[id] {
            Node::Input(i, _) => format!("l{}", i),
            Node::Const(Ty::I32, v) => format!("(i32-const {})", *v as u32 as i32),
            Node::Const(Ty::I64, v) => format!("(i64-const {})", *v as i64),
            Node::Num(code, args) => {
                let parts: Vec<String> = args.iter().map(|a| self.show(*a)).collect();
                format!("({} {})", num_name(*code).unwrap(), parts.join(" "))
            }
            Node::Select(a, b, c) => {
                format!("(select {} {} {})", self.show(*a), self.show(*b), self.show(*c))
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Lifting: stack machine -> DAG
// ---------------------------------------------------------------------------

/// The complete meaning of a straight-line pure window.
#[derive(Clone)]
pub struct Window {
    pub dag: Dag,
    /// Values left on the operand stack, bottom first.
    pub stack: Vec<usize>,
    /// Final value of each local the window changes, sorted by local index.
    pub writes: Vec<(u32, usize)>,
    /// Possibly-trapping values that are computed but not otherwise used.
    pub effects: Vec<usize>,
}

#[derive(Default)]
pub struct Lifter {
    dag: Dag,
    stack: Vec<usize>,
    cur: HashMap<u32, usize>,
    pub len: usize,
}

impl Lifter {
    fn local(&mut self, i: u32, t: Ty) -> usize {
        match self.cur.get(&i) {
            Some(&v) => v,
            None => self.dag.intern(Node::Input(i, t)),
        }
    }

    /// Try to absorb one operator. Returns `false`, leaving the state
    /// untouched, if the op needs a value from below the window, touches a
    /// non-integer local, or does not type-check here.
    pub fn step(&mut self, op: &Op, local_types: &[Option<Ty>]) -> bool {
        let lty = |i: u32| local_types.get(i as usize).copied().flatten();
        let n = self.stack.len();
        match *op {
            Op::Nop => {}
            Op::Drop => {
                if self.stack.pop().is_none() {
                    return false;
                }
            }
            Op::Select => {
                if n < 3 {
                    return false;
                }
                let (a, b, c) = (self.stack[n - 3], self.stack[n - 2], self.stack[n - 1]);
                if self.dag.ty(c) != Ty::I32 || self.dag.ty(a) != self.dag.ty(b) {
                    return false;
                }
                self.stack.truncate(n - 3);
                let id = self.dag.intern(Node::Select(a, b, c));
                self.stack.push(id);
            }
            Op::LocalGet(i) => {
                let Some(t) = lty(i) else { return false };
                let v = self.local(i, t);
                self.stack.push(v);
            }
            Op::LocalSet(i) | Op::LocalTee(i) => {
                let Some(t) = lty(i) else { return false };
                let Some(&v) = self.stack.last() else { return false };
                if self.dag.ty(v) != t {
                    return false;
                }
                self.cur.insert(i, v);
                if matches!(op, Op::LocalSet(_)) {
                    self.stack.pop();
                }
            }
            Op::Const(t, v) => {
                let id = self.dag.intern(Node::Const(t, v));
                self.stack.push(id);
            }
            Op::Num(code) => {
                let Some((ar, at, _)) = num_sig(code) else { return false };
                if n < ar || self.stack[n - ar..].iter().any(|v| self.dag.ty(*v) != at) {
                    return false;
                }
                let args = self.stack.split_off(n - ar);
                let id = self.dag.intern(Node::Num(code, args));
                self.stack.push(id);
            }
        }
        self.len += 1;
        true
    }

    pub fn finish(self) -> Window {
        let Lifter { dag, stack, cur, .. } = self;
        let mut writes: Vec<(u32, usize)> = cur
            .into_iter()
            .filter(|(i, v)| !matches!(dag.nodes[*v], Node::Input(j, _) if j == *i))
            .collect();
        writes.sort();
        let used = dag.reach(stack.iter().copied().chain(writes.iter().map(|w| w.1)));
        let effects = (0..dag.nodes.len())
            .filter(|id| matches!(&dag.nodes[*id], Node::Num(c, _) if is_div_rem(*c)))
            .filter(|id| !used.contains(id))
            .collect();
        Window { dag, stack, writes, effects }
    }
}

pub fn lift(ops: &[Op], local_types: &[Option<Ty>]) -> Option<Window> {
    let mut l = Lifter::default();
    for op in ops {
        if !l.step(op, local_types) {
            return None;
        }
    }
    Some(l.finish())
}

// ---------------------------------------------------------------------------
// Rewrite rules (the `(rule name ((x i32) ...) lhs rhs)` format)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub enum Pat {
    Var(usize),
    Const(Ty, u64),
    Num(u8, Vec<Pat>),
    Select(Vec<Pat>),
}

#[derive(Clone, Debug)]
pub struct Rule {
    pub name: String,
    pub vars: Vec<(String, Ty)>,
    pub lhs: Pat,
    pub rhs: Pat,
    /// Variables that occur on the left but not the right. They may only
    /// bind to subexpressions that cannot trap, or the rewrite would delete
    /// a trap that Z3 never saw (it certifies over plain variables).
    dropped: Vec<usize>,
}

#[derive(Debug)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

fn parse_sexps(text: &str) -> Result<Vec<Sexp>, String> {
    let mut stack: Vec<Vec<Sexp>> = vec![vec![]];
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            ';' => {
                for d in chars.by_ref() {
                    if d == '\n' {
                        break;
                    }
                }
            }
            '(' => stack.push(vec![]),
            ')' => {
                let done = stack.pop().unwrap();
                match stack.last_mut() {
                    Some(parent) => parent.push(Sexp::List(done)),
                    None => return Err("unbalanced ')'".into()),
                }
            }
            c if c.is_whitespace() => {}
            c => {
                let mut atom = String::from(c);
                while let Some(&d) = chars.peek() {
                    if d.is_whitespace() || d == '(' || d == ')' || d == ';' {
                        break;
                    }
                    atom.push(d);
                    chars.next();
                }
                stack.last_mut().unwrap().push(Sexp::Atom(atom));
            }
        }
    }
    if stack.len() != 1 {
        return Err("unbalanced '('".into());
    }
    Ok(stack.pop().unwrap())
}

fn to_pat(s: &Sexp, vars: &[(String, Ty)]) -> Result<Pat, String> {
    match s {
        Sexp::Atom(a) => vars
            .iter()
            .position(|(v, _)| v == a)
            .map(Pat::Var)
            .ok_or_else(|| format!("unbound variable `{}`", a)),
        Sexp::List(items) => {
            let Some(Sexp::Atom(head)) = items.first() else {
                return Err("expected an operator".into());
            };
            let args = &items[1..];
            if head == "i32-const" || head == "i64-const" {
                let [Sexp::Atom(n)] = args else {
                    return Err(format!("bad {}", head));
                };
                let v: i128 = n.parse().map_err(|_| format!("bad constant `{}`", n))?;
                return if head == "i32-const" {
                    if v < i32::MIN as i128 || v > u32::MAX as i128 {
                        return Err(format!("i32 constant out of range: {}", n));
                    }
                    Ok(Pat::Const(Ty::I32, v as u32 as u64))
                } else {
                    if v < i64::MIN as i128 || v > u64::MAX as i128 {
                        return Err(format!("i64 constant out of range: {}", n));
                    }
                    Ok(Pat::Const(Ty::I64, v as u64))
                };
            }
            let sub: Result<Vec<Pat>, String> = args.iter().map(|a| to_pat(a, vars)).collect();
            let sub = sub?;
            if head == "select" {
                if sub.len() != 3 {
                    return Err("select takes 3 operands".into());
                }
                return Ok(Pat::Select(sub));
            }
            let code = num_by_name(head).ok_or_else(|| format!("unknown operator `{}`", head))?;
            if sub.len() != num_sig(code).unwrap().0 {
                return Err(format!("wrong operand count for `{}`", head));
            }
            Ok(Pat::Num(code, sub))
        }
    }
}

fn pat_ty(p: &Pat, vars: &[(String, Ty)]) -> Result<Ty, String> {
    match p {
        Pat::Var(i) => Ok(vars[*i].1),
        Pat::Const(t, _) => Ok(*t),
        Pat::Num(code, args) => {
            let (_, at, rt) = num_sig(*code).unwrap();
            for a in args {
                if pat_ty(a, vars)? != at {
                    return Err(format!("operand type mismatch in `{}`", num_name(*code).unwrap()));
                }
            }
            Ok(rt)
        }
        Pat::Select(s) => {
            let t = pat_ty(&s[0], vars)?;
            if pat_ty(&s[1], vars)? != t || pat_ty(&s[2], vars)? != Ty::I32 {
                return Err("select type mismatch".into());
            }
            Ok(t)
        }
    }
}

fn pat_vars(p: &Pat, out: &mut HashSet<usize>) {
    match p {
        Pat::Var(i) => {
            out.insert(*i);
        }
        Pat::Const(..) => {}
        Pat::Num(_, a) | Pat::Select(a) => a.iter().for_each(|x| pat_vars(x, out)),
    }
}

pub fn parse_rules(text: &str) -> Result<Vec<Rule>, String> {
    let mut rules = Vec::new();
    for form in parse_sexps(text)? {
        let Sexp::List(items) = &form else {
            return Err("expected (rule name params lhs rhs)".into());
        };
        let [Sexp::Atom(kw), Sexp::Atom(name), Sexp::List(params), lhs, rhs] = &items[..] else {
            return Err("expected (rule name params lhs rhs)".into());
        };
        if kw != "rule" {
            return Err(format!("expected `rule`, got `{}`", kw));
        }
        let ctx = |e: String| format!("rule {}: {}", name, e);
        let mut vars = Vec::new();
        for p in params {
            let Sexp::List(pair) = p else { return Err(ctx("bad parameter".into())) };
            let [Sexp::Atom(v), Sexp::Atom(t)] = &pair[..] else {
                return Err(ctx("bad parameter".into()));
            };
            let ty = match t.as_str() {
                "i32" => Ty::I32,
                "i64" => Ty::I64,
                _ => return Err(ctx(format!("unsupported type `{}`", t))),
            };
            vars.push((v.clone(), ty));
        }
        let lhs = to_pat(lhs, &vars).map_err(ctx)?;
        let rhs = to_pat(rhs, &vars).map_err(ctx)?;
        if matches!(lhs, Pat::Var(_) | Pat::Const(..)) {
            return Err(ctx("left-hand side must be an operator".into()));
        }
        if pat_ty(&lhs, &vars).map_err(ctx)? != pat_ty(&rhs, &vars).map_err(ctx)? {
            return Err(ctx("sides have different types".into()));
        }
        let (mut lv, mut rv) = (HashSet::new(), HashSet::new());
        pat_vars(&lhs, &mut lv);
        pat_vars(&rhs, &mut rv);
        if !rv.is_subset(&lv) {
            return Err(ctx("right-hand side uses a variable the left does not bind".into()));
        }
        let mut dropped: Vec<usize> = lv.difference(&rv).copied().collect();
        dropped.sort();
        rules.push(Rule { name: name.clone(), vars, lhs, rhs, dropped });
    }
    Ok(rules)
}

// ---------------------------------------------------------------------------
// Optimizer
// ---------------------------------------------------------------------------

struct Opt<'a> {
    dag: &'a mut Dag,
    rules: &'a [Rule],
    memo: HashMap<usize, usize>,
    trap_memo: HashMap<usize, bool>,
    fuel: u32,
}

impl<'a> Opt<'a> {
    /// Could evaluating this value trap?
    fn may_trap(&mut self, id: usize) -> bool {
        if let Some(&r) = self.trap_memo.get(&id) {
            return r;
        }
        let node = self.dag.nodes[id].clone();
        let r = match &node {
            Node::Input(..) | Node::Const(..) => false,
            Node::Num(code, args) => {
                let own = is_div_rem(*code) && {
                    let signed_div = matches!(*code, 0x6D | 0x7F);
                    match &self.dag.nodes[args[1]] {
                        Node::Const(t, v) => *v == 0 || (signed_div && *v == t.mask()),
                        _ => true,
                    }
                };
                own || args.iter().any(|a| self.may_trap(*a))
            }
            Node::Select(a, b, c) => self.may_trap(*a) || self.may_trap(*b) || self.may_trap(*c),
        };
        self.trap_memo.insert(id, r);
        r
    }

    fn simp(&mut self, id: usize) -> usize {
        if let Some(&r) = self.memo.get(&id) {
            return r;
        }
        let node = self.dag.nodes[id].clone();
        let r = match node {
            Node::Input(..) | Node::Const(..) => id,
            Node::Num(code, args) => {
                let args = args.into_iter().map(|a| self.simp(a)).collect();
                self.build(Node::Num(code, args))
            }
            Node::Select(a, b, c) => {
                let (a, b, c) = (self.simp(a), self.simp(b), self.simp(c));
                self.build(Node::Select(a, b, c))
            }
        };
        self.memo.insert(id, r);
        r
    }

    /// Intern a node whose children are already simplified, simplifying it.
    fn build(&mut self, mut node: Node) -> usize {
        match &mut node {
            Node::Num(code, args) => {
                let consts: Vec<Option<u64>> = args
                    .iter()
                    .map(|a| match self.dag.nodes[*a] {
                        Node::Const(_, v) => Some(v),
                        _ => None,
                    })
                    .collect();
                if consts.iter().all(|c| c.is_some()) {
                    let vals: Vec<u64> = consts.iter().map(|c| c.unwrap()).collect();
                    // A fold that would trap is left in place, to trap at run time.
                    if let Some(v) = eval_num(*code, &vals) {
                        let rt = num_sig(*code).unwrap().2;
                        return self.dag.intern(Node::Const(rt, v));
                    }
                }
                // Canonical form: a lone constant goes on the right.
                if is_commutative(*code) && consts[0].is_some() && consts[1].is_none() {
                    args.swap(0, 1);
                }
            }
            Node::Select(a, b, c) => {
                let (a, b, c) = (*a, *b, *c);
                // Dropping an operand is only sound if it cannot trap.
                if let Node::Const(_, v) = self.dag.nodes[c] {
                    let (keep, lose) = if v != 0 { (a, b) } else { (b, a) };
                    if !self.may_trap(lose) {
                        return keep;
                    }
                }
                if a == b && !self.may_trap(c) {
                    return a;
                }
            }
            _ => {}
        }
        let id = self.dag.intern(node);
        if self.fuel == 0 {
            return id;
        }
        let rules = self.rules;
        for rule in rules {
            let mut binds = vec![None; rule.vars.len()];
            if !self.pmatch(&rule.lhs, id, &mut binds, rule) {
                continue;
            }
            if rule.dropped.iter().any(|v| self.may_trap(binds[*v].unwrap())) {
                continue;
            }
            self.fuel -= 1;
            return self.instantiate(&rule.rhs, &binds);
        }
        id
    }

    fn pmatch(&self, pat: &Pat, id: usize, binds: &mut Vec<Option<usize>>, rule: &Rule) -> bool {
        match (pat, &self.dag.nodes[id]) {
            (Pat::Var(v), _) => match binds[*v] {
                Some(prev) => prev == id,
                None => {
                    if self.dag.ty(id) != rule.vars[*v].1 {
                        return false;
                    }
                    binds[*v] = Some(id);
                    true
                }
            },
            (Pat::Const(t, v), Node::Const(t2, v2)) => t == t2 && v == v2,
            (Pat::Num(code, pats), Node::Num(code2, args)) if code == code2 => {
                let saved = binds.clone();
                if pats.iter().zip(args).all(|(p, a)| self.pmatch(p, *a, binds, rule)) {
                    return true;
                }
                *binds = saved.clone();
                if is_commutative(*code)
                    && self.pmatch(&pats[0], args[1], binds, rule)
                    && self.pmatch(&pats[1], args[0], binds, rule)
                {
                    return true;
                }
                *binds = saved;
                false
            }
            (Pat::Select(pats), Node::Select(a, b, c)) => {
                let saved = binds.clone();
                let ok = self.pmatch(&pats[0], *a, binds, rule)
                    && self.pmatch(&pats[1], *b, binds, rule)
                    && self.pmatch(&pats[2], *c, binds, rule);
                if !ok {
                    *binds = saved;
                }
                ok
            }
            _ => false,
        }
    }

    fn instantiate(&mut self, pat: &Pat, binds: &[Option<usize>]) -> usize {
        match pat {
            Pat::Var(v) => binds[*v].unwrap(),
            Pat::Const(t, v) => self.dag.intern(Node::Const(*t, *v)),
            Pat::Num(code, pats) => {
                let args = pats.iter().map(|p| self.instantiate(p, binds)).collect();
                self.build(Node::Num(*code, args))
            }
            Pat::Select(p) => {
                let a = self.instantiate(&p[0], binds);
                let b = self.instantiate(&p[1], binds);
                let c = self.instantiate(&p[2], binds);
                self.build(Node::Select(a, b, c))
            }
        }
    }
}

/// xorshift64*, so results are reproducible without a dependency.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() >> 33) as usize % n
    }
    /// Biased toward the values that break wrong rewrites.
    pub fn value(&mut self) -> u64 {
        const EDGE: [u64; 20] = [
            0, 1, 2, 3, 7, 8, 31, 32, 33, 63, 64, 0xFF, 0xFFFF,
            0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF, 0x7FFF_FFFF_FFFF_FFFF,
            0x8000_0000_0000_0000, 0xFFFF_FFFF_FFFF_FFFF, 0x5555_5555_5555_5555,
        ];
        match self.below(4) {
            0 => self.next(),
            1 => EDGE[self.below(EDGE.len())].wrapping_neg(),
            _ => EDGE[self.below(EDGE.len())],
        }
    }
}

const TEST_VECTORS: usize = 128;

/// Simplify a window in place. On `Err` the window is unchanged: the result
/// disagreed with the original on a concrete input, which means a rule in
/// the rule file is unsound (it was not certified) or there is a bug here.
pub fn optimize_window(w: &mut Window, rules: &[Rule], seed: u64) -> Result<(), String> {
    let (stack, writes, effects) = {
        let mut o = Opt {
            dag: &mut w.dag,
            rules,
            memo: HashMap::new(),
            trap_memo: HashMap::new(),
            fuel: 4096,
        };
        let stack: Vec<usize> = w.stack.iter().map(|v| o.simp(*v)).collect();
        let writes: Vec<(u32, usize)> = w.writes.iter().map(|(i, v)| (*i, o.simp(*v))).collect();
        let mut effects = Vec::new();
        for e in &w.effects {
            let s = o.simp(*e);
            if o.may_trap(s) {
                effects.push(s);
            }
        }
        (stack, writes, effects)
    };

    let mut rng = Rng(seed | 1);
    for _ in 0..TEST_VECTORS {
        let mut assign: HashMap<u32, u64> = HashMap::new();
        for n in &w.dag.nodes {
            if let Node::Input(i, _) = n {
                assign.insert(*i, rng.value());
            }
        }
        let vals = w.dag.eval_all(&|i, _| assign[&i]);
        let outcome = |stack: &[usize], writes: &[(u32, usize)], effects: &[usize]| {
            let ids = stack.iter().chain(writes.iter().map(|w| &w.1)).chain(effects);
            let mut out = Vec::new();
            for id in ids {
                out.push(vals[*id]?);
            }
            out.truncate(stack.len() + writes.len());
            Some(out)
        };
        let before = outcome(&w.stack, &w.writes, &w.effects);
        let after = outcome(&stack, &writes, &effects);
        if before != after {
            return Err(format!(
                "differential test failed (inputs {:?}): {:?} vs {:?}",
                assign, before, after
            ));
        }
    }

    w.stack = stack;
    w.writes = writes
        .into_iter()
        .filter(|(i, v)| !matches!(w.dag.nodes[*v], Node::Input(j, _) if j == *i))
        .collect();
    w.effects = effects;
    Ok(())
}

// ---------------------------------------------------------------------------
// Lowering: DAG -> stack machine
// ---------------------------------------------------------------------------

struct Emit<'a> {
    dag: &'a Dag,
    shared: HashSet<usize>,
    /// Non-leaf values currently held in a local.
    avail: HashMap<usize, u32>,
    out: Vec<Op>,
    temp: &'a mut dyn FnMut(Ty) -> u32,
}

impl<'a> Emit<'a> {
    fn value(&mut self, id: usize, tee: bool) {
        if let Some(&l) = self.avail.get(&id) {
            self.out.push(Op::LocalGet(l));
            return;
        }
        match &self.dag.nodes[id] {
            Node::Input(i, _) => self.out.push(Op::LocalGet(*i)),
            Node::Const(t, v) => self.out.push(Op::Const(*t, *v)),
            Node::Num(code, args) => {
                for a in args {
                    self.value(*a, true);
                }
                self.out.push(Op::Num(*code));
            }
            Node::Select(a, b, c) => {
                for x in [*a, *b, *c] {
                    self.value(x, true);
                }
                self.out.push(Op::Select);
            }
        }
        if tee && self.shared.contains(&id) {
            let t = (self.temp)(self.dag.ty(id));
            self.out.push(Op::LocalTee(t));
            self.avail.insert(id, t);
        }
    }
}

/// Stackify a window. `temp` hands out scratch locals for shared values.
///
/// Emission order: unused trapping values (dropped), then writes that are
/// safe to perform immediately, then the stack results, then the remaining
/// writes as a parallel assignment (all values pushed before any is stored).
pub fn lower(w: &Window, temp: &mut dyn FnMut(Ty) -> u32) -> Vec<Op> {
    let dag = &w.dag;
    let main = dag.reach(w.stack.iter().copied().chain(w.writes.iter().map(|x| x.1)));
    let mut seen = main.clone();
    let mut effects = Vec::new();
    for e in &w.effects {
        if !seen.contains(e) {
            effects.push(*e);
            dag.reach_into(*e, &mut seen);
        }
    }

    // A write to local k may happen early iff nothing emitted after it still
    // needs k's original value.
    let mut early = Vec::new();
    let mut late = Vec::new();
    for (wi, &(k, v)) in w.writes.iter().enumerate() {
        let input = dag.index.get(&Node::Input(k, dag.ty(v))).copied();
        let others = w
            .stack
            .iter()
            .copied()
            .chain(w.writes.iter().enumerate().filter(|(j, _)| *j != wi).map(|(_, x)| x.1));
        let safe = match input {
            None => true,
            Some(inp) => !dag.reach(others).contains(&inp),
        };
        if safe {
            early.push((k, v));
        } else {
            late.push((k, v));
        }
    }

    let mut uses: HashMap<usize, usize> = HashMap::new();
    let roots = effects.iter().chain(&w.stack).copied().chain(w.writes.iter().map(|x| x.1));
    for r in roots {
        *uses.entry(r).or_default() += 1;
    }
    for n in &seen {
        for c in dag.children(*n) {
            *uses.entry(c).or_default() += 1;
        }
    }
    let shared = uses
        .into_iter()
        .filter(|(id, n)| *n > 1 && !dag.is_leaf(*id))
        .map(|(id, _)| id)
        .collect();

    let mut e = Emit { dag, shared, avail: HashMap::new(), out: Vec::new(), temp };
    for id in effects {
        e.value(id, true);
        e.out.push(Op::Drop);
    }
    for (k, v) in early {
        // The destination local doubles as the scratch local for this value.
        e.value(v, false);
        e.out.push(Op::LocalSet(k));
        if !dag.is_leaf(v) && !e.avail.contains_key(&v) {
            e.avail.insert(v, k);
        }
    }
    for v in &w.stack {
        e.value(*v, true);
    }
    for (_, v) in &late {
        e.value(*v, true);
    }
    for (k, _) in late.iter().rev() {
        e.out.push(Op::LocalSet(*k));
    }

    // `local.set k; local.get k` is `local.tee k`.
    let mut out: Vec<Op> = Vec::with_capacity(e.out.len());
    for op in e.out {
        match (out.last(), op) {
            (Some(Op::LocalSet(a)), Op::LocalGet(b)) if *a == b => {
                *out.last_mut().unwrap() = Op::LocalTee(b);
            }
            _ => out.push(op),
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Whole function bodies
// ---------------------------------------------------------------------------

/// Longest window lifted as one unit (bounds recursion depth and DAG size).
pub const MAX_WINDOW_OPS: usize = 2048;

#[derive(Default, Debug, Clone)]
pub struct Stats {
    pub functions: usize,
    pub functions_changed: usize,
    pub windows: usize,
    pub windows_rewritten: usize,
    pub windows_rejected: usize,
    pub bytes_before: usize,
    pub bytes_after: usize,
}

/// Visit every pure window of a function body.
///
/// `op_offsets` are the byte offsets (relative to `body`) of each operator,
/// ascending; the first one is where the local declarations end.
/// `local_types` covers params then declared locals; `None` marks a local
/// that is not i32/i64. The callback gets `(byte_start, byte_end, window)`.
pub fn scan_windows(
    body: &[u8],
    op_offsets: &[usize],
    local_types: &[Option<Ty>],
    mut visit: impl FnMut(usize, usize, Window),
) {
    let n = op_offsets.len();
    let end_of = |i: usize| if i + 1 < n { op_offsets[i + 1] } else { body.len() };
    let mut i = 0;
    while i < n {
        let mut lifter = Lifter::default();
        let mut j = i;
        while j < n && j - i < MAX_WINDOW_OPS {
            match decode_op(&body[op_offsets[j]..end_of(j)]) {
                Some(op) if lifter.step(&op, local_types) => j += 1,
                _ => break,
            }
        }
        if j > i {
            visit(op_offsets[i], end_of(j - 1), lifter.finish());
            i = j;
        } else {
            i += 1; // barrier, or an op that needs a value from below the window
        }
    }
}

/// Append `extra` locals to a body's local declarations.
/// `decls` is the body prefix up to the first operator.
pub fn extend_local_decls(decls: &[u8], extra: &[Ty]) -> Option<Vec<u8>> {
    let (groups, n) = read_uleb(decls)?;
    let mut runs: Vec<(u32, Ty)> = Vec::new();
    for t in extra {
        match runs.last_mut() {
            Some((count, rt)) if rt == t => *count += 1,
            _ => runs.push((1, *t)),
        }
    }
    let mut out = Vec::new();
    write_uleb(groups + runs.len() as u64, &mut out);
    out.extend_from_slice(&decls[n..]);
    for (count, t) in runs {
        write_uleb(count as u64, &mut out);
        out.push(t.byte());
    }
    Some(out)
}

/// Optimize one function body. Returns the new body if it is strictly
/// smaller, otherwise `None` (the original bytes should be kept verbatim).
pub fn optimize_body(
    body: &[u8],
    op_offsets: &[usize],
    local_types: &[Option<Ty>],
    rules: &[Rule],
    stats: &mut Stats,
    warn: &mut dyn FnMut(String),
) -> Option<Vec<u8>> {
    stats.functions += 1;
    stats.bytes_before += body.len();
    let first = *op_offsets.first()?;
    let mut pool: Vec<Ty> = Vec::new();
    let mut patches: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    let base = local_types.len() as u32;

    let mut pending = Vec::new();
    scan_windows(body, op_offsets, local_types, |s, e, w| pending.push((s, e, w)));
    for (start, end, mut w) in pending {
        stats.windows += 1;
        if let Err(msg) = optimize_window(&mut w, rules, start as u64 + 0x9E37_79B9) {
            stats.windows_rejected += 1;
            warn(format!("window at +{}: {}", start, msg));
            continue;
        }
        let pool_before = pool.len();
        let mut in_use = vec![false; pool.len()];
        let mut temp = |t: Ty| -> u32 {
            let slot = (0..pool.len()).find(|i| pool[*i] == t && !in_use[*i]);
            let slot = slot.unwrap_or_else(|| {
                pool.push(t);
                in_use.push(false);
                pool.len() - 1
            });
            in_use[slot] = true;
            base + slot as u32
        };
        let bytes = encode_ops(&lower(&w, &mut temp));
        // Each new scratch local costs at most two bytes of declaration.
        if bytes.len() + 2 * (pool.len() - pool_before) < end - start {
            stats.windows_rewritten += 1;
            patches.push((start, end, bytes));
        } else {
            pool.truncate(pool_before);
        }
    }

    let mut out = if pool.is_empty() {
        body[..first].to_vec()
    } else {
        extend_local_decls(&body[..first], &pool)?
    };
    let mut at = first;
    for (start, end, bytes) in &patches {
        out.extend_from_slice(&body[at..*start]);
        out.extend_from_slice(bytes);
        at = *end;
    }
    out.extend_from_slice(&body[at..]);

    if !patches.is_empty() && out.len() < body.len() {
        stats.functions_changed += 1;
        stats.bytes_after += out.len();
        Some(out)
    } else {
        stats.bytes_after += body.len();
        None
    }
}

/// Render a window for the synthesis layers (Rosette / LLM CEGIS): each
/// output as an expression over the entry values of locals (`l0`, `l1`...).
pub fn show_window(func: usize, start: usize, end: usize, w: &Window) -> String {
    let d = &w.dag;
    let stack: Vec<String> =
        w.stack.iter().map(|v| format!("({} {})", d.ty(*v).name(), d.show(*v))).collect();
    let locals: Vec<String> = w
        .writes
        .iter()
        .map(|(k, v)| format!("({} {} {})", k, d.ty(*v).name(), d.show(*v)))
        .collect();
    let effects: Vec<String> = w.effects.iter().map(|v| d.show(*v)).collect();
    let mut inputs: Vec<(u32, Ty)> = d
        .nodes
        .iter()
        .filter_map(|n| match n {
            Node::Input(i, t) => Some((*i, *t)),
            _ => None,
        })
        .collect();
    inputs.sort_by_key(|x| x.0);
    let inputs: Vec<String> = inputs.iter().map(|(i, t)| format!("(l{} {})", i, t.name())).collect();
    format!(
        "(window (func {}) (bytes {} {})\n  (inputs {})\n  (stack {})\n  (locals {})\n  (effects {}))",
        func,
        start,
        end,
        inputs.join(" "),
        stack.join(" "),
        locals.join(" "),
        effects.join(" ")
    )
}

/// Does the window compute anything (as opposed to only moving values)?
pub fn is_interesting(w: &Window) -> bool {
    let roots = w.stack.iter().chain(w.writes.iter().map(|x| &x.1)).chain(&w.effects);
    roots.into_iter().any(|v| !w.dag.is_leaf(*v))
}

#[cfg(test)]
#[path = "window_tests.rs"]
mod tests;
