//! Window-based superoptimization core for arbitrary Wasm functions.
//!
//! This module has no dependencies. It works on the raw bytes of a function
//! body plus the byte offset of each operator (which the caller gets from
//! `wasmparser`), so it never needs to understand the full opcode space:
//!
//! 1. **Scan**: runs of code the lifter understands are *windows*: pure
//!    integer ops, locals, constants, loads, and three kinds of control
//!    flow that can be turned into straight-line code (short pure `if`s,
//!    branch-free `block`s, counted loops with closed forms). Everything
//!    else is a *barrier* whose bytes are never touched.
//! 2. **Lift**: a window is abstractly interpreted from the stack machine
//!    into a hash-consed dataflow DAG. Its meaning is: the values it takes
//!    from and leaves on the operand stack, the locals it writes, and
//!    whether it traps. Values produced by barriers (a call result, a
//!    global) enter as opaque stack inputs.
//! 3. **Optimize**: constant folding plus the Z3-certified rewrite rules
//!    (`rules.sexpr`, as exported from `shen/rules.shen`), applied bottom-up
//!    with trap preservation, then checked by differential testing.
//! 4. **Lower**: the DAG is stackified back to Wasm, sharing subexpressions
//!    through locals, and spliced in only if it is strictly smaller (or it
//!    removed a loop).
//!
//! Between windows, facts about memory (`load(a) == v`) are carried across
//! stores that provably do not overlap, which gives store-to-load forwarding
//! and redundant-load elimination within straight-line code.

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
    /// Integer load from memory 0: `(opcode, align, offset)`.
    Load(u8, u32, u32),
    /// Lowering only: "the k-th value that was on the stack on entry is
    /// already here". Never encoded.
    StackIn(u32),
}

/// Result type of an integer load opcode.
pub fn load_ty(code: u8) -> Option<Ty> {
    match code {
        0x28 | 0x2C..=0x2F => Some(Ty::I32),
        0x29 | 0x30..=0x35 => Some(Ty::I64),
        _ => None,
    }
}

/// Bytes read by a load opcode.
fn load_width(code: u8) -> u64 {
    match code {
        0x28 | 0x34 | 0x35 => 4,
        0x29 => 8,
        0x2C | 0x2D | 0x30 | 0x31 => 1,
        _ => 2,
    }
}

/// `(bytes written, the full-width load this store answers)`.
fn store_info(code: u8) -> Option<(u64, Option<u8>)> {
    Some(match code {
        0x36 => (4, Some(0x28)),
        0x37 => (8, Some(0x29)),
        0x38 | 0x3E => (4, None),
        0x39 => (8, None),
        0x3A | 0x3C => (1, None),
        0x3B | 0x3D => (2, None),
        _ => return None,
    })
}

fn load_name(code: u8) -> &'static str {
    const NAMES: [&str; 14] = [
        "i32-load", "i64-load", "", "", "i32-load8-s", "i32-load8-u", "i32-load16-s",
        "i32-load16-u", "i64-load8-s", "i64-load8-u", "i64-load16-s", "i64-load16-u",
        "i64-load32-s", "i64-load32-u",
    ];
    NAMES[(code - 0x28) as usize]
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

/// `(align, offset)` of a memory instruction on memory 0 with a 32-bit
/// offset; `None` for multi-memory or memory64 encodings.
fn parse_memarg(rest: &[u8]) -> Option<(u32, u32)> {
    let (align, n1) = read_uleb(rest)?;
    let (offset, n2) = read_uleb(&rest[n1..])?;
    (n1 + n2 == rest.len() && align < 64 && offset <= u32::MAX as u64)
        .then_some((align as u32, offset as u32))
}

/// Decode exactly one operator from its bytes. `None` means "not a pure op":
/// the caller treats it as a barrier and leaves its bytes untouched.
/// Loads are only decoded when `mem` is set (memory 0 is a 32-bit memory).
pub fn decode_op(b: &[u8], mem: bool) -> Option<Op> {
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
        _ if mem && load_ty(code).is_some() => {
            let (align, offset) = parse_memarg(rest)?;
            Some(Op::Load(code, align, offset))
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
        Op::Load(code, align, offset) => {
            out.push(code);
            write_uleb(align as u64, out);
            write_uleb(offset as u64, out)
        }
        Op::StackIn(_) => panic!("StackIn is a lowering marker, not an instruction"),
    }
}

pub fn encode_ops(ops: &[Op]) -> Vec<u8> {
    let mut out = Vec::new();
    for op in ops {
        encode_op(op, &mut out);
    }
    out
}

/// `(pops, pushes)` of a flat operator.
fn stack_effect(op: &Op) -> (usize, usize) {
    match *op {
        Op::Nop => (0, 0),
        Op::Drop | Op::LocalSet(_) => (1, 0),
        Op::Select => (3, 1),
        Op::LocalGet(_) | Op::Const(..) | Op::StackIn(_) => (0, 1),
        Op::LocalTee(_) | Op::Load(..) => (1, 1),
        Op::Num(code) => (num_sig(code).unwrap().0, 1),
    }
}

/// A deterministic stand-in for memory, for testing: any fixed function of
/// the effective address is a legal memory as long as nothing is stored.
pub fn fake_load(ea: u64, code: u8, seed: u64) -> Option<u64> {
    let mut h = ea.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ seed ^ ((code as u64) << 56);
    h ^= h >> 29;
    h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 32;
    if h & 7 == 0 {
        return None; // out of bounds
    }
    Some((h >> 3) & load_ty(code).unwrap().mask())
}

/// Reference stack-machine interpreter (used for testing the lifter/lowerer).
/// `stack` holds the values already on the operand stack. Returns the final
/// stack, or `None` on trap.
pub fn interp(ops: &[Op], locals: &mut [u64], stack: &[u64], seed: u64) -> Option<Vec<u64>> {
    let mut st: Vec<u64> = stack.to_vec();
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
            Op::Load(code, _, offset) => {
                let a = st.pop().unwrap() as u32 as u64;
                st.push(fake_load(a + offset as u64, code, seed)?);
            }
            Op::StackIn(_) => unreachable!(),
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
    /// Value already on the operand stack on entry; 0 is the top.
    StackIn(u32),
    Const(Ty, u64),
    Num(u8, Vec<usize>),
    /// `Select(a, b, c)` is `a` if `c != 0`, else `b` (all three evaluated).
    Select(usize, usize, usize),
    /// `Load(opcode, align, offset, address)`. There are no stores inside a
    /// window, so equal loads are equal values.
    Load(u8, u32, u32, usize),
}

/// Hash-consed, so structural equality is id equality, and ids are in
/// topological order (children before parents).
#[derive(Default, Clone)]
pub struct Dag {
    pub nodes: Vec<Node>,
    index: HashMap<Node, usize>,
    /// Types of stack-in values, once some use has pinned them down.
    stackin_ty: Vec<Option<Ty>>,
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

    /// `None` only for a stack-in value that nothing has typed yet.
    pub fn ty(&self, id: usize) -> Option<Ty> {
        match &self.nodes[id] {
            Node::Input(_, t) | Node::Const(t, _) => Some(*t),
            Node::StackIn(k) => self.stackin_ty.get(*k as usize).copied().flatten(),
            Node::Num(code, _) => Some(num_sig(*code).unwrap().2),
            Node::Select(a, b, _) => self.ty(*a).or_else(|| self.ty(*b)),
            Node::Load(code, ..) => load_ty(*code),
        }
    }

    fn children(&self, id: usize) -> Vec<usize> {
        match &self.nodes[id] {
            Node::Num(_, a) => a.clone(),
            Node::Select(a, b, c) => vec![*a, *b, *c],
            Node::Load(_, _, _, a) => vec![*a],
            _ => vec![],
        }
    }

    fn is_leaf(&self, id: usize) -> bool {
        matches!(self.nodes[id], Node::Input(..) | Node::Const(..) | Node::StackIn(..))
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

    /// Can this node itself trap (ignoring its operands)?
    fn own_trap(&self, id: usize) -> bool {
        match &self.nodes[id] {
            Node::Load(..) => true,
            Node::Num(code, args) if is_div_rem(*code) => {
                let signed_div = matches!(*code, 0x6D | 0x7F);
                match &self.nodes[args[1]] {
                    Node::Const(t, v) => *v == 0 || (signed_div && *v == t.mask()),
                    _ => true,
                }
            }
            _ => false,
        }
    }

    /// Evaluate every node for one assignment of the inputs. `None` = trap.
    fn eval_all(&self, input: &dyn Fn(&Node) -> u64, seed: u64) -> Vec<Option<u64>> {
        let mut vals: Vec<Option<u64>> = Vec::with_capacity(self.nodes.len());
        for (id, n) in self.nodes.iter().enumerate() {
            let v = match n {
                Node::Input(..) | Node::StackIn(_) => {
                    Some(input(n) & self.ty(id).map_or(u64::MAX, |t| t.mask()))
                }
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
                Node::Load(code, _, offset, a) => {
                    vals[*a].and_then(|a| fake_load((a as u32 as u64) + *offset as u64, *code, seed))
                }
            };
            vals.push(v);
        }
        vals
    }

    pub fn show(&self, id: usize) -> String {
        match &self.nodes[id] {
            Node::Input(i, _) => format!("l{}", i),
            Node::StackIn(k) => format!("s{}", k),
            Node::Const(Ty::I32, v) => format!("(i32-const {})", *v as u32 as i32),
            Node::Const(Ty::I64, v) => format!("(i64-const {})", *v as i64),
            Node::Num(code, args) => {
                let parts: Vec<String> = args.iter().map(|a| self.show(*a)).collect();
                format!("({} {})", num_name(*code).unwrap(), parts.join(" "))
            }
            Node::Select(a, b, c) => {
                format!("(select {} {} {})", self.show(*a), self.show(*b), self.show(*c))
            }
            Node::Load(code, _, offset, a) => {
                format!("({} {} {})", load_name(*code), offset, self.show(*a))
            }
        }
    }
}

/// An expression over the *current* values of locals: how a fact about
/// memory is carried from one window to the next.
#[derive(Clone, PartialEq, Debug)]
pub enum Expr {
    Local(u32, Ty),
    Const(Ty, u64),
    Num(u8, Vec<Expr>),
}

impl Expr {
    fn mentions(&self, local: u32) -> bool {
        match self {
            Expr::Local(k, _) => *k == local,
            Expr::Const(..) => false,
            Expr::Num(_, a) => a.iter().any(|e| e.mentions(local)),
        }
    }

    fn intern(&self, dag: &mut Dag) -> usize {
        match self {
            Expr::Local(k, t) => dag.intern(Node::Input(*k, *t)),
            Expr::Const(t, v) => dag.intern(Node::Const(*t, *v)),
            Expr::Num(code, a) => {
                let args = a.iter().map(|e| e.intern(dag)).collect();
                dag.intern(Node::Num(*code, args))
            }
        }
    }
}

/// "Reading `key` (a load opcode) at `addr + offset` yields `val`."
#[derive(Clone, Debug)]
pub struct Fact {
    key: u8,
    offset: u32,
    addr: Expr,
    val: Expr,
}

// ---------------------------------------------------------------------------
// Lifting: stack machine -> DAG
// ---------------------------------------------------------------------------

/// The complete meaning of a straight-line window.
#[derive(Clone)]
pub struct Window {
    pub dag: Dag,
    /// How many values the window takes from the stack below it.
    pub consumed: u32,
    /// Values left on the operand stack (in place of the consumed ones),
    /// bottom first.
    pub stack: Vec<usize>,
    /// Final value of each local the window changes, sorted by local index.
    pub writes: Vec<(u32, usize)>,
    /// Possibly-trapping values that are computed but not otherwise used.
    pub effects: Vec<usize>,
    /// The top stack value only matters as a branch condition (zero or not).
    pub cond_top: bool,
    /// Loops replaced by closed forms inside this window.
    pub loops: usize,
    /// `if`/`block`/`loop` constructs absorbed into this window.
    pub structured: usize,
    /// Memory facts that held on entry: `(load opcode, offset, addr, value)`.
    facts: Vec<(u8, u32, usize, usize)>,
}

#[derive(Default, Clone)]
pub struct Lifter {
    dag: Dag,
    stack: Vec<usize>,
    cur: HashMap<u32, usize>,
    consumed: u32,
    /// Inside an `if` arm: the arm may not reach below its own stack.
    no_underflow: bool,
    facts: Vec<(u8, u32, usize, usize)>,
    loops: usize,
    structured: usize,
    pub len: usize,
}

impl Lifter {
    fn with_facts(facts: &[Fact]) -> Lifter {
        let mut l = Lifter::default();
        for f in facts {
            let a = f.addr.intern(&mut l.dag);
            let v = f.val.intern(&mut l.dag);
            l.facts.push((f.key, f.offset, a, v));
        }
        l
    }

    fn local(&mut self, i: u32, t: Ty) -> usize {
        match self.cur.get(&i) {
            Some(&v) => v,
            None => self.dag.intern(Node::Input(i, t)),
        }
    }

    /// Make sure `n` values are on the abstract stack, pulling the missing
    /// ones in from below the window.
    fn need(&mut self, n: usize) -> bool {
        while self.stack.len() < n {
            if self.no_underflow {
                return false;
            }
            let id = self.dag.intern(Node::StackIn(self.consumed));
            self.dag.stackin_ty.push(None);
            self.consumed += 1;
            self.stack.insert(0, id);
        }
        true
    }

    /// Require a value to have type `t`, pinning an untyped stack-in.
    fn want(&mut self, id: usize, t: Ty) -> bool {
        match self.dag.ty(id) {
            Some(x) => x == t,
            None => match self.dag.nodes[id] {
                Node::StackIn(k) => {
                    self.dag.stackin_ty[k as usize] = Some(t);
                    true
                }
                _ => false,
            },
        }
    }

    /// Try to absorb one operator. On `false` the op is not part of the
    /// window: it touches a non-integer local or cannot be typed here.
    pub fn step(&mut self, op: &Op, local_types: &[Option<Ty>]) -> bool {
        let before = (self.consumed, self.stack.len());
        let ok = self.step_inner(op, local_types);
        if ok {
            self.len += 1;
        } else if self.consumed != before.0 {
            // Give back the stack-ins this failed step pulled in.
            let extra = (self.consumed - before.0) as usize;
            if self.stack.len() == before.1 + extra {
                self.stack.drain(..extra);
                self.consumed = before.0;
                self.dag.stackin_ty.truncate(before.0 as usize);
            }
        }
        ok
    }

    fn step_inner(&mut self, op: &Op, local_types: &[Option<Ty>]) -> bool {
        let lty = |i: u32| local_types.get(i as usize).copied().flatten();
        match *op {
            Op::Nop => {}
            Op::Drop => {
                if !self.need(1) {
                    return false;
                }
                self.stack.pop();
            }
            Op::Select => {
                if !self.need(3) {
                    return false;
                }
                let n = self.stack.len();
                let (a, b, c) = (self.stack[n - 3], self.stack[n - 2], self.stack[n - 1]);
                if !self.want(c, Ty::I32) {
                    return false;
                }
                let typed = match (self.dag.ty(a), self.dag.ty(b)) {
                    (Some(x), Some(y)) => x == y,
                    (Some(x), None) => self.want(b, x),
                    (None, Some(y)) => self.want(a, y),
                    (None, None) => false, // could be floats or references
                };
                if !typed {
                    return false;
                }
                self.stack.truncate(n - 3);
                let id = if a == b { a } else { self.dag.intern(Node::Select(a, b, c)) };
                self.stack.push(id);
            }
            Op::LocalGet(i) => {
                let Some(t) = lty(i) else { return false };
                let v = self.local(i, t);
                self.stack.push(v);
            }
            Op::LocalSet(i) | Op::LocalTee(i) => {
                let Some(t) = lty(i) else { return false };
                if !self.need(1) {
                    return false;
                }
                let v = *self.stack.last().unwrap();
                if !self.want(v, t) {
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
                if !self.need(ar) {
                    return false;
                }
                let n = self.stack.len();
                for k in n - ar..n {
                    let v = self.stack[k];
                    if !self.want(v, at) {
                        return false;
                    }
                }
                let args = self.stack.split_off(n - ar);
                let id = self.dag.intern(Node::Num(code, args));
                self.stack.push(id);
            }
            Op::Load(code, align, offset) => {
                if !self.need(1) {
                    return false;
                }
                let a = *self.stack.last().unwrap();
                if !self.want(a, Ty::I32) {
                    return false;
                }
                self.stack.pop();
                let known = self.facts.iter().find(|f| f.0 == code && f.1 == offset && f.2 == a);
                let id = match known {
                    Some(f) => f.3,
                    None => self.dag.intern(Node::Load(code, align, offset, a)),
                };
                self.stack.push(id);
            }
            Op::StackIn(_) => return false,
        }
        true
    }

    pub fn finish(self) -> Window {
        let Lifter { dag, stack, cur, consumed, facts, loops, structured, .. } = self;
        let mut writes: Vec<(u32, usize)> = cur
            .into_iter()
            .filter(|(i, v)| !matches!(dag.nodes[*v], Node::Input(j, _) if j == *i))
            .collect();
        writes.sort();
        let used = dag.reach(stack.iter().copied().chain(writes.iter().map(|w| w.1)));
        // (Fact expressions never contain trapping operators, see `rebase`.)
        let effects =
            (0..dag.nodes.len()).filter(|id| dag.own_trap(*id) && !used.contains(id)).collect();
        Window { dag, consumed, stack, writes, effects, cond_top: false, loops, structured, facts }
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
    fn new(dag: &'a mut Dag, rules: &'a [Rule]) -> Opt<'a> {
        Opt { dag, rules, memo: HashMap::new(), trap_memo: HashMap::new(), fuel: 4096 }
    }

    /// Could evaluating this value trap?
    fn may_trap(&mut self, id: usize) -> bool {
        if let Some(&r) = self.trap_memo.get(&id) {
            return r;
        }
        let r = self.dag.own_trap(id) || self.dag.children(id).into_iter().any(|c| self.may_trap(c));
        self.trap_memo.insert(id, r);
        r
    }

    fn simp(&mut self, id: usize) -> usize {
        if let Some(&r) = self.memo.get(&id) {
            return r;
        }
        let node = self.dag.nodes[id].clone();
        let r = match node {
            Node::Input(..) | Node::Const(..) | Node::StackIn(_) => id,
            Node::Num(code, args) => {
                let args = args.into_iter().map(|a| self.simp(a)).collect();
                self.build(Node::Num(code, args))
            }
            Node::Select(a, b, c) => {
                let (a, b, c) = (self.simp(a), self.simp(b), self.simp(c));
                self.build(Node::Select(a, b, c))
            }
            Node::Load(code, align, offset, a) => {
                let a = self.simp(a);
                self.dag.intern(Node::Load(code, align, offset, a))
            }
        };
        self.memo.insert(id, r);
        r
    }

    /// A value with the same zero/non-zero-ness that is cheaper to compute.
    fn truthy(&mut self, mut id: usize) -> usize {
        loop {
            let next = match &self.dag.nodes[id] {
                // x != 0
                Node::Num(0x47, a) if matches!(self.dag.nodes[a[1]], Node::Const(_, 0)) => a[0],
                // !!x
                Node::Num(0x45, a) => match &self.dag.nodes[a[0]] {
                    Node::Num(0x45, b) => b[0],
                    _ => return id,
                },
                _ => return id,
            };
            id = next;
        }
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
                // The condition only matters as zero / non-zero.
                *c = self.truthy(*c);
                while let Node::Num(0x45, inner) = &self.dag.nodes[*c] {
                    let inner = inner[0];
                    std::mem::swap(a, b);
                    *c = self.truthy(inner);
                }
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

    fn num(&mut self, code: u8, args: &[usize]) -> usize {
        self.build(Node::Num(code, args.to_vec()))
    }

    fn pmatch(&self, pat: &Pat, id: usize, binds: &mut Vec<Option<usize>>, rule: &Rule) -> bool {
        match (pat, &self.dag.nodes[id]) {
            (Pat::Var(v), _) => match binds[*v] {
                Some(prev) => prev == id,
                None => {
                    if self.dag.ty(id) != Some(rule.vars[*v].1) {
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
    let cond_top = w.cond_top && !w.stack.is_empty();
    let (stack, writes, effects) = {
        let mut o = Opt::new(&mut w.dag, rules);
        let mut stack: Vec<usize> = w.stack.iter().map(|v| o.simp(*v)).collect();
        if cond_top {
            let top = stack.pop().unwrap();
            stack.push(o.truthy(top));
        }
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
    for round in 0..TEST_VECTORS {
        let mut assign: HashMap<&Node, u64> = HashMap::new();
        for n in &w.dag.nodes {
            if matches!(n, Node::Input(..) | Node::StackIn(_)) {
                assign.insert(n, rng.value());
            }
        }
        let vals = w.dag.eval_all(&|n| assign[n], seed ^ round as u64);
        let outcome = |stack: &[usize], writes: &[(u32, usize)], effects: &[usize]| {
            let ids = stack.iter().chain(writes.iter().map(|w| &w.1)).chain(effects);
            let mut out = Vec::new();
            for id in ids {
                out.push(vals[*id]?);
            }
            out.truncate(stack.len() + writes.len());
            if cond_top {
                let top = &mut out[stack.len() - 1];
                *top = (*top as u32 != 0) as u64;
            }
            Some(out)
        };
        let before = outcome(&w.stack, &w.writes, &w.effects);
        let after = outcome(&stack, &writes, &effects);
        if before != after {
            return Err(format!("differential test failed: {:?} vs {:?}", before, after));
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

/// Scratch locals appended to a function, reused from window to window.
#[derive(Default, Clone)]
pub struct TempPool {
    pub base: u32,
    pub types: Vec<Ty>,
    in_use: Vec<bool>,
}

impl TempPool {
    pub fn new(base: u32) -> TempPool {
        TempPool { base, ..Default::default() }
    }
    fn alloc(&mut self, t: Ty) -> u32 {
        let slot = (0..self.types.len()).find(|i| self.types[*i] == t && !self.in_use[*i]);
        let slot = slot.unwrap_or_else(|| {
            self.types.push(t);
            self.in_use.push(false);
            self.types.len() - 1
        });
        self.in_use[slot] = true;
        self.base + slot as u32
    }
    /// Start a new window: every scratch local is free again.
    pub fn release_all(&mut self) {
        self.in_use.iter_mut().for_each(|u| *u = false);
    }
}

struct Emit<'a> {
    dag: &'a Dag,
    shared: &'a HashSet<usize>,
    /// Deepest stack-in under each node (-1 if none): commutative operands
    /// are emitted deepest-first so the values can be used where they lie.
    depth: &'a [i64],
    /// Non-leaf values currently held in a local.
    avail: HashMap<usize, u32>,
    out: Vec<Op>,
    pool: &'a mut TempPool,
}

impl<'a> Emit<'a> {
    fn value(&mut self, id: usize, tee: bool) {
        if let Some(&l) = self.avail.get(&id) {
            self.out.push(Op::LocalGet(l));
            return;
        }
        match &self.dag.nodes[id] {
            Node::Input(i, _) => self.out.push(Op::LocalGet(*i)),
            Node::StackIn(k) => self.out.push(Op::StackIn(*k)),
            Node::Const(t, v) => self.out.push(Op::Const(*t, *v)),
            Node::Num(code, args) => {
                if args.len() == 2 && is_commutative(*code) && self.depth[args[1]] > self.depth[args[0]] {
                    self.value(args[1], true);
                    self.value(args[0], true);
                } else {
                    for a in args {
                        self.value(*a, true);
                    }
                }
                self.out.push(Op::Num(*code));
            }
            Node::Select(a, b, c) => {
                for x in [*a, *b, *c] {
                    self.value(x, true);
                }
                self.out.push(Op::Select);
            }
            Node::Load(code, align, offset, a) => {
                self.value(*a, true);
                self.out.push(Op::Load(*code, *align, *offset));
            }
        }
        if tee && self.shared.contains(&id) {
            // Shared values always have a type: untyped stack-ins are leaves.
            let t = self.pool.alloc(self.dag.ty(id).unwrap());
            self.out.push(Op::LocalTee(t));
            self.avail.insert(id, t);
        }
    }
}

/// Is it valid to delete the `StackIn` markers, i.e. is every stack-in value
/// exactly where the code expects it without being moved?
///
/// The markers must come in runs that start on an empty virtual stack and
/// walk from some depth up to the current top of the untouched entry values.
fn stack_ins_in_place(ops: &[Op], consumed: u32) -> bool {
    let mut height = 0usize;
    let mut top = 0u32; // entry values above this index are already used up
    let mut run: Option<(u32, u32)> = None; // (start of run, next expected)
    for op in ops {
        if let Op::StackIn(k) = *op {
            match run {
                Some((_, expect)) if k != expect => return false,
                None if height != 0 || k < top => return false,
                _ => {}
            }
            let start = run.map_or(k, |r| r.0);
            height += 1;
            if k == top {
                top = start + 1;
                run = None;
            } else {
                run = Some((start, k - 1));
            }
        } else {
            if run.is_some() {
                return false;
            }
            let (pops, pushes) = stack_effect(op);
            if pops > height {
                return false;
            }
            height = height - pops + pushes;
        }
    }
    run.is_none() && top == consumed
}

enum Stmt {
    Effect(usize),
    Discard(u32),
    Write(u32, usize),
}

fn lower_with(w: &Window, pool: &mut TempPool, stash: bool) -> Option<Vec<Op>> {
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
    let stack_in: Vec<Option<usize>> =
        (0..w.consumed).map(|k| dag.index.get(&Node::StackIn(k)).copied()).collect();
    let used_in = |k: u32| stack_in[k as usize].is_some_and(|id| seen.contains(&id));

    // A write to local k may happen early iff nothing else still needs k's
    // original value.
    let mut stmts: Vec<(Option<i64>, Stmt)> = Vec::new();
    let mut late = Vec::new();
    let mut depth = vec![-1i64; dag.nodes.len()];
    for id in 0..dag.nodes.len() {
        depth[id] = match dag.nodes[id] {
            Node::StackIn(k) => k as i64,
            _ => dag.children(id).iter().map(|c| depth[*c]).max().unwrap_or(-1),
        };
    }
    let top_most = |root: usize| -> Option<i64> {
        dag.reach([root])
            .into_iter()
            .filter_map(|n| match dag.nodes[n] {
                Node::StackIn(k) => Some(k as i64),
                _ => None,
            })
            .min()
    };
    for e in &effects {
        stmts.push((top_most(*e), Stmt::Effect(*e)));
    }
    for k in 0..w.consumed {
        if !used_in(k) && !stash {
            stmts.push((Some(k as i64), Stmt::Discard(k)));
        }
    }
    for (wi, &(k, v)) in w.writes.iter().enumerate() {
        let input = dag.ty(v).and_then(|t| dag.index.get(&Node::Input(k, t)).copied());
        let others = effects
            .iter()
            .chain(&w.stack)
            .copied()
            .chain(w.writes.iter().enumerate().filter(|(j, _)| *j != wi).map(|(_, x)| x.1));
        let safe = match input {
            None => true,
            Some(inp) => !dag.reach(others).contains(&inp),
        };
        if safe {
            stmts.push((top_most(v), Stmt::Write(k, v)));
        } else {
            late.push((k, v));
        }
    }
    // Statements that use entry values go top-of-stack first.
    stmts.sort_by_key(|s| s.0.unwrap_or(-1));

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
    let shared: HashSet<usize> = uses
        .into_iter()
        .filter(|(id, n)| *n > 1 && !dag.is_leaf(*id))
        .map(|(id, _)| id)
        .collect();

    let mut e = Emit { dag, shared: &shared, depth: &depth, avail: HashMap::new(), out: Vec::new(), pool };
    if stash {
        // Move every entry value into a scratch local (or drop it), top first.
        for k in 0..w.consumed {
            if used_in(k) {
                let id = stack_in[k as usize].unwrap();
                let t = e.pool.alloc(dag.ty(id)?);
                e.out.push(Op::LocalSet(t));
                e.avail.insert(id, t);
            } else {
                e.out.push(Op::Drop);
            }
        }
    }
    for (_, stmt) in stmts {
        match stmt {
            Stmt::Effect(id) => {
                e.value(id, true);
                e.out.push(Op::Drop);
            }
            Stmt::Discard(k) => {
                e.out.push(Op::StackIn(k));
                e.out.push(Op::Drop);
            }
            Stmt::Write(k, v) => {
                // The destination local doubles as the scratch local.
                e.value(v, false);
                e.out.push(Op::LocalSet(k));
                if !dag.is_leaf(v) && !e.avail.contains_key(&v) {
                    e.avail.insert(v, k);
                }
            }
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
    let ops = e.out;

    if !stash && !stack_ins_in_place(&ops, w.consumed) {
        return None;
    }
    // `local.set k; local.get k` is `local.tee k`.
    let mut out: Vec<Op> = Vec::with_capacity(ops.len());
    for op in ops {
        match (out.last(), op) {
            (_, Op::StackIn(_)) => {}
            (Some(Op::LocalSet(a)), Op::LocalGet(b)) if *a == b => {
                *out.last_mut().unwrap() = Op::LocalTee(b);
            }
            _ => out.push(op),
        }
    }
    Some(out)
}

/// Stackify a window.
///
/// Emission order: balanced statements first (unused trapping values, entry
/// values that are simply dropped, writes that are safe to perform at once),
/// then the stack results, then the remaining writes as a parallel
/// assignment. Values that were on the stack on entry are used where they
/// lie when the order allows it, and are moved to scratch locals otherwise.
/// `None` if neither is possible (an entry value of unknown type would have
/// to be moved).
pub fn lower(w: &Window, pool: &mut TempPool) -> Option<Vec<Op>> {
    let saved = pool.clone();
    if let Some(ops) = lower_with(w, pool, false) {
        return Some(ops);
    }
    *pool = saved.clone();
    let ops = lower_with(w, pool, true);
    if ops.is_none() {
        *pool = saved;
    }
    ops
}

// ---------------------------------------------------------------------------
// Counted loops -> closed forms
// ---------------------------------------------------------------------------

/// What a loop does, as expressions over the values of locals on entry.
struct LoopSummary {
    dag: Dag,
    finals: Vec<(u32, usize)>,
}

struct LoopAn<'a> {
    o: Opt<'a>,
    written: HashSet<u32>,
    counter: u32,
    inv_memo: HashMap<usize, bool>,
    aff_memo: HashMap<usize, Option<(u32, usize)>>,
}

impl<'a> LoopAn<'a> {
    /// Loop-invariant: does not depend on any local the body writes.
    fn inv(&mut self, id: usize) -> bool {
        if let Some(&r) = self.inv_memo.get(&id) {
            return r;
        }
        let r = match self.o.dag.nodes[id] {
            Node::Input(k, _) => !self.written.contains(&k),
            Node::StackIn(_) | Node::Load(..) => false,
            _ => self.o.dag.children(id).into_iter().all(|c| self.inv(c)),
        };
        self.inv_memo.insert(id, r);
        r
    }

    fn k32(&mut self, v: u32) -> usize {
        self.o.dag.intern(Node::Const(Ty::I32, v as u64))
    }

    fn const32(&self, id: usize) -> Option<u32> {
        match self.o.dag.nodes[id] {
            Node::Const(Ty::I32, v) => Some(v as u32),
            _ => None,
        }
    }

    /// `Some((a, b))` if the i32 value is `a * counter + b` (mod 2^32) with
    /// `a` constant and `b` loop-invariant.
    fn affine(&mut self, id: usize) -> Option<(u32, usize)> {
        if let Some(r) = self.aff_memo.get(&id) {
            return *r;
        }
        let r = self.affine_inner(id);
        self.aff_memo.insert(id, r);
        r
    }

    fn affine_inner(&mut self, id: usize) -> Option<(u32, usize)> {
        if self.o.dag.ty(id) != Some(Ty::I32) {
            return None;
        }
        let node = self.o.dag.nodes[id].clone();
        if matches!(node, Node::Input(k, _) if k == self.counter) {
            return Some((1, self.k32(0)));
        }
        if self.inv(id) {
            return Some((0, id));
        }
        let Node::Num(code, args) = node else { return None };
        match code {
            0x6A | 0x6B => {
                let (ax, bx) = self.affine(args[0])?;
                let (ay, by) = self.affine(args[1])?;
                let a = if code == 0x6A { ax.wrapping_add(ay) } else { ax.wrapping_sub(ay) };
                Some((a, self.o.num(code, &[bx, by])))
            }
            0x6C => {
                let (var, k) = match (self.const32(args[0]), self.const32(args[1])) {
                    (_, Some(k)) => (args[0], k),
                    (Some(k), _) => (args[1], k),
                    _ => return None,
                };
                let (a, b) = self.affine(var)?;
                let kn = self.k32(k);
                Some((a.wrapping_mul(k), self.o.num(0x6C, &[b, kn])))
            }
            0x74 => {
                let k = self.const32(args[1])?;
                let (a, b) = self.affine(args[0])?;
                Some((a.wrapping_shl(k), self.o.num(0x74, &[b, args[1]])))
            }
            _ => None,
        }
    }
}

const LOOP_SIM_VECTORS: usize = 96;
const LOOP_SIM_CAP: usize = 4096;

/// Summarize `loop { body; if !cond break }` (`post_test`) or
/// `loop { if exit break; body }` as closed forms, for loops with a counter
/// stepping by +-1 toward an invariant bound and accumulators that are
/// affine in the counter. `None` whenever anything is outside that class.
fn summarize_loop(
    test_ops: &[Op],
    body_ops: &[Op],
    post_test: bool,
    local_types: &[Option<Ty>],
    rules: &[Rule],
) -> Option<LoopSummary> {
    let mut lf = Lifter { no_underflow: true, ..Default::default() };
    for op in test_ops {
        if !lf.step(op, local_types) {
            return None;
        }
    }
    if lf.stack.len() != 1 || (!post_test && !lf.cur.is_empty()) {
        return None;
    }
    let raw_cond = lf.stack.pop().unwrap();
    for op in body_ops {
        if !lf.step(op, local_types) {
            return None;
        }
    }
    if !lf.stack.is_empty() {
        return None;
    }
    let mut w = lf.finish();
    if w.writes.is_empty() || (0..w.dag.nodes.len()).any(|id| w.dag.own_trap(id)) {
        return None;
    }
    let raw_writes = w.writes.clone();
    let lty = |k: u32| local_types[k as usize].unwrap();

    let written: HashSet<u32> = w.writes.iter().map(|x| x.0).collect();
    let mut an = LoopAn {
        o: Opt::new(&mut w.dag, rules),
        written,
        counter: u32::MAX,
        inv_memo: HashMap::new(),
        aff_memo: HashMap::new(),
    };
    let writes: Vec<(u32, usize)> = raw_writes.iter().map(|(k, v)| (*k, an.o.simp(*v))).collect();
    let mut cond = an.o.simp(raw_cond);

    // Normalize to "continue while cmp(l, r)".
    let mut negate = !post_test; // a pre-test condition is the exit condition
    while let Node::Num(0x45, a) = &an.o.dag.nodes[cond] {
        cond = a[0];
        negate = !negate;
    }
    let (mut cmp, mut l, mut r) = match &an.o.dag.nodes[cond] {
        Node::Num(code, a) if (0x46..=0x4F).contains(code) => (*code, a[0], a[1]),
        _ => (0x47, cond, an.k32(0)),
    };
    if negate {
        cmp = match cmp {
            0x46 => 0x47,
            0x47 => 0x46,
            0x48 => 0x4E,
            0x4E => 0x48,
            0x49 => 0x4F,
            0x4F => 0x49,
            0x4A => 0x4C,
            0x4C => 0x4A,
            0x4B => 0x4D,
            _ => 0x4B,
        };
    }

    // Find the counter: an i32 local stepping by +-1 that the test is about.
    let mut found = None;
    for &(k, v) in &writes {
        if lty(k) != Ty::I32 {
            continue;
        }
        an.counter = k;
        an.aff_memo.clear();
        let Some((1, step)) = an.affine(v) else { continue };
        let c = match an.const32(step) {
            Some(1) => 1i32,
            Some(u32::MAX) => -1,
            _ => continue,
        };
        let sides = [(l, r, false), (r, l, true)];
        for (var, bound, mirrored) in sides {
            if let Some((1, d)) = an.affine(var) {
                if an.const32(d).is_some() && an.inv(bound) {
                    found = Some((k, c, d, bound, mirrored));
                }
            }
        }
        if found.is_some() {
            break;
        }
    }
    let (counter, c, d, bound, mirrored) = found?;
    if mirrored {
        cmp = match cmp {
            0x48 => 0x4A,
            0x4A => 0x48,
            0x49 => 0x4B,
            0x4B => 0x49,
            0x4C => 0x4E,
            0x4E => 0x4C,
            0x4D => 0x4F,
            0x4F => 0x4D,
            other => other,
        };
        std::mem::swap(&mut l, &mut r);
    }
    let i0 = an.o.dag.intern(Node::Input(counter, Ty::I32));
    let u0 = an.o.num(0x6A, &[i0, d]);
    let mut n = bound;
    // `<=` / `>=` against a constant that is not the extreme value.
    if let Some(nv) = an.const32(n) {
        let (to, delta, extreme) = match cmp {
            0x4C => (0x48, 1u32, i32::MAX as u32),
            0x4D => (0x49, 1, u32::MAX),
            0x4E => (0x4A, u32::MAX, i32::MIN as u32),
            0x4F => (0x4B, u32::MAX, 0),
            _ => (cmp, 0, 0),
        };
        if to != cmp && nv != extreme {
            cmp = to;
            n = an.k32(nv.wrapping_add(delta));
        }
    }
    // m = number of iterations for which the test says "continue".
    let zero = an.k32(0);
    let one = an.k32(1);
    let m = match (cmp, c) {
        (0x47, 1) => an.o.num(0x6B, &[n, u0]),
        (0x47, -1) => an.o.num(0x6B, &[u0, n]),
        (0x48 | 0x49, 1) => {
            let diff = an.o.num(0x6B, &[n, u0]);
            let go = an.o.num(cmp, &[u0, n]);
            an.o.build(Node::Select(diff, zero, go))
        }
        (0x4A | 0x4B, -1) => {
            let diff = an.o.num(0x6B, &[u0, n]);
            let go = an.o.num(cmp, &[u0, n]);
            an.o.build(Node::Select(diff, zero, go))
        }
        _ => return None,
    };

    // T = trip count (m, or m + 1 for a post-test loop, which can be 2^32),
    // all mod 2^32:  t32 = T,  c2 = T*(T-1)/2,  tm1 = T - 1.
    let half = an.o.num(0x76, &[m, one]);
    let (t32, c2, tm1) = if post_test {
        let t32 = an.o.num(0x6A, &[m, one]);
        let odd = an.o.num(0x72, &[m, one]);
        let low = an.o.num(0x71, &[m, one]);
        let up = an.o.num(0x6A, &[half, low]);
        (t32, an.o.num(0x6C, &[odd, up]), m)
    } else {
        let tm1 = an.o.num(0x6B, &[m, one]);
        let odd = an.o.num(0x72, &[tm1, one]);
        (m, an.o.num(0x6C, &[half, odd]), tm1)
    };
    let step = |an: &mut LoopAn, base: usize, by: usize| an.o.num(if c == 1 { 0x6A } else { 0x6B }, &[base, by]);
    // s = sum of the counter's entry value over all iterations.
    let s = {
        let a = an.o.num(0x6C, &[t32, i0]);
        step(&mut an, a, c2)
    };
    let t64 = {
        let e = an.o.num(0xAD, &[m]);
        if post_test {
            let one64 = an.o.dag.intern(Node::Const(Ty::I64, 1));
            an.o.num(0x7C, &[e, one64])
        } else {
            e
        }
    };
    let last = step(&mut an, i0, tm1); // counter on entry to the last iteration
    // A value that is only meaningful if the body ran at least once.
    let ran = |an: &mut LoopAn, v: usize, old: usize| {
        if post_test {
            v
        } else {
            an.o.build(Node::Select(v, old, m))
        }
    };

    an.counter = counter;
    an.aff_memo.clear();
    let mut finals = Vec::new();
    for &(k, v) in &writes {
        let t = lty(k);
        let a0 = an.o.dag.intern(Node::Input(k, t));
        let node = an.o.dag.nodes[v].clone();
        // `a = a op g`
        let acc = match &node {
            Node::Num(code, args) if args[0] == a0 => Some((*code, args[1])),
            Node::Num(code, args) if args[1] == a0 && is_commutative(*code) => Some((*code, args[0])),
            _ => None,
        };
        let fin = if k == counter {
            step(&mut an, i0, t32)
        } else if t == Ty::I32 {
            match acc {
                Some((code @ (0x6A | 0x6B), g)) if an.affine(g).is_some() => {
                    let (a, b) = an.affine(g).unwrap();
                    let ka = an.k32(a);
                    let x = an.o.num(0x6C, &[s, ka]);
                    let y = an.o.num(0x6C, &[b, t32]);
                    let total = an.o.num(0x6A, &[x, y]);
                    an.o.num(code, &[a0, total])
                }
                Some((0x73, g)) if an.inv(g) => {
                    let odd = an.o.num(0x71, &[t32, one]);
                    let x = an.o.num(0x6C, &[g, odd]);
                    an.o.num(0x73, &[a0, x])
                }
                _ => {
                    let (a, b) = an.affine(v)?;
                    let ka = an.k32(a);
                    let x = an.o.num(0x6C, &[last, ka]);
                    let val = an.o.num(0x6A, &[x, b]);
                    ran(&mut an, val, a0)
                }
            }
        } else {
            match acc {
                Some((code @ (0x7C | 0x7D), g)) if an.inv(g) => {
                    let total = an.o.num(0x7E, &[g, t64]);
                    an.o.num(code, &[a0, total])
                }
                Some((0x85, g)) if an.inv(g) => {
                    let one64 = an.o.dag.intern(Node::Const(Ty::I64, 1));
                    let odd = an.o.num(0x83, &[t64, one64]);
                    let x = an.o.num(0x7E, &[g, odd]);
                    an.o.num(0x85, &[a0, x])
                }
                _ if an.inv(v) => ran(&mut an, v, a0),
                _ => return None,
            }
        };
        finals.push((k, fin));
    }
    drop(an);

    // Self-check: run the loop concretely and compare with the closed forms.
    let dag = &w.dag;
    let mut rng = Rng(0x10_0F ^ (dag.nodes.len() as u64) << 8);
    let mut checked = 0;
    for _ in 0..LOOP_SIM_VECTORS {
        let mut entry: HashMap<u32, u64> = HashMap::new();
        for node in &dag.nodes {
            if let Node::Input(k, t) = node {
                let v = match rng.below(8) {
                    0 => rng.value(),
                    1 => (rng.below(40) as u64).wrapping_neg(),
                    _ => rng.below(40) as u64,
                };
                entry.insert(*k, v & t.mask());
            }
        }
        let mut state = entry.clone();
        let mut done = false;
        for _ in 0..LOOP_SIM_CAP {
            let vals = dag.eval_all(&|n| if let Node::Input(k, _) = n { state[k] } else { 0 }, 0);
            let test = vals[raw_cond].unwrap() as u32 != 0;
            if !post_test && test {
                done = true;
                break;
            }
            let next: Vec<(u32, u64)> = raw_writes.iter().map(|(k, v)| (*k, vals[*v].unwrap())).collect();
            state.extend(next);
            if post_test && !test {
                done = true;
                break;
            }
        }
        if !done {
            continue;
        }
        let vals = dag.eval_all(&|n| if let Node::Input(k, _) = n { entry[k] } else { 0 }, 0);
        if finals.iter().any(|(k, f)| vals[*f] != Some(state[k])) {
            return None;
        }
        checked += 1;
    }
    if checked < LOOP_SIM_VECTORS / 4 {
        return None;
    }
    Some(LoopSummary { dag: w.dag, finals })
}

// ---------------------------------------------------------------------------
// Whole function bodies
// ---------------------------------------------------------------------------

/// Longest window lifted as one unit (bounds recursion depth and DAG size).
pub const MAX_WINDOW_OPS: usize = 1024;
/// An `if` becomes a `select` only if each arm is this short...
const MAX_ARM_OPS: usize = 8;
/// ...and the two arms together compute at most this many new values.
const MAX_ARM_NODES: usize = 12;
const MAX_LOOP_OPS: usize = 64;
const MAX_FACTS: usize = 16;

#[derive(Default, Debug, Clone)]
pub struct Stats {
    pub functions: usize,
    pub functions_changed: usize,
    pub windows: usize,
    pub windows_rewritten: usize,
    pub windows_rejected: usize,
    pub loops_collapsed: usize,
    pub branches_folded: usize,
    pub bytes_before: usize,
    pub bytes_after: usize,
}

/// A function body plus what the scanner needs to know about it.
#[derive(Clone, Copy)]
struct Ctx<'a> {
    body: &'a [u8],
    offs: &'a [usize],
    lt: &'a [Option<Ty>],
    mem: bool,
}

impl<'a> Ctx<'a> {
    fn end_of(&self, i: usize) -> usize {
        if i + 1 < self.offs.len() {
            self.offs[i + 1]
        } else {
            self.body.len()
        }
    }
    fn bytes(&self, i: usize) -> &'a [u8] {
        &self.body[self.offs[i]..self.end_of(i)]
    }
    fn code(&self, i: usize) -> u8 {
        self.body[self.offs[i]]
    }
    fn pure(&self, i: usize, mem: bool) -> Option<Op> {
        decode_op(self.bytes(i), mem)
    }

    /// Pure ops from `from` up to (not including) the first op whose bytes
    /// are `stop`. `None` if anything else comes first.
    fn pure_until(&self, from: usize, hi: usize, stop: &[u8], max: usize) -> Option<(Vec<Op>, usize)> {
        let mut ops = Vec::new();
        let mut k = from;
        while k < hi {
            if self.bytes(k) == stop {
                return Some((ops, k));
            }
            ops.push(self.pure(k, false)?);
            if ops.len() > max {
                return None;
            }
            k += 1;
        }
        None
    }

    /// Lift as much as possible starting at op `i`. Returns the first op
    /// that is not part of the window.
    fn scan(&self, i: usize, hi: usize, structured: bool, facts: &[Fact], rules: &[Rule]) -> (usize, Lifter) {
        let mut l = Lifter::with_facts(facts);
        let mut j = i;
        while j < hi && l.len < MAX_WINDOW_OPS {
            if let Some(op) = self.pure(j, self.mem) {
                if !l.step(&op, self.lt) {
                    break;
                }
                j += 1;
                continue;
            }
            let next = if structured {
                match self.code(j) {
                    0x04 => self.try_if(&l, j, hi),
                    0x03 => self.try_loop(&l, j, hi, rules),
                    0x02 => self.try_loop(&l, j, hi, rules).or_else(|| self.try_block(&l, j, hi)),
                    _ => None,
                }
            } else {
                None
            };
            match next {
                Some((k, lifted)) => {
                    l = lifted;
                    j = k;
                }
                None => break,
            }
        }
        (j, l)
    }

    /// `if` with short, pure, non-trapping arms: both arms are computed and
    /// every result becomes a `select`.
    fn try_if(&self, l: &Lifter, j: usize, hi: usize) -> Option<(usize, Lifter)> {
        let results = match self.bytes(j) {
            [0x04, 0x40] => 0,
            [0x04, 0x7F | 0x7E] => 1,
            _ => return None,
        };
        let mut arms: Vec<Vec<Op>> = vec![vec![]];
        let mut k = j + 1;
        loop {
            if k >= hi {
                return None;
            }
            match self.bytes(k) {
                [0x0B] => break,
                [0x05] if arms.len() == 1 => arms.push(vec![]),
                _ => {
                    let arm = arms.last_mut().unwrap();
                    arm.push(self.pure(k, false)?);
                    if arm.len() > MAX_ARM_OPS {
                        return None;
                    }
                }
            }
            k += 1;
        }
        let mut t = l.clone();
        if !t.need(1) {
            return None;
        }
        let cond = t.stack.pop().unwrap();
        if !t.want(cond, Ty::I32) {
            return None;
        }
        let below = std::mem::take(&mut t.stack);
        let cur0 = t.cur.clone();
        let first_new = t.dag.nodes.len();
        let outer_rule = std::mem::replace(&mut t.no_underflow, true);
        let mut outs = Vec::new();
        for arm in arms.iter().chain(std::iter::repeat(&vec![]).take(2 - arms.len())) {
            for op in arm {
                if !t.step(op, self.lt) {
                    return None;
                }
            }
            let stack = std::mem::take(&mut t.stack);
            if stack.len() != results {
                return None;
            }
            outs.push((stack, std::mem::replace(&mut t.cur, cur0.clone())));
        }
        t.no_underflow = outer_rule;
        let new_nodes = first_new..t.dag.nodes.len();
        if new_nodes.len() > MAX_ARM_NODES || new_nodes.into_iter().any(|id| t.dag.own_trap(id)) {
            return None;
        }
        let (then_out, else_out) = (&outs[0], &outs[1]);
        t.stack = below;
        for r in 0..results {
            let (a, b) = (then_out.0[r], else_out.0[r]);
            let v = if a == b { a } else { t.dag.intern(Node::Select(a, b, cond)) };
            t.stack.push(v);
        }
        let mut keys: Vec<u32> = then_out.1.keys().chain(else_out.1.keys()).copied().collect();
        keys.sort();
        keys.dedup();
        for key in keys {
            let ty = self.lt[key as usize]?;
            let entry = t.local(key, ty);
            let a = *then_out.1.get(&key).unwrap_or(&entry);
            let b = *else_out.1.get(&key).unwrap_or(&entry);
            let v = if a == b { a } else { t.dag.intern(Node::Select(a, b, cond)) };
            t.cur.insert(key, v);
        }
        t.structured += 1;
        t.len += 2;
        Some((k + 1, t))
    }

    /// A `block` with only pure code inside has no branches to it, so its
    /// `block` and `end` are no-ops.
    fn try_block(&self, l: &Lifter, j: usize, hi: usize) -> Option<(usize, Lifter)> {
        if !matches!(self.bytes(j), [0x02, 0x40 | 0x7F | 0x7E]) {
            return None;
        }
        let mut t = l.clone();
        let mut k = j + 1;
        while k < hi && self.bytes(k) != [0x0B] {
            let op = self.pure(k, self.mem)?;
            if t.len >= MAX_WINDOW_OPS || !t.step(&op, self.lt) {
                return None;
            }
            k += 1;
        }
        if k >= hi {
            return None;
        }
        t.structured += 1;
        Some((k + 1, t))
    }

    /// `loop body; br_if 0 end`, or `block loop test; br_if 1; body; br 0
    /// end end`, replaced by closed forms when `summarize_loop` can.
    fn try_loop(&self, l: &Lifter, j: usize, hi: usize, rules: &[Rule]) -> Option<(usize, Lifter)> {
        let (summary, next) = if self.bytes(j) == [0x03, 0x40] {
            let (ops, k) = self.pure_until(j + 1, hi, &[0x0D, 0x00], MAX_LOOP_OPS)?;
            if k + 1 >= hi || self.bytes(k + 1) != [0x0B] {
                return None;
            }
            (summarize_loop(&ops, &[], true, self.lt, rules)?, k + 2)
        } else if self.bytes(j) == [0x02, 0x40] && j + 1 < hi && self.bytes(j + 1) == [0x03, 0x40] {
            let (test, k) = self.pure_until(j + 2, hi, &[0x0D, 0x01], MAX_LOOP_OPS)?;
            let (body, k) = self.pure_until(k + 1, hi, &[0x0C, 0x00], MAX_LOOP_OPS)?;
            if k + 2 >= hi || self.bytes(k + 1) != [0x0B] || self.bytes(k + 2) != [0x0B] {
                return None;
            }
            (summarize_loop(&test, &body, false, self.lt, rules)?, k + 3)
        } else {
            return None;
        };
        // Re-express the closed forms over the values the locals have here.
        let mut t = l.clone();
        let mut map: HashMap<usize, usize> = HashMap::new();
        for id in 0..summary.dag.nodes.len() {
            let new = match &summary.dag.nodes[id] {
                Node::Input(k, ty) => t.local(*k, *ty),
                Node::Const(ty, v) => t.dag.intern(Node::Const(*ty, *v)),
                Node::Num(code, a) => {
                    let args = a.iter().map(|x| map[x]).collect();
                    t.dag.intern(Node::Num(*code, args))
                }
                Node::Select(a, b, c) => t.dag.intern(Node::Select(map[a], map[b], map[c])),
                Node::StackIn(_) | Node::Load(..) => return None,
            };
            map.insert(id, new);
        }
        for (k, f) in &summary.finals {
            t.cur.insert(*k, map[f]);
        }
        t.structured += 1;
        t.loops += 1;
        t.len += 1;
        Some((next, t))
    }
}

/// Approximate cycle latency for latency-aware rewrite acceptance.
/// Allows equal-size strength reductions (e.g. `mul 2 -> shl 1`, `div_u 2 -> shr_u 1`)
/// that a pure byte-length check would otherwise discard.
fn op_latency(op: &Op) -> u32 {
    match op {
        Op::Nop
        | Op::Drop
        | Op::Const(_, _)
        | Op::LocalGet(_)
        | Op::LocalSet(_)
        | Op::LocalTee(_)
        | Op::StackIn(_) => 0,
        Op::Load(_, _, _) => 4,
        Op::Select => 1,
        Op::Num(code) => match code {
            0x6D..=0x70 | 0x7F..=0x82 => 12, // i32/i64 div/rem
            0x6C | 0x7E => 3,                // i32/i64 mul
            0x67..=0x69 | 0x79..=0x7B => 2,  // i32/i64 clz/ctz/popcnt
            _ => 1,
        },
    }
}

/// Visit every window of a function body (for the `windows` command).
///
/// `op_offsets` are the byte offsets (relative to `body`) of each operator,
/// ascending; the first one is where the local declarations end.
/// `local_types` covers params then declared locals; `None` marks a local
/// that is not i32/i64. The callback gets `(byte_start, byte_end, window)`.
pub fn scan_windows(
    body: &[u8],
    op_offsets: &[usize],
    local_types: &[Option<Ty>],
    model_memory: bool,
    mut visit: impl FnMut(usize, usize, Window),
) {
    let cx = Ctx { body, offs: op_offsets, lt: local_types, mem: model_memory };
    let n = op_offsets.len();
    let mut i = 0;
    while i < n {
        let (j, l) = cx.scan(i, n, true, &[], &[]);
        if j > i {
            visit(op_offsets[i], cx.end_of(j - 1), l.finish());
            i = j;
        } else {
            i += 1;
        }
    }
}

/// Visit every window of a function body *after* it has been optimized with
/// `rules`: what is left is what the current rule set cannot improve, which
/// is exactly what rule synthesis should look at (see `learn.rs`).
pub fn optimized_windows(
    body: &[u8],
    op_offsets: &[usize],
    local_types: &[Option<Ty>],
    rules: &[Rule],
    model_memory: bool,
    mut visit: impl FnMut(&Window),
) {
    scan_windows(body, op_offsets, local_types, model_memory, |start, _, mut w| {
        if optimize_window(&mut w, rules, start as u64).is_ok() {
            visit(&w);
        }
    });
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

/// Express a value of a finished window over the locals as they are *after*
/// the window. Trapping operators are refused so that a carried fact never
/// introduces a trap.
fn rebase(w: &Window, id: usize, memo: &mut HashMap<usize, Option<Expr>>) -> Option<Expr> {
    if let Some(r) = memo.get(&id) {
        return r.clone();
    }
    let dag = &w.dag;
    let held = w.writes.iter().find(|(_, v)| *v == id).map(|(k, _)| *k);
    let r = match (&dag.nodes[id], held) {
        (Node::Const(t, v), _) => Some(Expr::Const(*t, *v)),
        (_, Some(k)) => dag.ty(id).map(|t| Expr::Local(k, t)),
        (Node::Input(k, t), _) if w.writes.iter().all(|(j, _)| j != k) => Some(Expr::Local(*k, *t)),
        (Node::Num(code, args), _) if !is_div_rem(*code) => {
            let sub: Option<Vec<Expr>> = args.iter().map(|a| rebase(w, *a, memo)).collect();
            sub.map(|s| Expr::Num(*code, s))
        }
        _ => None,
    };
    memo.insert(id, r.clone());
    r
}

struct Driver<'a, 'b> {
    cx: Ctx<'a>,
    rules: &'a [Rule],
    stats: &'b mut Stats,
    warn: &'b mut dyn FnMut(String),
    pool: TempPool,
    patches: Vec<(usize, usize, Vec<u8>)>,
    /// Op ranges that have been deleted (dead arms of folded branches).
    skip: Vec<(usize, usize)>,
    facts: Vec<Fact>,
    /// Address and value operands waiting on the stack for the op at this
    /// index, if the previous window ended right before it.
    operands: Option<(usize, Option<Expr>, Option<Expr>)>,
    loops: usize,
}

impl<'a, 'b> Driver<'a, 'b> {
    fn process(&mut self, lo: usize, hi: usize, structured: bool) {
        let mut i = lo;
        while i < hi {
            if let Some(&(_, end)) = self.skip.iter().find(|(s, e)| *s <= i && i < *e) {
                i = end;
                self.facts.clear();
                continue;
            }
            let (j, lifter) = self.cx.scan(i, hi, structured, &self.facts, self.rules);
            if j == i {
                self.barrier(i);
                i += 1;
                continue;
            }
            i = self.window(i, j, lifter.finish(), structured);
        }
    }

    /// Handle the window covering ops `[i, j)`; returns where to continue.
    fn window(&mut self, i: usize, j: usize, mut w: Window, structured: bool) -> usize {
        let cx = self.cx;
        let (start, end) = (cx.offs[i], cx.end_of(j - 1));
        let n = cx.offs.len();
        self.stats.windows += 1;
        let next = if j < n { cx.code(j) } else { 0 };
        w.cond_top = matches!(next, 0x04 | 0x0D) && !w.stack.is_empty();
        if let Err(msg) = optimize_window(&mut w, self.rules, start as u64 + 0x9E37_79B9) {
            self.stats.windows_rejected += 1;
            (self.warn)(format!("window at +{}: {}", start, msg));
            self.facts.clear();
            return j;
        }

        // A branch on a constant is not a branch.
        let mut fold = None;
        if w.cond_top {
            if let Node::Const(_, c) = w.dag.nodes[*w.stack.last().unwrap()] {
                fold = self.plan_fold(j, c as u32 != 0);
            }
        }
        let mut lowered = w.clone();
        if fold.is_some() {
            lowered.stack.pop();
        }
        self.pool.release_all();
        let saved = self.pool.clone();
        let lowered_ops = lower(&lowered, &mut self.pool);
        let bytes = lowered_ops.as_ref().map(|ops| encode_ops(ops));
        let orig_cost: u32 = (i..j)
            .filter_map(|k| decode_op(&self.cx.body[self.cx.offs[k]..], self.cx.mem))
            .map(|op| op_latency(&op))
            .sum();
        let new_cost: u32 = lowered_ops
            .as_ref()
            .map(|ops| ops.iter().map(op_latency).sum())
            .unwrap_or(u32::MAX);
        // Each new scratch local costs at most two bytes of declaration.
        let grown = 2 * (self.pool.types.len() - saved.types.len());
        let accept = match &bytes {
            Some(b) => {
                fold.is_some()
                    || w.loops > 0
                    || b.len() + grown < end - start
                    || (new_cost < orig_cost && b.len() + grown <= (end - start) + 2)
            }
            None => false,
        };
        if !accept {
            self.pool = saved;
            if w.structured > 0 && structured {
                // Converting control flow did not pay; keep the control flow
                // and optimize the straight-line pieces on their own.
                self.stats.windows -= 1;
                self.process(i, j, false);
                return j;
            }
        } else {
            self.stats.windows_rewritten += 1;
            self.stats.loops_collapsed += w.loops;
            self.loops += w.loops;
            self.patches.push((start, end, bytes.unwrap()));
        }

        // Carry what is known about memory past this window.
        let mut memo = HashMap::new();
        let mut facts: Vec<Fact> = Vec::new();
        let old = w.facts.iter().map(|f| (f.0, f.1, f.2, f.3));
        let loads = (0..w.dag.nodes.len()).filter_map(|id| match w.dag.nodes[id] {
            Node::Load(code, _, offset, a) => Some((code, offset, a, id)),
            _ => None,
        });
        for (key, offset, a, v) in old.chain(loads) {
            if let (Some(addr), Some(val)) = (rebase(&w, a, &mut memo), rebase(&w, v, &mut memo)) {
                let dup = facts.iter().any(|f| f.key == key && f.offset == offset && f.addr == addr);
                if !dup && facts.len() < MAX_FACTS {
                    facts.push(Fact { key, offset, addr, val });
                }
            }
        }
        self.facts = facts;
        let top = w.stack.len();
        self.operands = (top >= 2).then(|| {
            (j, rebase(&w, w.stack[top - 2], &mut memo), rebase(&w, w.stack[top - 1], &mut memo))
        });

        if let (true, Some((patches, skips))) = (accept, fold) {
            self.stats.branches_folded += 1;
            self.patches.extend(patches);
            self.skip.extend(skips);
            self.facts.clear();
            return j + 1;
        }
        j
    }

    /// An op that is not part of any window: what does it do to the facts?
    fn barrier(&mut self, i: usize) {
        let cx = self.cx;
        let bytes = cx.bytes(i);
        let code = bytes[0];
        let operands = self.operands.take().filter(|o| o.0 == i);
        if let Some((width, answers)) = store_info(code) {
            let (Some((_, offset)), true) = (parse_memarg(&bytes[1..]), cx.mem) else {
                self.facts.clear();
                return;
            };
            let Some((_, Some(addr), val)) = operands else {
                self.facts.clear();
                return;
            };
            // Same base address, disjoint byte ranges: provably no overlap.
            let (lo, hi) = (offset as u64, offset as u64 + width);
            self.facts.retain(|f| {
                let (flo, fhi) = (f.offset as u64, f.offset as u64 + load_width(f.key));
                f.addr == addr && (fhi <= lo || hi <= flo)
            });
            if let (Some(key), Some(val)) = (answers, val) {
                if self.facts.len() < MAX_FACTS {
                    self.facts.push(Fact { key, offset, addr, val });
                }
            }
            return;
        }
        match code {
            // A local changes: forget what was known in terms of it.
            0x21 | 0x22 => match read_uleb(&bytes[1..]) {
                Some((k, _)) => self.facts.retain(|f| !f.addr.mentions(k as u32) && !f.val.mentions(k as u32)),
                None => self.facts.clear(),
            },
            // Straight-line ops that cannot write memory: locals, globals,
            // parametric ops, loads, constants, numeric ops.
            0x01 | 0x1A..=0x1C | 0x20 | 0x23 | 0x24 | 0x28..=0x35 | 0x41..=0xC4 => {}
            _ => self.facts.clear(),
        }
    }

    /// Byte patches and deleted op ranges for `if` / `br_if` at op `j` whose
    /// condition is the constant `taken`.
    #[allow(clippy::type_complexity)]
    fn plan_fold(&self, j: usize, taken: bool) -> Option<(Vec<(usize, usize, Vec<u8>)>, Vec<(usize, usize)>)> {
        let cx = self.cx;
        let at = cx.offs[j];
        if cx.code(j) == 0x0D {
            return Some(if taken {
                (vec![(at, at + 1, vec![0x0C])], vec![]) // br_if -> br
            } else {
                (vec![(at, cx.end_of(j), vec![])], vec![])
            });
        }
        // Find the matching `else` and `end`.
        let (mut depth, mut else_at, mut end_at) = (0usize, None, None);
        for k in j + 1..cx.offs.len() {
            match cx.code(k) {
                0x02 | 0x03 | 0x04 | 0x1F => depth += 1,
                0x06 | 0x18 => return None, // legacy exception handling
                0x05 if depth == 0 => else_at = Some(k),
                0x0B if depth == 0 => {
                    end_at = Some(k);
                    break;
                }
                0x0B => depth -= 1,
                _ => {}
            }
        }
        let end_at = end_at?;
        let as_block = (at, at + 1, vec![0x02]); // keeps the label, so branches still resolve
        Some(match (taken, else_at) {
            (true, None) => (vec![as_block], vec![]),
            (true, Some(e)) => (vec![as_block, (cx.offs[e], cx.offs[end_at], vec![])], vec![(e, end_at)]),
            (false, Some(e)) => (vec![as_block, (cx.end_of(j), cx.end_of(e), vec![])], vec![(j + 1, e + 1)]),
            (false, None) => (vec![(at, cx.end_of(end_at), vec![])], vec![(j, end_at + 1)]),
        })
    }
}

/// Optimize one function body. Returns the new body if it is strictly
/// smaller or a loop was collapsed, otherwise `None` (the original bytes
/// should be kept verbatim). `model_memory` must be false unless memory 0
/// is an ordinary 32-bit memory.
pub fn optimize_body(
    body: &[u8],
    op_offsets: &[usize],
    local_types: &[Option<Ty>],
    rules: &[Rule],
    model_memory: bool,
    stats: &mut Stats,
    warn: &mut dyn FnMut(String),
) -> Option<Vec<u8>> {
    stats.functions += 1;
    stats.bytes_before += body.len();
    let first = *op_offsets.first()?;
    let mut d = Driver {
        cx: Ctx { body, offs: op_offsets, lt: local_types, mem: model_memory },
        rules,
        stats: &mut *stats,
        warn,
        pool: TempPool::new(local_types.len() as u32),
        patches: Vec::new(),
        skip: Vec::new(),
        facts: Vec::new(),
        operands: None,
        loops: 0,
    };
    d.process(0, op_offsets.len(), true);
    let Driver { pool, mut patches, loops, .. } = d;

    // A deleted arm swallows any patch that was made inside it.
    patches.sort_by_key(|p| (p.0, std::cmp::Reverse(p.1)));
    let mut out = if pool.types.is_empty() {
        body[..first].to_vec()
    } else {
        extend_local_decls(&body[..first], &pool.types)?
    };
    let mut at = first;
    for (start, end, bytes) in &patches {
        if *start < at {
            continue;
        }
        out.extend_from_slice(&body[at..*start]);
        out.extend_from_slice(bytes);
        at = *end;
    }
    out.extend_from_slice(&body[at..]);

    if !patches.is_empty() && (out.len() < body.len() || loops > 0) {
        stats.functions_changed += 1;
        stats.bytes_after += out.len();
        Some(out)
    } else {
        stats.bytes_after += body.len();
        None
    }
}

/// Render a window for the synthesis layers (Rosette / LLM CEGIS): each
/// output as an expression over the entry values of locals (`l0`, `l1`...)
/// and of the operand stack (`s0` is the top).
pub fn show_window(func: usize, start: usize, end: usize, w: &Window) -> String {
    let d = &w.dag;
    let ty = |v: usize| d.ty(v).map_or("?", |t| t.name());
    let stack: Vec<String> = w.stack.iter().map(|v| format!("({} {})", ty(*v), d.show(*v))).collect();
    let locals: Vec<String> =
        w.writes.iter().map(|(k, v)| format!("({} {} {})", k, ty(*v), d.show(*v))).collect();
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
    let mut inputs: Vec<String> = inputs.iter().map(|(i, t)| format!("(l{} {})", i, t.name())).collect();
    for k in 0..w.consumed {
        let t = d.stackin_ty[k as usize].map_or("?", |t| t.name());
        inputs.push(format!("(s{} {})", k, t));
    }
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
