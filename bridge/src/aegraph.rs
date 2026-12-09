//! Lightweight, zero-dependency acyclic e-graph (`aegraph`) with lattice
//! dataflow analysis and a V8-calibrated cost model, inspired by Cranelift's
//! `aegraph`.
//!
//! Each e-class maintains:
//! - A set of equivalent `ENode`s (acyclic by construction: no e-node in an
//!   e-class may reference its own canonical e-class).
//! - A lattice [`Fact`] recording signed integer value ranges, concrete WasmGC
//!   heap types, and non-nullness.
//!
//! Saturation rules fire automatically on insertion and during union-merge,
//! combining integer algebraic identities, constant folding, interval-guarded
//! `i31` round-trip elimination, `struct.new -> struct.get` forwarding, and
//! `ref.cast` elimination.

use std::collections::{HashMap, HashSet};

/// Minimum signed 31-bit integer (`-2^30`).
pub const I31_MIN: i64 = -(1i64 << 30);
/// Maximum signed 31-bit integer (`2^30 - 1`).
pub const I31_MAX: i64 = (1i64 << 30) - 1;

/// Identifier for an e-class in an [`AEGraph`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EId(pub u32);

/// An expression node inside an [`AEGraph`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ENode {
    Const(i64),
    Param(u32),
    Add(EId, EId),
    Sub(EId, EId),
    Mul(EId, EId),
    Shl(EId, EId),
    ShrS(EId, EId),
    ShrU(EId, EId),
    And(EId, EId),
    Or(EId, EId),
    Xor(EId, EId),
    RefI31(EId),
    I31GetS(EId),
    StructNew(u32, Vec<EId>),
    StructGet(u32, u32, EId),
    RefCast(u32, EId),
}

impl ENode {
    /// Apply `f` to every child [`EId`] of this node, returning a new node.
    fn map_children(&self, mut f: impl FnMut(EId) -> EId) -> ENode {
        match self {
            ENode::Const(c) => ENode::Const(*c),
            ENode::Param(p) => ENode::Param(*p),
            ENode::Add(a, b) => ENode::Add(f(*a), f(*b)),
            ENode::Sub(a, b) => ENode::Sub(f(*a), f(*b)),
            ENode::Mul(a, b) => ENode::Mul(f(*a), f(*b)),
            ENode::Shl(a, b) => ENode::Shl(f(*a), f(*b)),
            ENode::ShrS(a, b) => ENode::ShrS(f(*a), f(*b)),
            ENode::ShrU(a, b) => ENode::ShrU(f(*a), f(*b)),
            ENode::And(a, b) => ENode::And(f(*a), f(*b)),
            ENode::Or(a, b) => ENode::Or(f(*a), f(*b)),
            ENode::Xor(a, b) => ENode::Xor(f(*a), f(*b)),
            ENode::RefI31(x) => ENode::RefI31(f(*x)),
            ENode::I31GetS(x) => ENode::I31GetS(f(*x)),
            ENode::StructNew(ty, args) => {
                ENode::StructNew(*ty, args.iter().map(|&a| f(a)).collect())
            }
            ENode::StructGet(ty, field, x) => ENode::StructGet(*ty, *field, f(*x)),
            ENode::RefCast(ty, x) => ENode::RefCast(*ty, f(*x)),
        }
    }

    /// Visit every child [`EId`] of this node.
    fn for_each_child(&self, mut f: impl FnMut(EId)) {
        match self {
            ENode::Const(_) | ENode::Param(_) => {}
            ENode::Add(a, b)
            | ENode::Sub(a, b)
            | ENode::Mul(a, b)
            | ENode::Shl(a, b)
            | ENode::ShrS(a, b)
            | ENode::ShrU(a, b)
            | ENode::And(a, b)
            | ENode::Or(a, b)
            | ENode::Xor(a, b) => {
                f(*a);
                f(*b);
            }
            ENode::RefI31(x)
            | ENode::I31GetS(x)
            | ENode::StructGet(_, _, x)
            | ENode::RefCast(_, x) => f(*x),
            ENode::StructNew(_, args) => {
                for &a in args {
                    f(a);
                }
            }
        }
    }
}

/// Per-e-class dataflow lattice fact.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fact {
    /// Signed inclusive integer interval `[lo, hi]`, if known.
    pub range: Option<(i64, i64)>,
    /// Concrete WasmGC struct type index, if known.
    pub heap_type: Option<u32>,
    /// Whether the reference value is known to be non-null.
    pub non_null: bool,
}

impl Fact {
    /// Top element of the lattice (no information known).
    pub fn top() -> Self {
        Self::default()
    }

    /// Returns `true` if `self.range` is known and lies entirely within the
    /// signed 31-bit integer range `[-2^30, 2^30 - 1]`.
    pub fn fits_i31(&self) -> bool {
        matches!(self.range, Some((lo, hi)) if lo >= I31_MIN && hi <= I31_MAX)
    }

    /// Combine two sound facts for the *same* e-class, taking the tighter
    /// (more precise) information from both.
    pub fn meet(&self, other: &Fact) -> Fact {
        let range = match (self.range, other.range) {
            (Some((lo1, hi1)), Some((lo2, hi2))) => {
                let lo = lo1.max(lo2);
                let hi = hi1.min(hi2);
                if lo <= hi {
                    Some((lo, hi))
                } else {
                    // Preserve a valid interval if inputs were contradictory.
                    Some((lo1, hi1))
                }
            }
            (Some(r), None) | (None, Some(r)) => Some(r),
            (None, None) => None,
        };
        let heap_type = self.heap_type.or(other.heap_type);
        let non_null = self.non_null || other.non_null;
        Fact {
            range,
            heap_type,
            non_null,
        }
    }
}

/// V8-calibrated allocation / latency cost for a single [`ENode`] (excluding
/// the cost of its children).
pub fn node_cost(node: &ENode) -> u64 {
    match node {
        ENode::Const(_) | ENode::Param(_) => 0,
        ENode::Add(..)
        | ENode::Sub(..)
        | ENode::Shl(..)
        | ENode::ShrS(..)
        | ENode::ShrU(..)
        | ENode::And(..)
        | ENode::Or(..)
        | ENode::Xor(..) => 1,
        ENode::RefI31(_) | ENode::I31GetS(_) => 1,
        ENode::StructGet(..) => 2,
        ENode::Mul(..) => 3,
        ENode::RefCast(..) => 4,
        ENode::StructNew(..) => 15,
    }
}

/// Extracted minimum-cost expression tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Const(i64),
    Param(u32),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Shl(Box<Expr>, Box<Expr>),
    ShrS(Box<Expr>, Box<Expr>),
    ShrU(Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Xor(Box<Expr>, Box<Expr>),
    RefI31(Box<Expr>),
    I31GetS(Box<Expr>),
    StructNew(u32, Vec<Expr>),
    StructGet(u32, u32, Box<Expr>),
    RefCast(u32, Box<Expr>),
}

#[derive(Clone, Debug)]
struct EClass {
    nodes: Vec<ENode>,
    fact: Fact,
}

/// Acyclic e-graph with union-find canonicalization, per-e-class lattice
/// [`Fact`]s, and V8-calibrated cost extraction.
#[derive(Clone, Debug, Default)]
pub struct AEGraph {
    parent: Vec<EId>,
    classes: Vec<EClass>,
    hashcons: HashMap<ENode, EId>,
}

impl AEGraph {
    /// Create a new empty acyclic e-graph.
    pub fn new() -> Self {
        Self::default()
    }

    /// Find the canonical [`EId`] for `id` (with path compression).
    pub fn find(&mut self, id: EId) -> EId {
        let mut root = id;
        while self.parent[root.0 as usize] != root {
            root = self.parent[root.0 as usize];
        }
        let mut cur = id;
        while self.parent[cur.0 as usize] != root {
            let next = self.parent[cur.0 as usize];
            self.parent[cur.0 as usize] = root;
            cur = next;
        }
        root
    }

    /// Read-only canonical lookup without path compression.
    pub fn find_ref(&self, mut id: EId) -> EId {
        while self.parent[id.0 as usize] != id {
            id = self.parent[id.0 as usize];
        }
        id
    }

    /// Return the lattice [`Fact`] for `id`'s e-class.
    pub fn fact(&self, id: EId) -> &Fact {
        let root = self.find_ref(id);
        &self.classes[root.0 as usize].fact
    }

    /// Refine (meet) the lattice [`Fact`] of `id`'s e-class with `extra`.
    pub fn refine_fact(&mut self, id: EId, extra: Fact) {
        let root = self.find(id);
        let merged = self.classes[root.0 as usize].fact.meet(&extra);
        self.classes[root.0 as usize].fact = merged;
    }

    /// Return all e-nodes currently stored in `id`'s canonical e-class.
    pub fn nodes(&self, id: EId) -> &[ENode] {
        let root = self.find_ref(id);
        &self.classes[root.0 as usize].nodes
    }

    /// Insert an [`ENode`] into the acyclic e-graph, hash-consing it,
    /// computing its lattice [`Fact`], and applying saturation rules.
    pub fn add(&mut self, node: ENode) -> EId {
        let canon = node.map_children(|c| self.find(c));

        // 1. Check for direct rewrite to an existing e-class or simpler node.
        if let Some(rewritten) = self.try_simplify(&canon) {
            return rewritten;
        }

        // 2. Hash-cons lookup.
        if let Some(&existing) = self.hashcons.get(&canon) {
            return self.find(existing);
        }

        // 3. Allocate a new e-class with the analyzed lattice fact.
        let fact = self.analyze_node(&canon);
        let id = EId(self.classes.len() as u32);
        self.parent.push(id);
        self.classes.push(EClass {
            nodes: vec![canon.clone()],
            fact,
        });
        self.hashcons.insert(canon.clone(), id);

        // 4. Add equivalent alternative representations (e.g., `x * 2` <-> `x << 1`)
        //    so cost-based extraction can pick the cheapest form.
        self.saturate_node(id, &canon);

        self.find(id)
    }

    /// Merge two e-classes, combining their e-nodes (preserving acyclicity)
    /// and meeting their lattice [`Fact`]s.
    pub fn union(&mut self, a: EId, b: EId) -> EId {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return ra;
        }
        // Keep the smaller EId as root to preserve topological ordering.
        let (root, child) = if ra.0 < rb.0 { (ra, rb) } else { (rb, ra) };
        self.parent[child.0 as usize] = root;

        let child_fact = self.classes[child.0 as usize].fact.clone();
        let merged_fact = self.classes[root.0 as usize].fact.meet(&child_fact);
        self.classes[root.0 as usize].fact = merged_fact;

        let child_nodes = std::mem::take(&mut self.classes[child.0 as usize].nodes);
        for n in child_nodes {
            let cn = n.map_children(|c| self.find(c));
            if self.would_create_cycle(root, &cn) {
                continue;
            }
            if !self.classes[root.0 as usize].nodes.contains(&cn) {
                self.hashcons.insert(cn.clone(), root);
                self.classes[root.0 as usize].nodes.push(cn);
            }
        }
        root
    }

    /// Returns `true` if adding `node` to `target` would create a cycle in the
    /// e-graph.
    fn would_create_cycle(&self, target: EId, node: &ENode) -> bool {
        let target = self.find_ref(target);
        let mut stack = Vec::new();
        node.for_each_child(|c| stack.push(self.find_ref(c)));
        let mut visited = HashSet::new();
        while let Some(cur) = stack.pop() {
            if cur == target {
                return true;
            }
            if !visited.insert(cur) {
                continue;
            }
            for n in &self.classes[cur.0 as usize].nodes {
                n.for_each_child(|c| stack.push(self.find_ref(c)));
            }
        }
        false
    }

    /// Look up a constant value in `id`'s e-class, if any.
    fn const_val(&self, id: EId) -> Option<i64> {
        let root = self.find_ref(id);
        for n in &self.classes[root.0 as usize].nodes {
            if let ENode::Const(c) = n {
                return Some(*c);
            }
        }
        None
    }

    /// Compute a sound lattice [`Fact`] for `node` from its children's facts.
    fn analyze_node(&self, node: &ENode) -> Fact {
        match node {
            ENode::Const(c) => Fact {
                range: Some((*c, *c)),
                heap_type: None,
                non_null: false,
            },
            ENode::Param(_) => Fact::top(),
            ENode::Add(a, b) => {
                let range = match (self.fact(*a).range, self.fact(*b).range) {
                    (Some((l1, h1)), Some((l2, h2))) => {
                        match (l1.checked_add(l2), h1.checked_add(h2)) {
                            (Some(lo), Some(hi)) => Some((lo, hi)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::Sub(a, b) => {
                let range = match (self.fact(*a).range, self.fact(*b).range) {
                    (Some((l1, h1)), Some((l2, h2))) => {
                        match (l1.checked_sub(h2), h1.checked_sub(l2)) {
                            (Some(lo), Some(hi)) => Some((lo, hi)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::Mul(a, b) => {
                let range = match (self.fact(*a).range, self.fact(*b).range) {
                    (Some((l1, h1)), Some((l2, h2))) => {
                        let corners = [
                            l1.checked_mul(l2),
                            l1.checked_mul(h2),
                            h1.checked_mul(l2),
                            h1.checked_mul(h2),
                        ];
                        if corners.iter().all(|c| c.is_some()) {
                            let lo = corners.iter().map(|c| c.unwrap()).min().unwrap();
                            let hi = corners.iter().map(|c| c.unwrap()).max().unwrap();
                            Some((lo, hi))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::Shl(a, b) => {
                let range = match (self.fact(*a).range, self.const_val(*b)) {
                    (Some((lo, hi)), Some(s)) if (0..64).contains(&s) => {
                        let factor = 1i64.checked_shl(s as u32);
                        match factor.and_then(|f| Some((lo.checked_mul(f)?, hi.checked_mul(f)?))) {
                            Some((nlo, nhi)) if nlo <= nhi => Some((nlo, nhi)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::ShrS(a, b) => {
                let range = match (self.fact(*a).range, self.const_val(*b)) {
                    (Some((lo, hi)), Some(s)) if (0..64).contains(&s) => Some((lo >> s, hi >> s)),
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::ShrU(a, b) => {
                let range = match (self.fact(*a).range, self.const_val(*b)) {
                    (Some((lo, hi)), Some(s)) if (0..64).contains(&s) && lo >= 0 => {
                        Some((((lo as u64) >> s) as i64, ((hi as u64) >> s) as i64))
                    }
                    (_, Some(s)) if (1..64).contains(&s) => Some((0, (u64::MAX >> s) as i64)),
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::And(a, b) => {
                let range = match (self.const_val(*a), self.const_val(*b)) {
                    (Some(ca), Some(cb)) => Some((ca & cb, ca & cb)),
                    (Some(mask), None) | (None, Some(mask)) if mask >= 0 => Some((0, mask)),
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::Or(a, b) => {
                let range = match (self.const_val(*a), self.const_val(*b)) {
                    (Some(ca), Some(cb)) => Some((ca | cb, ca | cb)),
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::Xor(a, b) => {
                let range = match (self.const_val(*a), self.const_val(*b)) {
                    (Some(ca), Some(cb)) => Some((ca ^ cb, ca ^ cb)),
                    _ => None,
                };
                Fact {
                    range,
                    ..Fact::top()
                }
            }
            ENode::RefI31(_) => Fact {
                range: None,
                heap_type: None,
                non_null: true,
            },
            ENode::I31GetS(_) => Fact {
                range: Some((I31_MIN, I31_MAX)),
                heap_type: None,
                non_null: false,
            },
            ENode::StructNew(ty, _) => Fact {
                range: None,
                heap_type: Some(*ty),
                non_null: true,
            },
            ENode::StructGet(_, _, _) => Fact::top(),
            ENode::RefCast(ty, x) => Fact {
                range: None,
                heap_type: Some(*ty),
                non_null: self.fact(*x).non_null,
            },
        }
    }

    /// Try to immediately simplify `node` to an existing e-class or constant.
    fn try_simplify(&mut self, node: &ENode) -> Option<EId> {
        match *node {
            // --- Integer algebraic identities & constant folding ---
            ENode::Add(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(self.add(ENode::Const(ca.wrapping_add(cb))));
                }
                if self.const_val(b) == Some(0) {
                    return Some(a);
                }
                if self.const_val(a) == Some(0) {
                    return Some(b);
                }
            }
            ENode::Sub(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(self.add(ENode::Const(ca.wrapping_sub(cb))));
                }
                if self.const_val(b) == Some(0) {
                    return Some(a);
                }
                if a == b {
                    return Some(self.add(ENode::Const(0)));
                }
            }
            ENode::Mul(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(self.add(ENode::Const(ca.wrapping_mul(cb))));
                }
                if self.const_val(b) == Some(0) || self.const_val(a) == Some(0) {
                    return Some(self.add(ENode::Const(0)));
                }
                if self.const_val(b) == Some(1) {
                    return Some(a);
                }
                if self.const_val(a) == Some(1) {
                    return Some(b);
                }
            }
            ENode::Shl(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(self.add(ENode::Const(ca.wrapping_shl(cb as u32))));
                }
                if self.const_val(b) == Some(0) {
                    return Some(a);
                }
            }
            ENode::ShrS(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(self.add(ENode::Const(ca.wrapping_shr(cb as u32))));
                }
                if self.const_val(b) == Some(0) {
                    return Some(a);
                }
            }
            ENode::ShrU(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(
                        self.add(ENode::Const((ca as u64).wrapping_shr(cb as u32) as i64)),
                    );
                }
                if self.const_val(b) == Some(0) {
                    return Some(a);
                }
            }
            ENode::And(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(self.add(ENode::Const(ca & cb)));
                }
                if self.const_val(a) == Some(0) || self.const_val(b) == Some(0) {
                    return Some(self.add(ENode::Const(0)));
                }
                if a == b {
                    return Some(a);
                }
            }
            ENode::Or(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(self.add(ENode::Const(ca | cb)));
                }
                if self.const_val(b) == Some(0) {
                    return Some(a);
                }
                if self.const_val(a) == Some(0) {
                    return Some(b);
                }
                if a == b {
                    return Some(a);
                }
            }
            ENode::Xor(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_val(a), self.const_val(b)) {
                    return Some(self.add(ENode::Const(ca ^ cb)));
                }
                if a == b {
                    return Some(self.add(ENode::Const(0)));
                }
                if self.const_val(b) == Some(0) {
                    return Some(a);
                }
                if self.const_val(a) == Some(0) {
                    return Some(b);
                }
            }

            // --- WasmGC rules ---
            // `StructGet(t, f, StructNew(t, args)) -> args[f]`
            ENode::StructGet(ty, field, obj) => {
                let root = self.find(obj);
                let forwarded = self.classes[root.0 as usize].nodes.iter().find_map(|n| {
                    if let ENode::StructNew(new_ty, args) = n {
                        if *new_ty == ty {
                            return args.get(field as usize).copied();
                        }
                    }
                    None
                });
                if let Some(arg) = forwarded {
                    return Some(self.find(arg));
                }
            }

            // `RefCast(t, x) -> x` when `x.heap_type == Some(t)`
            ENode::RefCast(ty, x) => {
                if self.fact(x).heap_type == Some(ty) {
                    return Some(self.find(x));
                }
            }

            // `I31GetS(RefI31(x)) -> x` when `x.range` fits in signed 31-bit
            ENode::I31GetS(r) => {
                let root = self.find(r);
                let inner = self.classes[root.0 as usize].nodes.iter().find_map(|n| {
                    if let ENode::RefI31(x) = n {
                        Some(*x)
                    } else {
                        None
                    }
                });
                if let Some(x) = inner {
                    let x = self.find(x);
                    if self.fact(x).fits_i31() {
                        return Some(x);
                    }
                    // Even if `x` is an out-of-range constant, we can still fold
                    // `i31.get_s(ref.i31(c))` to its 31-bit sign-extended value.
                    if let Some(c) = self.const_val(x) {
                        let se = ((c << 33) >> 33) as i64;
                        return Some(self.add(ENode::Const(se)));
                    }
                }
            }

            // `RefI31(I31GetS(x)) -> x`
            ENode::RefI31(v) => {
                let root = self.find(v);
                let inner = self.classes[root.0 as usize].nodes.iter().find_map(|n| {
                    if let ENode::I31GetS(x) = n {
                        Some(*x)
                    } else {
                        None
                    }
                });
                if let Some(x) = inner {
                    return Some(self.find(x));
                }
            }

            ENode::Const(_) | ENode::Param(_) | ENode::StructNew(_, _) => {}
        }
        None
    }

    /// Add equivalent alternative e-nodes to `id`'s e-class (keeping both
    /// representations in the e-class so cost-based extraction picks the best).
    fn saturate_node(&mut self, id: EId, node: &ENode) {
        if let ENode::Mul(a, b) = *node {
            // `x * 2 -> x << 1` (and generally `x * 2^k -> x << k` for k in 1..63).
            if let Some(c) = self.const_val(b) {
                if c > 1 && (c as u64).is_power_of_two() {
                    let shift = self.add(ENode::Const(c.trailing_zeros() as i64));
                    let shl = self.add(ENode::Shl(a, shift));
                    self.union(id, shl);
                }
            } else if let Some(c) = self.const_val(a) {
                if c > 1 && (c as u64).is_power_of_two() {
                    let shift = self.add(ENode::Const(c.trailing_zeros() as i64));
                    let shl = self.add(ENode::Shl(b, shift));
                    self.union(id, shl);
                }
            }
        }
    }

    /// Extract the lowest-cost [`Expr`] for `id` under [`node_cost`], along
    /// with its total cost.
    pub fn extract(&self, id: EId) -> (Expr, u64) {
        let mut memo: HashMap<EId, (u64, ENode)> = HashMap::new();
        let mut visiting: HashSet<EId> = HashSet::new();
        let root = self.find_ref(id);
        let cost = self.best_cost(root, &mut memo, &mut visiting);
        let expr = self.build_expr(root, &memo);
        (expr, cost)
    }

    fn best_cost(
        &self,
        id: EId,
        memo: &mut HashMap<EId, (u64, ENode)>,
        visiting: &mut HashSet<EId>,
    ) -> u64 {
        let root = self.find_ref(id);
        if let Some((c, _)) = memo.get(&root) {
            return *c;
        }
        if !visiting.insert(root) {
            return u64::MAX / 4;
        }

        let mut best: Option<(u64, ENode)> = None;
        for node in &self.classes[root.0 as usize].nodes {
            let mut total = node_cost(node);
            let mut overflow = false;
            node.for_each_child(|c| {
                let cc = self.best_cost(c, memo, visiting);
                if cc >= u64::MAX / 4 {
                    overflow = true;
                } else {
                    total = total.saturating_add(cc);
                }
            });
            if overflow {
                continue;
            }
            if best.as_ref().map_or(true, |(bc, _)| total < *bc) {
                best = Some((total, node.clone()));
            }
        }
        visiting.remove(&root);

        let chosen = best.expect("e-class must contain at least one acyclic node");
        let cost = chosen.0;
        memo.insert(root, chosen);
        cost
    }

    fn build_expr(&self, id: EId, memo: &HashMap<EId, (u64, ENode)>) -> Expr {
        let root = self.find_ref(id);
        let (_, node) = &memo[&root];
        match node {
            ENode::Const(c) => Expr::Const(*c),
            ENode::Param(p) => Expr::Param(*p),
            ENode::Add(a, b) => Expr::Add(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::Sub(a, b) => Expr::Sub(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::Mul(a, b) => Expr::Mul(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::Shl(a, b) => Expr::Shl(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::ShrS(a, b) => Expr::ShrS(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::ShrU(a, b) => Expr::ShrU(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::And(a, b) => Expr::And(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::Or(a, b) => Expr::Or(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::Xor(a, b) => Expr::Xor(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::RefI31(x) => Expr::RefI31(Box::new(self.build_expr(*x, memo))),
            ENode::I31GetS(x) => Expr::I31GetS(Box::new(self.build_expr(*x, memo))),
            ENode::StructNew(ty, args) => Expr::StructNew(
                *ty,
                args.iter().map(|a| self.build_expr(*a, memo)).collect(),
            ),
            ENode::StructGet(ty, field, x) => {
                Expr::StructGet(*ty, *field, Box::new(self.build_expr(*x, memo)))
            }
            ENode::RefCast(ty, x) => Expr::RefCast(*ty, Box::new(self.build_expr(*x, memo))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn algebraic_identities_and_constant_folding() {
        let mut g = AEGraph::new();
        let x = g.add(ENode::Param(0));
        let zero = g.add(ENode::Const(0));
        let one = g.add(ENode::Const(1));
        let two = g.add(ENode::Const(2));

        // x + 0 -> x
        let add0 = g.add(ENode::Add(x, zero));
        assert_eq!(g.extract(add0), (Expr::Param(0), 0));

        // x * 1 -> x
        let mul1 = g.add(ENode::Mul(x, one));
        assert_eq!(g.extract(mul1), (Expr::Param(0), 0));

        // x * 2 -> x << 1 (cost 1 instead of 3)
        let mul2 = g.add(ENode::Mul(x, two));
        assert_eq!(
            g.extract(mul2),
            (
                Expr::Shl(Box::new(Expr::Param(0)), Box::new(Expr::Const(1))),
                1
            )
        );

        // x ^ x -> 0
        let xor_self = g.add(ENode::Xor(x, x));
        assert_eq!(g.extract(xor_self), (Expr::Const(0), 0));

        // Constant folding: (10 + 32) * 2 -> 84
        let c10 = g.add(ENode::Const(10));
        let c32 = g.add(ENode::Const(32));
        let sum = g.add(ENode::Add(c10, c32));
        let prod = g.add(ENode::Mul(sum, two));
        assert_eq!(g.extract(prod), (Expr::Const(84), 0));
    }

    #[test]
    fn i31_roundtrip_guarded_by_interval() {
        let mut g = AEGraph::new();

        // 1. Masked parameter `p & 0xFF` has range [0, 255] which fits in i31.
        let p = g.add(ENode::Param(0));
        let mask = g.add(ENode::Const(0xFF));
        let masked = g.add(ENode::And(p, mask));
        assert!(g.fact(masked).fits_i31());
        let tagged = g.add(ENode::RefI31(masked));
        let untagged = g.add(ENode::I31GetS(tagged));
        assert_eq!(
            g.extract(untagged),
            (
                Expr::And(Box::new(Expr::Param(0)), Box::new(Expr::Const(0xFF))),
                1
            )
        );

        // 2. Unbounded parameter `Param(1)` must NOT eliminate `I31GetS(RefI31(p1))`.
        let p1 = g.add(ENode::Param(1));
        assert!(!g.fact(p1).fits_i31());
        let tagged_p1 = g.add(ENode::RefI31(p1));
        let untagged_p1 = g.add(ENode::I31GetS(tagged_p1));
        assert_eq!(
            g.extract(untagged_p1),
            (
                Expr::I31GetS(Box::new(Expr::RefI31(Box::new(Expr::Param(1))))),
                2
            )
        );
        // The result of `I31GetS` itself has range [I31_MIN, I31_MAX].
        assert_eq!(g.fact(untagged_p1).range, Some((I31_MIN, I31_MAX)));

        // 3. `RefI31(I31GetS(x)) -> x` always holds.
        let r = g.add(ENode::Param(2));
        let unboxed = g.add(ENode::I31GetS(r));
        let reboxed = g.add(ENode::RefI31(unboxed));
        assert_eq!(g.extract(reboxed), (Expr::Param(2), 0));

        // 4. Out-of-range constant folds with 31-bit sign extension rather than
        //    blindly returning the original 64-bit constant.
        let big = g.add(ENode::Const(1i64 << 30));
        assert!(!g.fact(big).fits_i31());
        let big_tagged = g.add(ENode::RefI31(big));
        let big_untagged = g.add(ENode::I31GetS(big_tagged));
        assert_eq!(g.extract(big_untagged), (Expr::Const(I31_MIN), 0));
    }

    #[test]
    fn struct_new_to_struct_get_forwarding() {
        let mut g = AEGraph::new();
        let a = g.add(ENode::Param(0));
        let b = g.add(ENode::Param(1));

        // Pair struct (type 7) with fields [a, b].
        let pair = g.add(ENode::StructNew(7, vec![a, b]));
        assert_eq!(g.fact(pair).heap_type, Some(7));
        assert!(g.fact(pair).non_null);

        // struct.get 7 0 (struct.new 7 [a, b]) -> a (cost 0 vs 17)
        let f0 = g.add(ENode::StructGet(7, 0, pair));
        let f1 = g.add(ENode::StructGet(7, 1, pair));
        assert_eq!(g.extract(f0), (Expr::Param(0), 0));
        assert_eq!(g.extract(f1), (Expr::Param(1), 0));

        // Mismatched type index must NOT forward.
        let wrong = g.add(ENode::StructGet(8, 0, pair));
        assert_eq!(
            g.extract(wrong),
            (
                Expr::StructGet(
                    8,
                    0,
                    Box::new(Expr::StructNew(7, vec![Expr::Param(0), Expr::Param(1)]))
                ),
                17
            )
        );
    }

    #[test]
    fn ref_cast_elimination() {
        let mut g = AEGraph::new();
        let a = g.add(ENode::Param(0));
        let obj = g.add(ENode::StructNew(3, vec![a]));

        // Redundant cast to concrete type 3 is eliminated.
        let cast_ok = g.add(ENode::RefCast(3, obj));
        assert_eq!(g.find(cast_ok), g.find(obj));

        // Cast to a different type 4 is preserved (cost 15 + 4 = 19).
        let cast_other = g.add(ENode::RefCast(4, obj));
        assert_eq!(
            g.extract(cast_other),
            (
                Expr::RefCast(4, Box::new(Expr::StructNew(3, vec![Expr::Param(0)]))),
                19
            )
        );

        // Parameter with refined heap_type fact also eliminates redundant cast.
        let p = g.add(ENode::Param(1));
        g.refine_fact(
            p,
            Fact {
                range: None,
                heap_type: Some(5),
                non_null: true,
            },
        );
        let cast_p = g.add(ENode::RefCast(5, p));
        assert_eq!(g.extract(cast_p), (Expr::Param(1), 0));
    }

    #[test]
    fn combined_wasmgc_and_arithmetic_pipeline() {
        let mut g = AEGraph::new();
        let x = g.add(ENode::Param(0));
        let mask = g.add(ENode::Const(0x3FFF));
        let small = g.add(ENode::And(x, mask));
        let tagged = g.add(ENode::RefI31(small));
        let boxed = g.add(ENode::StructNew(1, vec![tagged]));
        let casted = g.add(ENode::RefCast(1, boxed));
        let loaded = g.add(ENode::StructGet(1, 0, casted));
        let unboxed = g.add(ENode::I31GetS(loaded));
        let two = g.add(ENode::Const(2));
        let zero = g.add(ENode::Const(0));
        let doubled = g.add(ENode::Mul(unboxed, two));
        let final_val = g.add(ENode::Add(doubled, zero));

        // Entire StructNew(15) + RefCast(4) + StructGet(2) + RefI31(1) +
        // I31GetS(1) + Mul(3) + Add(1) collapses to `(Param(0) & 0x3FFF) << 1`
        // with total cost 2!
        assert_eq!(
            g.extract(final_val),
            (
                Expr::Shl(
                    Box::new(Expr::And(
                        Box::new(Expr::Param(0)),
                        Box::new(Expr::Const(0x3FFF)),
                    )),
                    Box::new(Expr::Const(1)),
                ),
                2
            )
        );
    }
}
