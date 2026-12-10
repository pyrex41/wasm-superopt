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
    RefTest { val: EId, ty: u32 },
    RefEq(EId, EId),
    ArrayGet { arr: EId, idx: EId, ty: u32 },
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
            ENode::RefTest { val, ty } => ENode::RefTest { val: f(*val), ty: *ty },
            ENode::RefEq(a, b) => ENode::RefEq(f(*a), f(*b)),
            ENode::ArrayGet { arr, idx, ty } => ENode::ArrayGet {
                arr: f(*arr),
                idx: f(*idx),
                ty: *ty,
            },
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
            | ENode::Xor(a, b)
            | ENode::RefEq(a, b) => {
                f(*a);
                f(*b);
            }
            ENode::ArrayGet { arr, idx, .. } => {
                f(*arr);
                f(*idx);
            }
            ENode::RefI31(x)
            | ENode::I31GetS(x)
            | ENode::StructGet(_, _, x)
            | ENode::RefCast(_, x)
            | ENode::RefTest { val: x, .. } => f(*x),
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
        ENode::RefI31(_) | ENode::I31GetS(_) | ENode::RefEq(..) => 1,
        ENode::StructGet(..) | ENode::RefTest { .. } => 2,
        ENode::Mul(..) | ENode::ArrayGet { .. } => 3,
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
    RefTest { val: Box<Expr>, ty: u32 },
    RefEq(Box<Expr>, Box<Expr>),
    ArrayGet { arr: Box<Expr>, idx: Box<Expr>, ty: u32 },
}

#[derive(Clone, Debug)]
struct EClass {
    nodes: Vec<ENode>,
    fact: Fact,
}

#[derive(Clone, Debug, Default)]
struct ScopeFrame {
    /// Previous `Fact` for any `EId` refined in this scope (first change recorded).
    saved_facts: HashMap<EId, Fact>,
    /// Immutable `struct.get` cache keys added in this scope: `(ty, field, canonical_val)`.
    added_struct_gets: Vec<(u32, u32, EId)>,
    /// Snapshot of `array_gets` cache before entering this scope.
    saved_array_gets: HashMap<(u32, EId, EId), EId>,
}

/// Acyclic e-graph with union-find canonicalization, dominator-scoped lattice
/// [`Fact`]s, immutable `struct.get` CSE, alias-aware `array.get` forwarding,
/// and V8-calibrated cost extraction.
#[derive(Clone, Debug, Default)]
pub struct AEGraph {
    parent: Vec<EId>,
    classes: Vec<EClass>,
    hashcons: HashMap<ENode, EId>,
    /// Dominator-scoped cache for immutable `struct.get`: `(ty, field, canonical_val) -> EId`.
    immutable_struct_gets: HashMap<(u32, u32, EId), EId>,
    /// Straight-line cache for `array.get`: `(ty, canonical_arr, canonical_idx) -> EId`.
    array_gets: HashMap<(u32, EId, EId), EId>,
    /// Stack of dominator scopes for `If`/`Block`/`Loop`/`End`.
    scope_stack: Vec<ScopeFrame>,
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

    /// Push a new dominator scope (e.g. on entering `If`, `Block`, or `Loop`).
    /// Fact refinements and immutable `struct.get` CSE entries added inside
    /// this scope are reverted when [`pop_scope`](Self::pop_scope) is called.
    pub fn push_scope(&mut self) {
        self.scope_stack.push(ScopeFrame {
            saved_facts: HashMap::new(),
            added_struct_gets: Vec::new(),
            saved_array_gets: self.array_gets.clone(),
        });
    }

    /// Pop the current dominator scope (e.g. on `Else` or `End`), restoring
    /// lattice facts and scoped CSE entries so inner-branch facts never leak out.
    pub fn pop_scope(&mut self) {
        if let Some(frame) = self.scope_stack.pop() {
            for (eid, old_fact) in frame.saved_facts {
                let root = self.find(eid);
                self.classes[root.0 as usize].fact = old_fact;
            }
            for key in frame.added_struct_gets {
                self.immutable_struct_gets.remove(&key);
            }
            self.array_gets = frame.saved_array_gets;
        }
    }

    /// Refine (meet) the lattice [`Fact`] of `id`'s e-class with `extra`.
    /// When inside a pushed scope, the previous fact is saved for rollback on
    /// [`pop_scope`](Self::pop_scope).
    pub fn refine_fact(&mut self, id: EId, extra: Fact) {
        let root = self.find(id);
        if let Some(frame) = self.scope_stack.last_mut() {
            frame
                .saved_facts
                .entry(root)
                .or_insert_with(|| self.classes[root.0 as usize].fact.clone());
        }
        let merged = self.classes[root.0 as usize].fact.meet(&extra);
        self.classes[root.0 as usize].fact = merged;
    }

    /// If `cond` represents `RefTest { val, ty }`, refine `val`'s lattice fact
    /// in the current scope to have `heap_type = Some(ty)` and `non_null`.
    pub fn refine_from_ref_test(&mut self, cond: EId, non_null: bool) {
        let root = self.find(cond);
        let target = self.classes[root.0 as usize].nodes.iter().find_map(|n| {
            if let ENode::RefTest { val, ty } = *n {
                Some((val, ty))
            } else {
                None
            }
        });
        if let Some((val, ty)) = target {
            self.refine_fact(
                val,
                Fact {
                    range: None,
                    heap_type: Some(ty),
                    non_null,
                },
            );
        }
    }

    /// Insert an immutable `struct.get` with dominator-scoped CSE and
    /// `StructNew -> StructGet` forwarding.
    pub fn add_immutable_struct_get(&mut self, ty: u32, field: u32, val: EId) -> EId {
        let val = self.find(val);
        let key = (ty, field, val);
        if let Some(&existing) = self.immutable_struct_gets.get(&key) {
            return self.find(existing);
        }
        let id = self.add(ENode::StructGet(ty, field, val));
        self.immutable_struct_gets.insert(key, id);
        if let Some(frame) = self.scope_stack.last_mut() {
            frame.added_struct_gets.push(key);
        }
        id
    }

    /// Insert an `array.get` with straight-line alias-aware forwarding.
    /// Does not permanently hash-cons into `self.hashcons` so that
    /// [`invalidate_arrays`](Self::invalidate_arrays) cleanly invalidates it.
    pub fn add_array_get(&mut self, ty: u32, arr: EId, idx: EId) -> EId {
        let arr = self.find(arr);
        let idx = self.find(idx);
        let key = (ty, arr, idx);
        if let Some(&existing) = self.array_gets.get(&key) {
            return self.find(existing);
        }
        let canon = ENode::ArrayGet { arr, idx, ty };
        let fact = self.analyze_node(&canon);
        let id = EId(self.classes.len() as u32);
        self.parent.push(id);
        self.classes.push(EClass {
            nodes: vec![canon],
            fact,
        });
        self.array_gets.insert(key, id);
        id
    }

    /// Invalidate all cached `array.get` entries (e.g. on `array.set`, `call`,
    /// `call_indirect`, `call_ref`, `return_call`, `return_call_ref`).
    pub fn invalidate_arrays(&mut self) {
        self.array_gets.clear();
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
            ENode::RefTest { .. } | ENode::RefEq(_, _) => Fact {
                range: Some((0, 1)),
                heap_type: None,
                non_null: false,
            },
            ENode::ArrayGet { .. } => Fact::top(),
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

            // `RefTest { val, ty } -> 1` when `val` is already known non-null `ty`.
            ENode::RefTest { val, ty } => {
                let f = self.fact(val);
                if f.heap_type == Some(ty) && f.non_null {
                    return Some(self.add(ENode::Const(1)));
                }
            }

            // `RefEq(a, a) -> 1`
            ENode::RefEq(a, b) => {
                if a == b {
                    return Some(self.add(ENode::Const(1)));
                }
            }

            ENode::Const(_)
            | ENode::Param(_)
            | ENode::StructNew(_, _)
            | ENode::ArrayGet { .. } => {}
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
            ENode::RefTest { val, ty } => Expr::RefTest {
                val: Box::new(self.build_expr(*val, memo)),
                ty: *ty,
            },
            ENode::RefEq(a, b) => Expr::RefEq(
                Box::new(self.build_expr(*a, memo)),
                Box::new(self.build_expr(*b, memo)),
            ),
            ENode::ArrayGet { arr, idx, ty } => Expr::ArrayGet {
                arr: Box::new(self.build_expr(*arr, memo)),
                idx: Box::new(self.build_expr(*idx, memo)),
                ty: *ty,
            },
        }
    }
}

/// WasmGC type metadata extracted from a module's Type section.
#[derive(Clone, Debug, Default)]
pub struct GcTypeInfo {
    /// `struct_type_index -> Vec<bool>` where `true` means the field is immutable.
    pub struct_field_immutable: HashMap<u32, Vec<bool>>,
    /// `struct_type_index -> field count`.
    pub struct_arity: HashMap<u32, usize>,
}

impl GcTypeInfo {
    /// Returns `true` if `(struct_type_index, field_index)` is known to be an
    /// immutable struct field.
    pub fn is_field_immutable(&self, struct_type_index: u32, field_index: u32) -> bool {
        self.struct_field_immutable
            .get(&struct_type_index)
            .and_then(|fields| fields.get(field_index as usize))
            .copied()
            .unwrap_or(false)
    }
}

/// Statistics from the flow-sensitive WasmGC `AEGraph` bytecode pass.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AegraphGcStats {
    pub rewrites: usize,
    pub bytes_saved: usize,
    pub struct_get_cse: usize,
    pub array_get_forwarded: usize,
    pub i31_roundtrips: usize,
    pub ref_casts_eliminated: usize,
    pub structs_scalar_replaced: usize,
}

fn encode_u32_leb(mut val: u32, out: &mut Vec<u8>) {
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if val == 0 {
            break;
        }
    }
}

fn encode_local_get(local_idx: u32) -> Vec<u8> {
    let mut out = Vec::with_capacity(6);
    out.push(0x20); // local.get
    encode_u32_leb(local_idx, &mut out);
    out
}

fn find_local_holding(g: &mut AEGraph, locals: &HashMap<u32, EId>, target: EId) -> Option<u32> {
    let target = g.find(target);
    let mut best: Option<u32> = None;
    for (&loc, &eid) in locals {
        if g.find(eid) == target {
            best = Some(best.map_or(loc, |b| b.min(loc)));
        }
    }
    best
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CtrlKind {
    Block,
    Loop,
    If,
}

struct CtrlFrame {
    kind: CtrlKind,
    entry_locals: HashMap<u32, EId>,
    modified_locals: HashSet<u32>,
    mutated_arrays: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FieldSource {
    Local(u32),
    ConstBytes(usize, usize),
    Other,
}

#[derive(Clone, Copy, Debug)]
struct EscapeSymVal {
    alloc: Option<usize>,
    source: FieldSource,
    push_op: usize,
}

#[derive(Clone, Debug)]
struct StructGetUse {
    op_idx: usize,
    field_idx: u32,
    ref_push_op: usize,
}

#[derive(Clone, Debug)]
struct DropUse {
    op_idx: usize,
    ref_push_op: usize,
}

#[derive(Clone, Debug)]
struct StructAllocInfo {
    alloc_op: usize,
    type_idx: u32,
    arity: usize,
    /// True if the `arity` instructions immediately preceding `alloc_op` are pure
    /// value-pushing instructions (`LocalGet`, `I32Const`, `I64Const`).
    pure_preceding_fields: bool,
    field_sources: Vec<FieldSource>,
    escaped: bool,
    contained_allocs: Vec<usize>,
    struct_gets: Vec<StructGetUse>,
    drops: Vec<DropUse>,
    /// If `alloc_op + 1` is `local.set $L` consuming this allocation.
    bound_local_set: Option<(usize, u32)>,
    /// True if any non-escaping use other than `struct.get`/`drop`/`bound_local_set`
    /// (e.g. `ref.cast`, `ref.test`, `local.tee`, another `local.set`, or outer `struct.new`)
    /// references this allocation.
    has_other_use: bool,
}

struct EscapeCtrlFrame {
    kind: CtrlKind,
    entry_locals: HashMap<u32, EscapeSymVal>,
    modified_locals: HashSet<u32>,
}

/// Intra-procedural escape analysis and scalar replacement of short-lived
/// non-escaping `struct.new $T` allocations.
///
/// An allocation is marked **non-escaping** only if all of its uses are
/// `struct.get`, `ref.cast`, `ref.test`, `local.set`/`local.tee` (transitively),
/// or `drop` — and NEVER `return`, function-end return, `call`, `call_indirect`,
/// `call_ref`, `return_call`, `return_call_ref`, `array.set`, `struct.set`,
/// `global.set`, `ref.eq`, branch values, unknown instructions, or a field of
/// an escaping `struct.new`.
fn scalar_replace_non_escaping_structs(
    body: &[u8],
    gc_types: &GcTypeInfo,
) -> Result<(Vec<u8>, usize), String> {
    use wasmparser::{BinaryReader, FunctionBody, Operator};

    let fb = FunctionBody::new(BinaryReader::new(body, 0));
    let mut r = fb.get_operators_reader().map_err(|e| e.to_string())?;
    let code_start = r.original_position();

    let mut ops: Vec<(usize, usize, Operator<'_>)> = Vec::new();
    while !r.eof() {
        let s = r.original_position();
        let op = r.read().map_err(|e| e.to_string())?;
        let e = r.original_position();
        ops.push((s, e, op));
    }

    let mut allocs: Vec<StructAllocInfo> = Vec::new();
    let mut stack: Vec<EscapeSymVal> = Vec::new();
    let mut locals: HashMap<u32, EscapeSymVal> = HashMap::new();
    let mut local_may_hold_alloc: HashMap<u32, HashSet<usize>> = HashMap::new();
    let mut local_writes: HashMap<u32, Vec<usize>> = HashMap::new();
    let mut loop_modified_locals: HashSet<u32> = HashSet::new();
    let mut ctrl_stack: Vec<EscapeCtrlFrame> = Vec::new();

    let mark_stack_escaped = |stack: &[EscapeSymVal], allocs: &mut [StructAllocInfo]| {
        for v in stack {
            if let Some(aid) = v.alloc {
                allocs[aid].escaped = true;
            }
        }
    };

    for i in 0..ops.len() {
        let (s, e, ref op) = ops[i];
        match op {
            Operator::Block { .. } => {
                ctrl_stack.push(EscapeCtrlFrame {
                    kind: CtrlKind::Block,
                    entry_locals: locals.clone(),
                    modified_locals: HashSet::new(),
                });
            }
            Operator::Loop { .. } => {
                ctrl_stack.push(EscapeCtrlFrame {
                    kind: CtrlKind::Loop,
                    entry_locals: locals.clone(),
                    modified_locals: HashSet::new(),
                });
                locals.clear();
            }
            Operator::If { .. } => {
                if let Some(cond) = stack.pop() {
                    if let Some(aid) = cond.alloc {
                        allocs[aid].escaped = true;
                    }
                }
                ctrl_stack.push(EscapeCtrlFrame {
                    kind: CtrlKind::If,
                    entry_locals: locals.clone(),
                    modified_locals: HashSet::new(),
                });
            }
            Operator::Else => {
                if let Some(frame) = ctrl_stack.last() {
                    locals = frame.entry_locals.clone();
                }
            }
            Operator::End => {
                if let Some(frame) = ctrl_stack.pop() {
                    locals = frame.entry_locals;
                    for loc in &frame.modified_locals {
                        locals.remove(loc);
                        if frame.kind == CtrlKind::Loop {
                            loop_modified_locals.insert(*loc);
                        }
                    }
                    if let Some(parent) = ctrl_stack.last_mut() {
                        parent.modified_locals.extend(frame.modified_locals);
                    }
                } else {
                    // Function-end implicit return: any allocation left on stack escapes.
                    mark_stack_escaped(&stack, &mut allocs);
                }
            }
            Operator::Return
            | Operator::Br { .. }
            | Operator::BrIf { .. }
            | Operator::BrTable { .. }
            | Operator::Throw { .. }
            | Operator::Unreachable => {
                mark_stack_escaped(&stack, &mut allocs);
                stack.clear();
            }
            Operator::Call { .. }
            | Operator::CallIndirect { .. }
            | Operator::CallRef { .. }
            | Operator::ReturnCall { .. }
            | Operator::ReturnCallRef { .. } => {
                mark_stack_escaped(&stack, &mut allocs);
                stack.clear();
            }
            Operator::I32Const { .. } | Operator::I64Const { .. } => {
                stack.push(EscapeSymVal {
                    alloc: None,
                    source: FieldSource::ConstBytes(s, e),
                    push_op: i,
                });
            }
            Operator::LocalGet { local_index } => {
                if let Some(&val) = locals.get(local_index) {
                    stack.push(EscapeSymVal {
                        alloc: val.alloc,
                        source: FieldSource::Local(*local_index),
                        push_op: i,
                    });
                } else {
                    // Unknown local value (e.g. merged across control flow): conservatively
                    // mark any allocation ever stored in this local as escaped.
                    if let Some(aids) = local_may_hold_alloc.get(local_index) {
                        for &aid in aids {
                            allocs[aid].escaped = true;
                        }
                    }
                    stack.push(EscapeSymVal {
                        alloc: None,
                        source: FieldSource::Local(*local_index),
                        push_op: i,
                    });
                }
            }
            Operator::LocalSet { local_index } => {
                local_writes.entry(*local_index).or_default().push(i);
                if let Some(frame) = ctrl_stack.last_mut() {
                    frame.modified_locals.insert(*local_index);
                }
                if let Some(val) = stack.pop() {
                    if let Some(aid) = val.alloc {
                        local_may_hold_alloc
                            .entry(*local_index)
                            .or_default()
                            .insert(aid);
                        if allocs[aid].alloc_op + 1 == i && allocs[aid].bound_local_set.is_none() {
                            allocs[aid].bound_local_set = Some((i, *local_index));
                        } else {
                            allocs[aid].has_other_use = true;
                        }
                    }
                    locals.insert(*local_index, val);
                } else {
                    locals.remove(local_index);
                }
            }
            Operator::LocalTee { local_index } => {
                local_writes.entry(*local_index).or_default().push(i);
                if let Some(frame) = ctrl_stack.last_mut() {
                    frame.modified_locals.insert(*local_index);
                }
                if let Some(&val) = stack.last() {
                    if let Some(aid) = val.alloc {
                        local_may_hold_alloc
                            .entry(*local_index)
                            .or_default()
                            .insert(aid);
                        allocs[aid].has_other_use = true;
                    }
                    locals.insert(*local_index, val);
                } else {
                    locals.remove(local_index);
                }
            }
            Operator::Drop => {
                if let Some(val) = stack.pop() {
                    if let Some(aid) = val.alloc {
                        allocs[aid].drops.push(DropUse {
                            op_idx: i,
                            ref_push_op: val.push_op,
                        });
                    }
                }
            }
            Operator::GlobalSet { .. } => {
                if let Some(val) = stack.pop() {
                    if let Some(aid) = val.alloc {
                        allocs[aid].escaped = true;
                    }
                }
            }
            Operator::ArraySet { .. } => {
                // Pops val, idx, arr
                let val = stack.pop();
                let _idx = stack.pop();
                let _arr = stack.pop();
                if let Some(v) = val {
                    if let Some(aid) = v.alloc {
                        allocs[aid].escaped = true;
                    }
                }
            }
            Operator::StructSet { .. } => {
                // Pops val, obj: both val (stored into heap) and obj (mutated) escape.
                let val = stack.pop();
                let obj = stack.pop();
                if let Some(v) = val {
                    if let Some(aid) = v.alloc {
                        allocs[aid].escaped = true;
                    }
                }
                if let Some(o) = obj {
                    if let Some(aid) = o.alloc {
                        allocs[aid].escaped = true;
                    }
                }
            }
            Operator::RefEq => {
                let b = stack.pop();
                let a = stack.pop();
                if let Some(v) = a {
                    if let Some(aid) = v.alloc {
                        allocs[aid].escaped = true;
                    }
                }
                if let Some(v) = b {
                    if let Some(aid) = v.alloc {
                        allocs[aid].escaped = true;
                    }
                }
                stack.push(EscapeSymVal {
                    alloc: None,
                    source: FieldSource::Other,
                    push_op: i,
                });
            }
            Operator::RefCastNonNull { .. } | Operator::RefCastNullable { .. } => {
                if let Some(val) = stack.pop() {
                    if let Some(aid) = val.alloc {
                        allocs[aid].has_other_use = true;
                    }
                    stack.push(EscapeSymVal {
                        alloc: val.alloc,
                        source: FieldSource::Other,
                        push_op: i,
                    });
                } else {
                    stack.push(EscapeSymVal {
                        alloc: None,
                        source: FieldSource::Other,
                        push_op: i,
                    });
                }
            }
            Operator::RefTestNonNull { .. } | Operator::RefTestNullable { .. } => {
                if let Some(val) = stack.pop() {
                    if let Some(aid) = val.alloc {
                        allocs[aid].has_other_use = true;
                    }
                }
                stack.push(EscapeSymVal {
                    alloc: None,
                    source: FieldSource::Other,
                    push_op: i,
                });
            }
            Operator::StructNew { struct_type_index } => {
                let Some(&arity) = gc_types.struct_arity.get(struct_type_index) else {
                    mark_stack_escaped(&stack, &mut allocs);
                    stack.clear();
                    continue;
                };
                if stack.len() < arity {
                    mark_stack_escaped(&stack, &mut allocs);
                    stack.clear();
                    continue;
                }
                let mut args = Vec::with_capacity(arity);
                for _ in 0..arity {
                    args.push(stack.pop().unwrap());
                }
                args.reverse();

                let mut contained_allocs = Vec::new();
                let mut field_sources = Vec::with_capacity(arity);
                let mut pure_preceding_fields = i >= arity;
                for (f_idx, arg) in args.iter().enumerate() {
                    if let Some(child_aid) = arg.alloc {
                        contained_allocs.push(child_aid);
                        allocs[child_aid].has_other_use = true;
                    }
                    field_sources.push(arg.source);
                    if pure_preceding_fields {
                        let expected_op = i - arity + f_idx;
                        if arg.push_op != expected_op
                            || !matches!(
                                ops[expected_op].2,
                                Operator::LocalGet { .. }
                                    | Operator::I32Const { .. }
                                    | Operator::I64Const { .. }
                            )
                        {
                            pure_preceding_fields = false;
                        }
                    }
                }

                let aid = allocs.len();
                allocs.push(StructAllocInfo {
                    alloc_op: i,
                    type_idx: *struct_type_index,
                    arity,
                    pure_preceding_fields,
                    field_sources,
                    escaped: false,
                    contained_allocs,
                    struct_gets: Vec::new(),
                    drops: Vec::new(),
                    bound_local_set: None,
                    has_other_use: false,
                });
                stack.push(EscapeSymVal {
                    alloc: Some(aid),
                    source: FieldSource::Other,
                    push_op: i,
                });
            }
            Operator::StructGet {
                struct_type_index,
                field_index,
            } => {
                if let Some(val) = stack.pop() {
                    if let Some(aid) = val.alloc {
                        if allocs[aid].type_idx == *struct_type_index {
                            allocs[aid].struct_gets.push(StructGetUse {
                                op_idx: i,
                                field_idx: *field_index,
                                ref_push_op: val.push_op,
                            });
                        } else {
                            allocs[aid].has_other_use = true;
                        }
                    }
                }
                stack.push(EscapeSymVal {
                    alloc: None,
                    source: FieldSource::Other,
                    push_op: i,
                });
            }
            Operator::I32Add
            | Operator::I64Add
            | Operator::I32Sub
            | Operator::I64Sub
            | Operator::I32Mul
            | Operator::I64Mul
            | Operator::I32And
            | Operator::I64And
            | Operator::I32Or
            | Operator::I64Or
            | Operator::I32Xor
            | Operator::I64Xor
            | Operator::I32Shl
            | Operator::I64Shl
            | Operator::I32ShrS
            | Operator::I64ShrS
            | Operator::I32ShrU
            | Operator::I64ShrU => {
                let _ = stack.pop();
                let _ = stack.pop();
                stack.push(EscapeSymVal {
                    alloc: None,
                    source: FieldSource::Other,
                    push_op: i,
                });
            }
            Operator::RefI31 | Operator::I31GetS => {
                let _ = stack.pop();
                stack.push(EscapeSymVal {
                    alloc: None,
                    source: FieldSource::Other,
                    push_op: i,
                });
            }
            Operator::ArrayGet { .. } => {
                let _ = stack.pop();
                let _ = stack.pop();
                stack.push(EscapeSymVal {
                    alloc: None,
                    source: FieldSource::Other,
                    push_op: i,
                });
            }
            _ => {
                // Conservatively mark any allocation on the stack as escaped.
                mark_stack_escaped(&stack, &mut allocs);
                stack.clear();
            }
        }
    }

    // Transitive escape propagation: if an outer struct escapes, any inner
    // allocation stored in its fields also escapes.
    let mut changed = true;
    while changed {
        changed = false;
        for idx in 0..allocs.len() {
            if allocs[idx].escaped {
                let children = allocs[idx].contained_allocs.clone();
                for child in children {
                    if !allocs[child].escaped {
                        allocs[child].escaped = true;
                        changed = true;
                    }
                }
            }
        }
    }

    // Helper: check if `src_loc` is unmodified between `alloc_op` and `use_op`
    // and not modified in any loop.
    let local_unmodified = |src_loc: u32, alloc_op: usize, use_op: usize| -> bool {
        if loop_modified_locals.contains(&src_loc) {
            return false;
        }
        if let Some(writes) = local_writes.get(&src_loc) {
            !writes.iter().any(|&w| w > alloc_op && w < use_op)
        } else {
            true
        }
    };

    let encode_field = |src: FieldSource| -> Option<Vec<u8>> {
        match src {
            FieldSource::Local(loc) => Some(encode_local_get(loc)),
            FieldSource::ConstBytes(cs, ce) => Some(body[cs..ce].to_vec()),
            FieldSource::Other => None,
        }
    };

    let mut patches: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    let mut replaced_count = 0usize;

    for alloc in &allocs {
        if alloc.escaped || alloc.has_other_use {
            continue;
        }

        // Case 1: Direct stack consumption `fields...; struct.new $T; struct.get $T f`
        if alloc.bound_local_set.is_none()
            && alloc.drops.is_empty()
            && alloc.struct_gets.len() == 1
            && alloc.pure_preceding_fields
        {
            let sg = &alloc.struct_gets[0];
            if sg.op_idx == alloc.alloc_op + 1 && sg.ref_push_op == alloc.alloc_op {
                let f = sg.field_idx as usize;
                if let Some(&src) = alloc.field_sources.get(f) {
                    if let Some(repl) = encode_field(src) {
                        let start_byte = ops[alloc.alloc_op - alloc.arity].0;
                        let end_byte = ops[sg.op_idx].1;
                        patches.push((start_byte, end_byte, repl));
                        replaced_count += 1;
                        continue;
                    }
                }
            }
        }

        // Case 2: Local-bound non-escaping struct `fields...; struct.new $T; local.set $s`
        // where all uses are `local.get $s; struct.get $T f` or `local.get $s; drop`.
        if let Some((set_op, _bound_loc)) = alloc.bound_local_set {
            if alloc.struct_gets.is_empty() && alloc.drops.is_empty() {
                continue;
            }
            let mut candidate_patches: Vec<(usize, usize, Vec<u8>)> = Vec::new();
            let mut all_replaceable = true;

            for sg in &alloc.struct_gets {
                if sg.ref_push_op + 1 != sg.op_idx
                    || !matches!(ops[sg.ref_push_op].2, Operator::LocalGet { .. })
                {
                    all_replaceable = false;
                    break;
                }
                let f = sg.field_idx as usize;
                let Some(&src) = alloc.field_sources.get(f) else {
                    all_replaceable = false;
                    break;
                };
                if let FieldSource::Local(src_loc) = src {
                    if !local_unmodified(src_loc, alloc.alloc_op, sg.op_idx) {
                        all_replaceable = false;
                        break;
                    }
                }
                let Some(repl) = encode_field(src) else {
                    all_replaceable = false;
                    break;
                };
                candidate_patches.push((ops[sg.ref_push_op].0, ops[sg.op_idx].1, repl));
            }

            if !all_replaceable {
                continue;
            }

            for dr in &alloc.drops {
                if dr.ref_push_op + 1 != dr.op_idx
                    || !matches!(ops[dr.ref_push_op].2, Operator::LocalGet { .. })
                {
                    all_replaceable = false;
                    break;
                }
                candidate_patches.push((ops[dr.ref_push_op].0, ops[dr.op_idx].1, Vec::new()));
            }

            if !all_replaceable {
                continue;
            }

            // DCE the `struct.new; local.set $s` (and pure preceding field pushes if present,
            // otherwise emit `arity` drops for the field operands).
            if alloc.pure_preceding_fields {
                let start_byte = ops[alloc.alloc_op - alloc.arity].0;
                let end_byte = ops[set_op].1;
                candidate_patches.push((start_byte, end_byte, Vec::new()));
            } else {
                let start_byte = ops[alloc.alloc_op].0;
                let end_byte = ops[set_op].1;
                candidate_patches.push((start_byte, end_byte, vec![0x1A; alloc.arity]));
            }

            patches.extend(candidate_patches);
            replaced_count += 1;
        }
    }

    if patches.is_empty() {
        return Ok((body.to_vec(), 0));
    }

    patches.sort_by_key(|(ps, _, _)| *ps);
    let mut out = Vec::with_capacity(body.len());
    out.extend_from_slice(&body[..code_start]);
    let mut cursor = code_start;
    for (ps, pe, repl) in patches {
        if ps < cursor {
            continue;
        }
        out.extend_from_slice(&body[cursor..ps]);
        out.extend_from_slice(&repl);
        cursor = pe;
    }
    out.extend_from_slice(&body[cursor..]);
    Ok((out, replaced_count))
}

/// Run the flow-sensitive, dominator-scoped WasmGC `AEGraph` optimization pass
/// on a single function body (including local declarations).
///
/// Performs:
/// - Dominator-scoped escape analysis & scalar replacement of short-lived structs
/// - Dominator-scoped `ref.test $T` fact propagation into `If` `then` branches
/// - Immutable `struct.get` CSE and `struct.new -> struct.get` forwarding
/// - Alias-aware `array.get` forwarding with invalidation on `array.set` and calls
/// - Interval-guarded `ref.i31; i31.get_s` round-trip cancellation
pub fn optimize_wasmgc_aegraph_body(
    body: &[u8],
    gc_types: &GcTypeInfo,
) -> Result<(Vec<u8>, AegraphGcStats), String> {
    use wasmparser::{BinaryReader, FunctionBody, HeapType, Operator};

    let orig_len = body.len();
    let (sroa_body, structs_scalar_replaced) =
        scalar_replace_non_escaping_structs(body, gc_types)?;
    let body = sroa_body.as_slice();

    let fb = FunctionBody::new(BinaryReader::new(body, 0));
    let mut r = fb.get_operators_reader().map_err(|e| e.to_string())?;
    let code_start = r.original_position();

    let mut ops: Vec<(usize, usize, Operator<'_>)> = Vec::new();
    while !r.eof() {
        let s = r.original_position();
        let op = r.read().map_err(|e| e.to_string())?;
        let e = r.original_position();
        ops.push((s, e, op));
    }

    let mut g = AEGraph::new();
    let mut stack: Vec<Option<EId>> = Vec::new();
    let mut locals: HashMap<u32, EId> = HashMap::new();
    // Static Wasm concrete struct type of the value immediately on top of stack:
    // `Some((type_idx, non_null))` ONLY when the immediately preceding op statically
    // produced `(ref $T)` or `(ref null $T)` on the Wasm operand stack (e.g. `struct.new`,
    // `ref.cast`). Keying this on the stack slot rather than the e-class `EId` prevents
    // unifying an `eqref` local with a cast e-class and illegally dropping a later `ref.cast`.
    let mut tos_static_struct: Option<(u32, bool)> = None;
    let mut ctrl_stack: Vec<CtrlFrame> = Vec::new();

    // Patches as (byte_start, byte_end, replacement_bytes).
    let mut patches: Vec<(usize, usize, Vec<u8>)> = Vec::new();
    let mut last_patched_end: usize = 0;
    let mut stats = AegraphGcStats {
        rewrites: structs_scalar_replaced,
        structs_scalar_replaced,
        ..AegraphGcStats::default()
    };

    for i in 0..ops.len() {
        let (s, e, ref op) = ops[i];
        let prev_tos_static = tos_static_struct;
        tos_static_struct = None;
        match op {
            Operator::Block { .. } => {
                g.push_scope();
                ctrl_stack.push(CtrlFrame {
                    kind: CtrlKind::Block,
                    entry_locals: locals.clone(),
                    modified_locals: HashSet::new(),
                    mutated_arrays: false,
                });
            }
            Operator::Loop { .. } => {
                g.push_scope();
                g.invalidate_arrays();
                ctrl_stack.push(CtrlFrame {
                    kind: CtrlKind::Loop,
                    entry_locals: locals.clone(),
                    modified_locals: HashSet::new(),
                    mutated_arrays: true,
                });
                locals.clear();
            }
            Operator::If { .. } => {
                let cond = stack.pop().flatten();
                g.push_scope();
                if let Some(c) = cond {
                    g.refine_from_ref_test(c, true);
                }
                ctrl_stack.push(CtrlFrame {
                    kind: CtrlKind::If,
                    entry_locals: locals.clone(),
                    modified_locals: HashSet::new(),
                    mutated_arrays: false,
                });
            }
            Operator::Else => {
                g.pop_scope();
                g.push_scope();
                if let Some(frame) = ctrl_stack.last() {
                    locals = frame.entry_locals.clone();
                }
                g.invalidate_arrays();
            }
            Operator::End => {
                g.pop_scope();
                if let Some(frame) = ctrl_stack.pop() {
                    locals = frame.entry_locals;
                    for loc in &frame.modified_locals {
                        locals.remove(loc);
                    }
                    if let Some(parent) = ctrl_stack.last_mut() {
                        parent.modified_locals.extend(frame.modified_locals);
                        if frame.mutated_arrays {
                            parent.mutated_arrays = true;
                        }
                    }
                    if frame.mutated_arrays || frame.kind == CtrlKind::Loop {
                        g.invalidate_arrays();
                    }
                }
            }
            Operator::Br { .. }
            | Operator::BrIf { .. }
            | Operator::BrTable { .. }
            | Operator::Return
            | Operator::Throw { .. }
            | Operator::Unreachable => {
                stack.clear();
            }
            Operator::I32Const { value } => {
                let id = g.add(ENode::Const(*value as i64));
                stack.push(Some(id));
            }
            Operator::I64Const { value } => {
                let id = g.add(ENode::Const(*value));
                stack.push(Some(id));
            }
            Operator::LocalGet { local_index } => {
                let id = *locals
                    .entry(*local_index)
                    .or_insert_with(|| g.add(ENode::Param(*local_index)));
                stack.push(Some(id));
            }
            Operator::LocalSet { local_index } => {
                let val = stack.pop().flatten();
                if let Some(v) = val {
                    locals.insert(*local_index, v);
                } else {
                    locals.remove(local_index);
                }
                if let Some(frame) = ctrl_stack.last_mut() {
                    frame.modified_locals.insert(*local_index);
                }
            }
            Operator::LocalTee { local_index } => {
                let val = stack.last().copied().flatten();
                if let Some(v) = val {
                    locals.insert(*local_index, v);
                } else {
                    locals.remove(local_index);
                }
                if let Some(frame) = ctrl_stack.last_mut() {
                    frame.modified_locals.insert(*local_index);
                }
            }
            Operator::Drop => {
                stack.pop();
            }
            Operator::I32Add | Operator::I64Add => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::Add(a, b))));
            }
            Operator::I32Sub | Operator::I64Sub => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::Sub(a, b))));
            }
            Operator::I32Mul | Operator::I64Mul => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::Mul(a, b))));
            }
            Operator::I32And | Operator::I64And => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::And(a, b))));
            }
            Operator::I32Or | Operator::I64Or => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::Or(a, b))));
            }
            Operator::I32Xor | Operator::I64Xor => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::Xor(a, b))));
            }
            Operator::I32Shl | Operator::I64Shl => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::Shl(a, b))));
            }
            Operator::I32ShrS | Operator::I64ShrS => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::ShrS(a, b))));
            }
            Operator::I32ShrU | Operator::I64ShrU => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::ShrU(a, b))));
            }
            Operator::RefI31 => {
                let v = stack.pop().flatten();
                stack.push(v.map(|v| g.add(ENode::RefI31(v))));
            }
            Operator::I31GetS => {
                let r = stack.pop().flatten();
                if let Some(r_id) = r {
                    // Check for `ref.i31; i31.get_s` round-trip cancellation when input fits in i31.
                    if i >= 1
                        && matches!(ops[i - 1].2, Operator::RefI31)
                        && ops[i - 1].0 >= last_patched_end
                    {
                        let r_root = g.find(r_id);
                        let inner = g.classes[r_root.0 as usize].nodes.iter().find_map(|n| {
                            if let ENode::RefI31(x) = *n {
                                Some(x)
                            } else {
                                None
                            }
                        });
                        if let Some(x) = inner {
                            if g.fact(x).fits_i31() {
                                patches.push((ops[i - 1].0, e, Vec::new()));
                                last_patched_end = e;
                                stats.i31_roundtrips += 1;
                                stats.rewrites += 1;
                                stack.push(Some(g.find(x)));
                                continue;
                            }
                        }
                    }
                    let id = g.add(ENode::I31GetS(r_id));
                    stack.push(Some(id));
                } else {
                    stack.push(None);
                }
            }
            Operator::StructNew { struct_type_index } => {
                let arity = gc_types
                    .struct_arity
                    .get(struct_type_index)
                    .copied()
                    .unwrap_or(0);
                let mut args = Vec::with_capacity(arity);
                let mut all_known =
                    arity > 0 || gc_types.struct_arity.contains_key(struct_type_index);
                for _ in 0..arity {
                    match stack.pop().flatten() {
                        Some(a) => args.push(a),
                        None => all_known = false,
                    }
                }
                args.reverse();
                tos_static_struct = Some((*struct_type_index, true));
                if all_known {
                    let id = g.add(ENode::StructNew(*struct_type_index, args));
                    stack.push(Some(id));
                } else {
                    stack.push(None);
                }
            }
            Operator::StructGet {
                struct_type_index,
                field_index,
            } => {
                let val = stack.pop().flatten();
                if let Some(v) = val {
                    let is_imm = gc_types.is_field_immutable(*struct_type_index, *field_index);
                    let res = if is_imm {
                        g.add_immutable_struct_get(*struct_type_index, *field_index, v)
                    } else {
                        g.add(ENode::StructGet(*struct_type_index, *field_index, v))
                    };
                    if is_imm
                        && i >= 1
                        && matches!(ops[i - 1].2, Operator::LocalGet { .. })
                        && ops[i - 1].0 >= last_patched_end
                    {
                        if let Some(cached_loc) = find_local_holding(&mut g, &locals, res) {
                            let repl = encode_local_get(cached_loc);
                            patches.push((ops[i - 1].0, e, repl));
                            last_patched_end = e;
                            stats.struct_get_cse += 1;
                            stats.rewrites += 1;
                        }
                    }
                    stack.push(Some(res));
                } else {
                    stack.push(None);
                }
            }
            Operator::ArrayGet { array_type_index } => {
                let idx = stack.pop().flatten();
                let arr = stack.pop().flatten();
                if let (Some(a), Some(ix)) = (arr, idx) {
                    let res = g.add_array_get(*array_type_index, a, ix);
                    if i >= 2
                        && matches!(ops[i - 2].2, Operator::LocalGet { .. })
                        && matches!(ops[i - 1].2, Operator::LocalGet { .. })
                        && ops[i - 2].0 >= last_patched_end
                    {
                        if let Some(cached_loc) = find_local_holding(&mut g, &locals, res) {
                            let repl = encode_local_get(cached_loc);
                            patches.push((ops[i - 2].0, e, repl));
                            last_patched_end = e;
                            stats.array_get_forwarded += 1;
                            stats.rewrites += 1;
                        }
                    }
                    stack.push(Some(res));
                } else {
                    stack.push(None);
                }
            }
            Operator::ArraySet { .. } => {
                // Pops val, idx, arr
                stack.pop();
                stack.pop();
                stack.pop();
                g.invalidate_arrays();
                for frame in &mut ctrl_stack {
                    frame.mutated_arrays = true;
                }
            }
            Operator::Call { .. }
            | Operator::CallIndirect { .. }
            | Operator::CallRef { .. }
            | Operator::ReturnCall { .. }
            | Operator::ReturnCallRef { .. } => {
                g.invalidate_arrays();
                for frame in &mut ctrl_stack {
                    frame.mutated_arrays = true;
                }
                stack.clear();
            }
            Operator::RefTestNonNull { hty } | Operator::RefTestNullable { hty } => {
                let val = stack.pop().flatten();
                if let (Some(v), HeapType::Concrete(idx)) = (val, hty) {
                    if let Some(ty) = idx.as_module_index() {
                        let id = g.add(ENode::RefTest { val: v, ty });
                        stack.push(Some(id));
                        continue;
                    }
                }
                stack.push(None);
            }
            Operator::RefEq => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                stack.push(a.zip(b).map(|(a, b)| g.add(ENode::RefEq(a, b))));
            }
            Operator::RefCastNonNull { hty } | Operator::RefCastNullable { hty } => {
                let is_non_null = matches!(op, Operator::RefCastNonNull { .. });
                let val = stack.pop().flatten();
                if let HeapType::Concrete(idx) = hty {
                    if let Some(ty) = idx.as_module_index() {
                        let static_ok = if is_non_null {
                            prev_tos_static == Some((ty, true))
                        } else {
                            matches!(prev_tos_static, Some((t, _)) if t == ty)
                        };
                        if let Some(v) = val {
                            let v_root = g.find(v);
                            let res = g.add(ENode::RefCast(ty, v_root));
                            if res == v_root && static_ok && s >= last_patched_end {
                                patches.push((s, e, Vec::new()));
                                last_patched_end = e;
                                stats.ref_casts_eliminated += 1;
                                stats.rewrites += 1;
                            }
                            tos_static_struct = Some((ty, is_non_null || prev_tos_static == Some((ty, true))));
                            stack.push(Some(res));
                            continue;
                        }
                        tos_static_struct = Some((ty, is_non_null));
                    }
                }
                stack.push(None);
            }
            _ => {
                // Unknown/unmodeled instruction: conservatively clear symbolic stack.
                stack.clear();
            }
        }
    }

    if patches.is_empty() {
        stats.bytes_saved = orig_len.saturating_sub(body.len());
        return Ok((body.to_vec(), stats));
    }

    let mut out = Vec::with_capacity(body.len());
    out.extend_from_slice(&body[..code_start]);
    let mut cursor = code_start;
    for (ps, pe, repl) in patches {
        if ps < cursor {
            continue;
        }
        out.extend_from_slice(&body[cursor..ps]);
        out.extend_from_slice(&repl);
        cursor = pe;
    }
    out.extend_from_slice(&body[cursor..]);
    stats.bytes_saved = orig_len.saturating_sub(out.len());
    Ok((out, stats))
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

    #[test]
    fn ref_test_then_branch_ref_cast_elimination_and_scope_isolation() {
        let mut g = AEGraph::new();
        let x = g.add(ENode::Param(0));
        let cond = g.add(ENode::RefTest { val: x, ty: 7 });
        assert_eq!(g.fact(cond).range, Some((0, 1)));

        // Before entering `then`, ref.cast 7 x is NOT eliminated.
        let cast_before = g.add(ENode::RefCast(7, x));
        assert_eq!(
            g.extract(cast_before),
            (Expr::RefCast(7, Box::new(Expr::Param(0))), 4)
        );

        // Enter `then` branch of `if (ref.test $7 x)`:
        g.push_scope();
        g.refine_from_ref_test(cond, true);
        assert_eq!(g.fact(x).heap_type, Some(7));
        assert!(g.fact(x).non_null);

        // Inside `then`, `ref.cast $7 x` collapses to `x` (cost 0).
        let cast_then = g.add(ENode::RefCast(7, x));
        assert_eq!(g.find(cast_then), g.find(x));
        assert_eq!(g.extract(cast_then), (Expr::Param(0), 0));

        // Redundant `ref.test $7 x` inside `then` folds to `Const(1)`.
        let test_again = g.add(ENode::RefTest { val: x, ty: 7 });
        assert_eq!(g.extract(test_again), (Expr::Const(1), 0));

        // Leave `then` branch: fact must NOT leak out!
        g.pop_scope();
        assert_eq!(g.fact(x).heap_type, None);
        assert!(!g.fact(x).non_null);

        // After `end`, `ref.cast $7 x` is NOT eliminated.
        let cast_after = g.add(ENode::RefCast(7, x));
        assert_ne!(g.find(cast_after), g.find(x));
        assert_eq!(
            g.extract(cast_after),
            (Expr::RefCast(7, Box::new(Expr::Param(0))), 4)
        );
    }

    #[test]
    fn immutable_struct_get_cse_and_dominator_scoping() {
        let mut g = AEGraph::new();
        let cons = g.add(ENode::Param(0));

        // Dominator-level immutable struct.get $Cons 0
        let head1 = g.add_immutable_struct_get(2, 0, cons);
        let head2 = g.add_immutable_struct_get(2, 0, cons);
        assert_eq!(g.find(head1), g.find(head2));

        // Inside a nested dominator scope, the outer immutable struct.get is still reused.
        g.push_scope();
        let head_inner = g.add_immutable_struct_get(2, 0, cons);
        assert_eq!(g.find(head_inner), g.find(head1));

        // Field 1 loaded inside the inner scope is CSE'd within the inner scope...
        let tail1 = g.add_immutable_struct_get(2, 1, cons);
        let tail2 = g.add_immutable_struct_get(2, 1, cons);
        assert_eq!(g.find(tail1), g.find(tail2));
        g.pop_scope();

        // ...and removed from the scoped cache on pop_scope().
        let cons_root = g.find(cons);
        assert!(!g.immutable_struct_gets.contains_key(&(2, 1, cons_root)));
        assert!(g.immutable_struct_gets.contains_key(&(2, 0, cons_root)));
    }

    #[test]
    fn array_get_forwarding_and_invalidation() {
        let mut g = AEGraph::new();
        let arr = g.add(ENode::Param(0));
        let idx = g.add(ENode::Param(1));

        // Straight-line `array.get $Vec arr idx` forwards to the same EId.
        let v1 = g.add_array_get(5, arr, idx);
        let v2 = g.add_array_get(5, arr, idx);
        assert_eq!(g.find(v1), g.find(v2));

        // Invalidate on `array.set` or `call`: subsequent `array.get` gets a fresh EId.
        g.invalidate_arrays();
        let v3 = g.add_array_get(5, arr, idx);
        assert_ne!(g.find(v1), g.find(v3));

        // And `RefEq(a, a)` folds to `Const(1)`.
        let eq_self = g.add(ENode::RefEq(arr, arr));
        assert_eq!(g.extract(eq_self), (Expr::Const(1), 0));
    }

    #[test]
    fn end_to_end_wasmgc_module_cse_array_forwarding_and_i31() {
        use wasm_encoder::{
            CodeSection, CompositeInnerType, CompositeType, FieldType, FuncType, Function,
            FunctionSection, HeapType, Instruction, Module, RefType, StorageType, StructType,
            SubType, TypeSection, ValType,
        };

        // Build a valid WasmGC module with:
        // type 0: (struct (field i32) (field i32))  -- both fields immutable!
        // type 1: (array (mut i32))                 -- mutable i32 array
        // type 2: (func (param (ref 0) (ref 1) i32) (result i32))
        // type 3: (func)                            -- helper for call invalidation
        let mut types = TypeSection::new();
        types.ty().subtype(&SubType {
            is_final: true,
            supertype_idx: None,
            composite_type: CompositeType {
                inner: CompositeInnerType::Struct(StructType {
                    fields: Box::new([
                        FieldType {
                            element_type: StorageType::Val(ValType::I32),
                            mutable: false,
                        },
                        FieldType {
                            element_type: StorageType::Val(ValType::I32),
                            mutable: false,
                        },
                    ]),
                }),
                shared: false,
            },
        });
        types.ty().array(&StorageType::Val(ValType::I32), true);
        let ref_struct = ValType::Ref(RefType {
            nullable: false,
            heap_type: HeapType::Concrete(0),
        });
        let ref_array = ValType::Ref(RefType {
            nullable: false,
            heap_type: HeapType::Concrete(1),
        });
        types.ty().func_type(&FuncType::new(
            [ref_struct, ref_array, ValType::I32],
            [ValType::I32],
        ));
        types.ty().func_type(&FuncType::new([], []));

        let mut funcs = FunctionSection::new();
        funcs.function(2); // func 0
        funcs.function(3); // func 1 (nop helper)

        // func 0:
        //   local 3: i32 (cached struct.get)
        //   local 4: i32 (cached array.get)
        //   1) Immutable struct.get 0 0 -> local.set 3; second struct.get 0 0 -> CSE to local.get 3
        //   2) array.get 1 -> local.set 4; second array.get 1 -> forwarded to local.get 4
        //   3) call 1 (invalidates array cache); third array.get 1 -> NOT forwarded
        //   4) (local.get 2 & 0xFF) -> ref.i31 -> i31.get_s -> cancelled!
        let mut f0 = Function::new([(2, ValType::I32)]);
        // 1) struct.get CSE
        f0.instruction(&Instruction::LocalGet(0));
        f0.instruction(&Instruction::StructGet {
            struct_type_index: 0,
            field_index: 0,
        });
        f0.instruction(&Instruction::LocalSet(3));
        f0.instruction(&Instruction::LocalGet(0));
        f0.instruction(&Instruction::StructGet {
            struct_type_index: 0,
            field_index: 0,
        });
        // 2) array.get forwarding
        f0.instruction(&Instruction::LocalGet(1));
        f0.instruction(&Instruction::LocalGet(2));
        f0.instruction(&Instruction::ArrayGet(1));
        f0.instruction(&Instruction::LocalSet(4));
        f0.instruction(&Instruction::LocalGet(1));
        f0.instruction(&Instruction::LocalGet(2));
        f0.instruction(&Instruction::ArrayGet(1));
        f0.instruction(&Instruction::I32Add);
        // 3) call invalidates array cache
        f0.instruction(&Instruction::Call(1));
        f0.instruction(&Instruction::LocalGet(1));
        f0.instruction(&Instruction::LocalGet(2));
        f0.instruction(&Instruction::ArrayGet(1));
        f0.instruction(&Instruction::I32Add);
        // 4) i31 round-trip with interval-guarded value
        f0.instruction(&Instruction::LocalGet(2));
        f0.instruction(&Instruction::I32Const(0xFF));
        f0.instruction(&Instruction::I32And);
        f0.instruction(&Instruction::RefI31);
        f0.instruction(&Instruction::I31GetS);
        f0.instruction(&Instruction::I32Add);
        f0.instruction(&Instruction::End);

        let mut f1 = Function::new([]);
        f1.instruction(&Instruction::End);

        let mut code = CodeSection::new();
        code.function(&f0);
        code.function(&f1);

        let mut m = Module::new();
        m.section(&types);
        m.section(&funcs);
        m.section(&code);
        let wasm_bytes = m.finish();

        // Validate input module first.
        wasmparser::validate(&wasm_bytes).expect("test module must be valid WasmGC");

        // Run through `module::optimize_module` (which validates output with `wasmparser::validate`).
        let (opt_bytes, stats) =
            crate::module::optimize_module(&wasm_bytes, &[]).expect("optimize_module failed");
        wasmparser::validate(&opt_bytes).expect("optimized module must be valid WasmGC");
        assert!(stats.functions_changed >= 1);
        assert!(stats.windows_rewritten >= 3);
        assert!(opt_bytes.len() < wasm_bytes.len());

        // Also verify exact per-pattern counts via `optimize_wasmgc_aegraph_body`.
        let info = crate::module::function_bodies(&wasm_bytes).unwrap();
        let (_, ae_stats) =
            optimize_wasmgc_aegraph_body(info.funcs[0].bytes, &info.gc_types).unwrap();
        assert_eq!(ae_stats.struct_get_cse, 1);
        assert_eq!(ae_stats.array_get_forwarded, 1);
        assert_eq!(ae_stats.i31_roundtrips, 1);
        assert_eq!(ae_stats.rewrites, 3);
    }

    #[test]
    fn non_escaping_struct_scalar_replacement_and_dce() {
        use wasm_encoder::{
            CodeSection, CompositeInnerType, CompositeType, FieldType, FuncType, Function,
            FunctionSection, HeapType, Instruction, Module, RefType, StorageType, StructType,
            SubType, TypeSection, ValType,
        };

        // type 0: $Cons = (struct (field i32) (field i32))
        // type 1: (func (param i32 i32) (result i32))
        let mut types = TypeSection::new();
        types.ty().subtype(&SubType {
            is_final: true,
            supertype_idx: None,
            composite_type: CompositeType {
                inner: CompositeInnerType::Struct(StructType {
                    fields: Box::new([
                        FieldType {
                            element_type: StorageType::Val(ValType::I32),
                            mutable: false,
                        },
                        FieldType {
                            element_type: StorageType::Val(ValType::I32),
                            mutable: false,
                        },
                    ]),
                }),
                shared: false,
            },
        });
        types
            .ty()
            .func_type(&FuncType::new([ValType::I32, ValType::I32], [ValType::I32]));

        let ref_cons_null = ValType::Ref(RefType {
            nullable: true,
            heap_type: HeapType::Concrete(0),
        });

        let mut funcs = FunctionSection::new();
        funcs.function(1); // func 0: direct stack struct.new $Cons -> struct.get $Cons 0
        funcs.function(1); // func 1: local-bound struct.new $Cons -> local.set $s -> struct.get $Cons 0

        // func 0: local.get 0; local.get 1; struct.new 0; struct.get 0 0; end
        let mut f0 = Function::new([]);
        f0.instruction(&Instruction::LocalGet(0));
        f0.instruction(&Instruction::LocalGet(1));
        f0.instruction(&Instruction::StructNew(0));
        f0.instruction(&Instruction::StructGet {
            struct_type_index: 0,
            field_index: 0,
        });
        f0.instruction(&Instruction::End);

        // func 1: (local $s (ref null 0))
        //   local.get 0; local.get 1; struct.new 0; local.set 2;
        //   local.get 2; struct.get 0 0;
        //   local.get 2; struct.get 0 1;
        //   i32.add; end
        let mut f1 = Function::new([(1, ref_cons_null)]);
        f1.instruction(&Instruction::LocalGet(0));
        f1.instruction(&Instruction::LocalGet(1));
        f1.instruction(&Instruction::StructNew(0));
        f1.instruction(&Instruction::LocalSet(2));
        f1.instruction(&Instruction::LocalGet(2));
        f1.instruction(&Instruction::StructGet {
            struct_type_index: 0,
            field_index: 0,
        });
        f1.instruction(&Instruction::LocalGet(2));
        f1.instruction(&Instruction::StructGet {
            struct_type_index: 0,
            field_index: 1,
        });
        f1.instruction(&Instruction::I32Add);
        f1.instruction(&Instruction::End);

        let mut code = CodeSection::new();
        code.function(&f0);
        code.function(&f1);

        let mut m = Module::new();
        m.section(&types);
        m.section(&funcs);
        m.section(&code);
        let wasm_bytes = m.finish();

        wasmparser::Validator::new()
            .validate_all(&wasm_bytes)
            .expect("input module must be valid WasmGC");

        let (opt_bytes, mod_stats) =
            crate::module::optimize_module(&wasm_bytes, &[]).expect("optimize_module failed");
        wasmparser::Validator::new()
            .validate_all(&opt_bytes)
            .expect("optimized module must be valid WasmGC");
        assert_eq!(mod_stats.functions_changed, 2);
        assert!(opt_bytes.len() < wasm_bytes.len());

        let info = crate::module::function_bodies(&wasm_bytes).unwrap();
        let (opt0, stats0) =
            optimize_wasmgc_aegraph_body(info.funcs[0].bytes, &info.gc_types).unwrap();
        assert_eq!(stats0.structs_scalar_replaced, 1);
        assert!(opt0.len() < info.funcs[0].bytes.len());

        let (opt1, stats1) =
            optimize_wasmgc_aegraph_body(info.funcs[1].bytes, &info.gc_types).unwrap();
        assert_eq!(stats1.structs_scalar_replaced, 1);
        assert!(opt1.len() < info.funcs[1].bytes.len());
    }

    #[test]
    fn escaping_struct_not_eliminated() {
        use wasm_encoder::{
            CodeSection, CompositeInnerType, CompositeType, FieldType, FuncType, Function,
            FunctionSection, HeapType, Instruction, Module, RefType, StorageType, StructType,
            SubType, TypeSection, ValType,
        };

        // type 0: $Cons = (struct (field i32) (field i32))
        // type 1: (func (param i32 i32) (result (ref 0)))  -- returns $Cons
        // type 2: (func (param (ref 0)))                    -- sink taking $Cons
        // type 3: (func (param i32 i32) (result i32))       -- passes $Cons to call / ref.eq
        let mut types = TypeSection::new();
        types.ty().subtype(&SubType {
            is_final: true,
            supertype_idx: None,
            composite_type: CompositeType {
                inner: CompositeInnerType::Struct(StructType {
                    fields: Box::new([
                        FieldType {
                            element_type: StorageType::Val(ValType::I32),
                            mutable: false,
                        },
                        FieldType {
                            element_type: StorageType::Val(ValType::I32),
                            mutable: false,
                        },
                    ]),
                }),
                shared: false,
            },
        });
        let ref_cons = ValType::Ref(RefType {
            nullable: false,
            heap_type: HeapType::Concrete(0),
        });
        let ref_cons_null = ValType::Ref(RefType {
            nullable: true,
            heap_type: HeapType::Concrete(0),
        });
        types
            .ty()
            .func_type(&FuncType::new([ValType::I32, ValType::I32], [ref_cons]));
        types.ty().func_type(&FuncType::new([ref_cons], []));
        types
            .ty()
            .func_type(&FuncType::new([ValType::I32, ValType::I32], [ValType::I32]));

        let mut funcs = FunctionSection::new();
        funcs.function(1); // func 0: escapes via return
        funcs.function(2); // func 1: sink(ref 0)
        funcs.function(3); // func 2: escapes via call
        funcs.function(3); // func 3: escapes via ref.eq

        // func 0: returns struct.new 0
        let mut f0 = Function::new([]);
        f0.instruction(&Instruction::LocalGet(0));
        f0.instruction(&Instruction::LocalGet(1));
        f0.instruction(&Instruction::StructNew(0));
        f0.instruction(&Instruction::End);

        // func 1: sink
        let mut f1 = Function::new([]);
        f1.instruction(&Instruction::End);

        // func 2: passes struct.new 0 to call 1
        let mut f2 = Function::new([]);
        f2.instruction(&Instruction::LocalGet(0));
        f2.instruction(&Instruction::LocalGet(1));
        f2.instruction(&Instruction::StructNew(0));
        f2.instruction(&Instruction::Call(1));
        f2.instruction(&Instruction::LocalGet(0));
        f2.instruction(&Instruction::End);

        // func 3: compares struct.new 0 with ref.eq
        let mut f3 = Function::new([(1, ref_cons_null)]);
        f3.instruction(&Instruction::LocalGet(0));
        f3.instruction(&Instruction::LocalGet(1));
        f3.instruction(&Instruction::StructNew(0));
        f3.instruction(&Instruction::LocalSet(2));
        f3.instruction(&Instruction::LocalGet(2));
        f3.instruction(&Instruction::LocalGet(2));
        f3.instruction(&Instruction::RefEq);
        f3.instruction(&Instruction::End);

        let mut code = CodeSection::new();
        code.function(&f0);
        code.function(&f1);
        code.function(&f2);
        code.function(&f3);

        let mut m = Module::new();
        m.section(&types);
        m.section(&funcs);
        m.section(&code);
        let wasm_bytes = m.finish();

        wasmparser::Validator::new()
            .validate_all(&wasm_bytes)
            .expect("input module must be valid WasmGC");

        let info = crate::module::function_bodies(&wasm_bytes).unwrap();
        for &idx in &[0usize, 2, 3] {
            let (opt, stats) =
                optimize_wasmgc_aegraph_body(info.funcs[idx].bytes, &info.gc_types).unwrap();
            assert_eq!(
                stats.structs_scalar_replaced, 0,
                "escaping struct in func {idx} must NOT be scalar-replaced"
            );
            assert_eq!(opt, info.funcs[idx].bytes);
        }
    }
}
