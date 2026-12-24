//! Multi-variable Boolean-over-interval minimization.
//!
//! Combines and minimizes 1-bit Boolean combinations (`&`, `|`, `~`, `^`) of comparisons against
//! constants (unsigned, signed, and range checks `(x - lo) <=u span`) across multiple variables:
//!
//! 1. **Phase 1 (NNF + local algebra):** pushes negations to leaves (`<= 48` leaves), meets/joins
//!    interval sets per variable, folds contradictions/tautologies, propagates singleton values to
//!    derived leaves, and merges/factors DNF cubes.
//! 2. **Phase 2 (mixed-radix atomic-interval grid):** partitions each variable into the atomic
//!    intervals induced by its comparison cut points (`<= 12` variables, `<= 16` classes per
//!    variable, `<= 16,384` grid points, charged to `Counter::PassWork`), evaluates word-parallel
//!    `u64` truth tables, applies exact don't-cares from `Assumptions` (care predicates, single-var
//!    `Facts`, and inter-var ordering relations, all tracked in [`Reliance`]), and synthesizes a
//!    minimal form via support reduction, disjoint-support `AND`/`OR` bi-decomposition, and
//!    prime-implicant SOP + dual POS with factoring.
//!
//! Every step is exact and deterministic, with full [`Reliance`] isolation.

use super::{Fin, PassKind, Runner, Step, Stop, finish};
use crate::engine::Budget;
use crate::engine::budget::{Counter, Exhausted};
use crate::engine::explain::Explanation;
use crate::error::Error;
use crate::expr::{Context, Expr, OpCode};
use crate::facts::constraint::worlds;
use crate::facts::{Assumptions, Facts, Reliance};
use crate::hash::IdMap;
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, Width};

/// Maximum leaves parsed into one NNF expression.
const MAX_LEAVES: usize = 48;
/// Maximum distinct variables (bits + interval-tested values) in Phase 2.
const MAX_VARS: usize = 12;
/// Maximum atomic interval classes per value variable.
const MAX_CLASSES: usize = 16;
/// Maximum mixed-radix grid points evaluated in one Phase 2 minimization.
const MAX_POINTS: usize = 16_384;
/// Maximum variables for full subset bi-decomposition search; above this, try singletons only.
const MAX_SPLIT: usize = 8;
/// Maximum assumption predicates read as `care` don't-care context.
const MAX_CARE_SEEDS: usize = 4;

#[inline]
fn mask_u64(w: u16) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

/// Sorted, disjoint, non-adjacent unsigned intervals `[lo, hi]` over `0..=mask(w)`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct IntervalSet(Vec<(u64, u64)>);

impl IntervalSet {
    fn full(m: u64) -> Self {
        Self(vec![(0, m)])
    }

    fn normal(mut v: Vec<(u64, u64)>) -> Self {
        v.sort_unstable();
        let mut out: Vec<(u64, u64)> = Vec::new();
        for (a, b) in v {
            if a > b {
                continue;
            }
            match out.last_mut() {
                Some(last) if a <= last.1.saturating_add(1) => last.1 = last.1.max(b),
                _ => out.push((a, b)),
            }
        }
        Self(out)
    }

    fn meet(&self, o: &Self) -> Self {
        let mut out = Vec::new();
        for &(a, b) in &self.0 {
            for &(c, d) in &o.0 {
                let lo = a.max(c);
                let hi = b.min(d);
                if lo <= hi {
                    out.push((lo, hi));
                }
            }
        }
        Self::normal(out)
    }

    fn join(&self, o: &Self) -> Self {
        Self::normal(self.0.iter().chain(&o.0).copied().collect())
    }

    fn complement(&self, m: u64) -> Self {
        let mut out = Vec::new();
        let mut next = Some(0u64);
        for &(a, b) in &self.0 {
            if let Some(n) = next
                && a > n
            {
                out.push((n, a - 1));
            }
            next = (b < m).then(|| b + 1);
        }
        if let Some(n) = next {
            out.push((n, m));
        }
        Self(out)
    }

    /// Maps `x -> x ^ h` where `h` is the sign bit of width `w`.
    fn flip_sign(&self, h: u64, m: u64) -> Self {
        let mut out = Vec::new();
        for &(a, b) in &self.0 {
            if b < h {
                out.push((a + h, b + h));
            } else if a >= h {
                out.push((a - h, b - h));
            } else {
                out.push((a + h, m));
                out.push((0, b - h));
            }
        }
        Self::normal(out)
    }

    /// Maps `x -> (x + delta) mod (m + 1)`.
    fn shift_add(&self, delta: u64, m: u64) -> Self {
        let mut out = Vec::new();
        for &(a, b) in &self.0 {
            let span = b - a;
            let lo = a.wrapping_add(delta) & m;
            let hi = b.wrapping_add(delta) & m;
            if span == m {
                return Self::full(m);
            }
            if lo <= hi {
                out.push((lo, hi));
            } else {
                out.push((lo, m));
                out.push((0, hi));
            }
        }
        Self::normal(out)
    }

    fn contains_val(&self, v: u64) -> bool {
        self.0.iter().any(|&(a, b)| a <= v && v <= b)
    }

    /// Estimated comparison-leaf cost to emit this set.
    fn cost(&self, m: u64) -> usize {
        if self.0.is_empty() || self.0.as_slice() == [(0, m)] {
            return 0;
        }
        // Single wrapped range check `(x - lo) <=u (hi - lo)` takes 1 comparison (plus 1 add/sub),
        // or single equality / single inequality / single signed bound.
        if self.0.len() == 1 {
            let (a, b) = self.0[0];
            return if a == b || a == 0 || b == m { 1 } else { 2 };
        }
        // Two pieces wrapping around 0..m (e.g., `[0, hi] U [lo, m]`): complement is 1 interior
        // interval `[hi+1, lo-1]`, or signed interval `[smin, hi] U [lo, smax]`.
        if self.0.len() == 2 && self.0[0].0 == 0 && self.0[1].1 == m {
            let h = (m >> 1) + 1;
            if self.0[1].0 - self.0[0].1 == 2 || self.0[0].1 == h - 1 || self.0[1].0 == h {
                return 1; // A single excluded point or signed comparison.
            }
            return 2;
        }
        self.0
            .iter()
            .map(|&(a, b)| if a == b || a == 0 || b == m { 1 } else { 2 })
            .sum()
    }
}

/// Negation-normal-form boolean tree over 1-bit leaves and value-interval tests.
#[derive(Clone, Debug, PartialEq, Eq)]
enum INode {
    Const(bool),
    Bit(u32, bool),
    In(u32, u16, IntervalSet),
    And(Vec<INode>),
    Or(Vec<INode>),
}

impl INode {
    fn cost(&self) -> usize {
        match self {
            INode::Const(_) => 0,
            INode::Bit(..) => 1,
            INode::In(_, w, s) => s.cost(mask_u64(*w)),
            INode::And(kids) | INode::Or(kids) => kids.iter().map(INode::cost).sum(),
        }
    }

    fn negate(self) -> Self {
        match self {
            INode::Const(b) => INode::Const(!b),
            INode::Bit(v, neg) => INode::Bit(v, !neg),
            INode::In(x, w, s) => INode::In(x, w, s.complement(mask_u64(w))),
            INode::And(kids) => INode::Or(kids.into_iter().map(INode::negate).collect()),
            INode::Or(kids) => INode::And(kids.into_iter().map(INode::negate).collect()),
        }
    }
}

/// Computes the unsigned interval set of `x` for which `x op k` (when `x_first`) or `k op x` holds.
fn compare_set(op: CmpOp, k: u64, x_first: bool, w: u16) -> IntervalSet {
    let m = mask_u64(w);
    let k = k & m;
    // Flip strict/non-strict direction when constant is on LHS (`k <u x` <=> `!(x <=u k)`).
    if !x_first {
        return match op {
            CmpOp::Eq => IntervalSet(vec![(k, k)]),
            CmpOp::Ne => IntervalSet(vec![(k, k)]).complement(m),
            CmpOp::Ult => compare_set(CmpOp::Ule, k, true, w).complement(m),
            CmpOp::Ule => compare_set(CmpOp::Ult, k, true, w).complement(m),
            CmpOp::Slt => compare_set(CmpOp::Sle, k, true, w).complement(m),
            CmpOp::Sle => compare_set(CmpOp::Slt, k, true, w).complement(m),
        };
    }
    match op {
        CmpOp::Eq => IntervalSet(vec![(k, k)]),
        CmpOp::Ne => IntervalSet(vec![(k, k)]).complement(m),
        CmpOp::Ult => {
            if k == 0 {
                IntervalSet(Vec::new())
            } else {
                IntervalSet(vec![(0, k - 1)])
            }
        }
        CmpOp::Ule => IntervalSet(vec![(0, k)]),
        CmpOp::Slt => {
            let h = 1u64 << (w - 1);
            compare_set(CmpOp::Ult, k ^ h, true, w).flip_sign(h, m)
        }
        CmpOp::Sle => {
            let h = 1u64 << (w - 1);
            compare_set(CmpOp::Ule, k ^ h, true, w).flip_sign(h, m)
        }
    }
}

/// Parses a single comparison node `id` into `(x, width, IntervalSet)` if it compares a `2..=64`-bit
/// expression `x` (or `x + delta` / `x - delta`) against a constant.
fn parse_cmp_leaf(cx: &Context, id: u32) -> Option<(u32, u16, IntervalSet)> {
    let n = cx.node(id);
    let op = n.op.as_cmp()?;
    let w = cx.wid(n.a);
    if !(2..=64).contains(&w) {
        return None;
    }
    let m = mask_u64(w);
    let (lhs, k, x_first) = if let Some(c) = cx.const_val(n.b).and_then(|v| v.to_u64()) {
        (n.a, c & m, true)
    } else {
        let c = cx.const_val(n.a).and_then(|v| v.to_u64())?;
        (n.b, c & m, false)
    };
    if cx.const_val(lhs).is_some() {
        return None;
    }
    let base_set = compare_set(op, k, x_first, w);
    // Unwrap one additive constant `(x + c)` or `(x - c)` (captures wrapped range checks
    // `(x - lo) <=u (hi - lo)` directly on `x`!).
    let ln = cx.node(lhs);
    if ln.op == OpCode::Add {
        if let Some(c) = cx.const_val(ln.b).and_then(|v| v.to_u64()) {
            // `x + c in S` <=> `x in S - c`
            return Some((ln.a, w, base_set.shift_add(c.wrapping_neg() & m, m)));
        }
        if let Some(c) = cx.const_val(ln.a).and_then(|v| v.to_u64()) {
            return Some((ln.b, w, base_set.shift_add(c.wrapping_neg() & m, m)));
        }
    } else if ln.op == OpCode::Sub
        && let Some(c) = cx.const_val(ln.b).and_then(|v| v.to_u64())
    {
        // `x - c in S` <=> `x in S + c`
        return Some((ln.a, w, base_set.shift_add(c & m, m)));
    }
    Some((lhs, w, base_set))
}

/// Reads 1-bit expression `id` (negated when `neg`) into NNF, failing (`None`) if it exceeds
/// [`MAX_LEAVES`] or recursion depth `64`.
fn read_nnf(
    cx: &Context,
    mut id: u32,
    mut neg: bool,
    leaves: &mut usize,
    depth: u8,
) -> Option<INode> {
    if depth > 64 || cx.wid(id) != 1 {
        return None;
    }
    let mut not_steps = 0u16;
    while cx.node(id).op == OpCode::Not {
        not_steps += 1;
        if not_steps > 256 {
            return None;
        }
        id = cx.node(id).a;
        neg = !neg;
    }
    if let Some(cv) = cx.const_val(id) {
        return Some(INode::Const((!cv.is_zero()) != neg));
    }
    let n = cx.node(id);
    match n.op {
        OpCode::And => {
            let a = read_nnf(cx, n.a, neg, leaves, depth + 1)?;
            let b = read_nnf(cx, n.b, neg, leaves, depth + 1)?;
            Some(if neg {
                INode::Or(vec![a, b])
            } else {
                INode::And(vec![a, b])
            })
        }
        OpCode::Or => {
            let a = read_nnf(cx, n.a, neg, leaves, depth + 1)?;
            let b = read_nnf(cx, n.b, neg, leaves, depth + 1)?;
            Some(if neg {
                INode::And(vec![a, b])
            } else {
                INode::Or(vec![a, b])
            })
        }
        OpCode::Xor => {
            // Only expand `Xor` if one side is a constant or both sides are small leaves.
            if let Some(cv) = cx.const_val(n.a) {
                return read_nnf(cx, n.b, neg ^ !cv.is_zero(), leaves, depth + 1);
            }
            if let Some(cv) = cx.const_val(n.b) {
                return read_nnf(cx, n.a, neg ^ !cv.is_zero(), leaves, depth + 1);
            }
            let mut probe_leaves = *leaves;
            if let (Some(a1), Some(b1)) = (
                read_nnf(cx, n.a, false, &mut probe_leaves, depth + 1),
                read_nnf(cx, n.b, false, &mut probe_leaves, depth + 1),
            ) && probe_leaves.saturating_sub(*leaves) <= 4
                && *leaves + 2 * probe_leaves.saturating_sub(*leaves) <= MAX_LEAVES
            {
                *leaves += 2 * probe_leaves.saturating_sub(*leaves);
                // `a ^ b` = `(a & !b) | (!a & b)`; `!(a ^ b)` = `(a & b) | (!a & !b)`.
                let (na, nb) = (a1.clone().negate(), b1.clone().negate());
                return Some(if neg {
                    INode::Or(vec![INode::And(vec![a1, b1]), INode::And(vec![na, nb])])
                } else {
                    INode::Or(vec![INode::And(vec![a1, nb]), INode::And(vec![na, b1])])
                });
            }
            *leaves += 1;
            (*leaves <= MAX_LEAVES).then_some(INode::Bit(id, neg))
        }
        _ => {
            *leaves += 1;
            if *leaves > MAX_LEAVES {
                return None;
            }
            if let Some((x, w, s)) = parse_cmp_leaf(cx, id) {
                let s = if neg { s.complement(mask_u64(w)) } else { s };
                Some(INode::In(x, w, s))
            } else {
                Some(INode::Bit(id, neg))
            }
        }
    }
}

/// Evaluates `root` with `cut_node` overridden to `cut_val`, failing (`None`) if any other
/// symbol or unsupported node is reached. Used for exact singleton propagation in Phase 1.
fn eval_at_cut(cx: &Context, root: u32, cut_node: u32, cut_val: u64) -> Option<u64> {
    let mut memo: IdMap<u32, u64> = IdMap::default();
    let mut stack = vec![(root, false)];
    let mut visited = 0usize;
    while let Some((id, ready)) = stack.pop() {
        if memo.contains_key(&id) {
            continue;
        }
        if id == cut_node {
            memo.insert(id, cut_val & mask_u64(cx.wid(id)));
            continue;
        }
        let n = cx.node(id);
        if n.width == 0 || n.width > 64 {
            return None;
        }
        if !ready {
            visited += 1;
            if visited > 128 {
                return None;
            }
            stack.push((id, true));
            for c in n.children() {
                if !memo.contains_key(&c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let w = n.width;
        let m = mask_u64(w);
        let v = match n.op {
            OpCode::Const => cx.const_val(id)?.to_u64()?,
            OpCode::Sym => return None,
            OpCode::Zext => *memo.get(&n.a)?,
            OpCode::Sext => {
                let wa = cx.wid(n.a);
                let sh = 64 - u32::from(wa);
                (((*memo.get(&n.a)? << sh) as i64) >> sh) as u64
            }
            OpCode::Extract if cx.wid(n.a) <= 64 && n.b < 64 => *memo.get(&n.a)? >> n.b,
            OpCode::Concat if cx.wid(n.b) < 64 => {
                (*memo.get(&n.a)? << cx.wid(n.b)) | *memo.get(&n.b)?
            }
            OpCode::Select => {
                if (*memo.get(&n.a)? & 1) != 0 {
                    *memo.get(&n.b)?
                } else {
                    *memo.get(&n.c)?
                }
            }
            OpCode::Not => !*memo.get(&n.a)?,
            OpCode::Neg => memo.get(&n.a)?.wrapping_neg(),
            OpCode::Add => memo.get(&n.a)?.wrapping_add(*memo.get(&n.b)?),
            OpCode::Sub => memo.get(&n.a)?.wrapping_sub(*memo.get(&n.b)?),
            OpCode::Mul => memo.get(&n.a)?.wrapping_mul(*memo.get(&n.b)?),
            OpCode::And => *memo.get(&n.a)? & *memo.get(&n.b)?,
            OpCode::Or => *memo.get(&n.a)? | *memo.get(&n.b)?,
            OpCode::Xor => *memo.get(&n.a)? ^ *memo.get(&n.b)?,
            OpCode::Shl => {
                let b = *memo.get(&n.b)?;
                if b >= u64::from(w) {
                    0
                } else {
                    *memo.get(&n.a)? << b
                }
            }
            OpCode::LShr => {
                let b = *memo.get(&n.b)?;
                if b >= u64::from(w) {
                    0
                } else {
                    *memo.get(&n.a)? >> b
                }
            }
            OpCode::AShr => {
                let b = *memo.get(&n.b)?;
                let sh = 64 - u32::from(w);
                ((((*memo.get(&n.a)? << sh) as i64) >> sh) >> b.min(u64::from(w - 1))) as u64
            }
            OpCode::Eq => u64::from(*memo.get(&n.a)? == *memo.get(&n.b)?),
            OpCode::Ne => u64::from(*memo.get(&n.a)? != *memo.get(&n.b)?),
            OpCode::Ult => u64::from(*memo.get(&n.a)? < *memo.get(&n.b)?),
            OpCode::Ule => u64::from(*memo.get(&n.a)? <= *memo.get(&n.b)?),
            OpCode::Slt => {
                let cw = cx.wid(n.a);
                let sh = 64 - u32::from(cw);
                let a = ((*memo.get(&n.a)? << sh) as i64) >> sh;
                let b = ((*memo.get(&n.b)? << sh) as i64) >> sh;
                u64::from(a < b)
            }
            OpCode::Sle => {
                let cw = cx.wid(n.a);
                let sh = 64 - u32::from(cw);
                let a = ((*memo.get(&n.a)? << sh) as i64) >> sh;
                let b = ((*memo.get(&n.b)? << sh) as i64) >> sh;
                u64::from(a <= b)
            }
            _ => return None,
        };
        memo.insert(id, v & m);
    }
    memo.get(&root).copied()
}

/// Phase 1 algebraic simplification: interval meet/join, complement folding, singleton
/// propagation, and DNF cube merging & factoring.
fn simplify_nnf(cx: &Context, n: INode) -> INode {
    match n {
        INode::And(kids) => combine_nnf(cx, kids, true),
        INode::Or(kids) => combine_nnf(cx, kids, false),
        other => other,
    }
}

fn combine_nnf(cx: &Context, children: Vec<INode>, all: bool) -> INode {
    let mut flat: Vec<INode> = Vec::new();
    for c in children.into_iter().map(|c| simplify_nnf(cx, c)) {
        match c {
            INode::And(g) if all => flat.extend(g),
            INode::Or(g) if !all => flat.extend(g),
            other => flat.push(other),
        }
    }
    let mut sets: Vec<(u32, u16, IntervalSet)> = Vec::new();
    let mut bits: Vec<(u32, bool)> = Vec::new();
    let mut rest: Vec<INode> = Vec::new();
    for c in flat {
        match c {
            INode::Const(k) if k != all => return INode::Const(k),
            INode::Const(_) => {}
            INode::In(x, w, s) => match sets.iter_mut().find(|e| e.0 == x) {
                Some(e) => e.2 = if all { e.2.meet(&s) } else { e.2.join(&s) },
                None => sets.push((x, w, s)),
            },
            INode::Bit(v, neg) => {
                if bits.contains(&(v, !neg)) {
                    return INode::Const(!all);
                }
                if !bits.contains(&(v, neg)) {
                    bits.push((v, neg));
                }
            }
            other => rest.push(other),
        }
    }
    let mut out: Vec<INode> = Vec::new();
    for (x, w, s) in sets {
        let m = mask_u64(w);
        if s.0.is_empty() {
            if all {
                return INode::Const(false);
            }
            continue;
        }
        if s == IntervalSet::full(m) {
            if !all {
                return INode::Const(true);
            }
            continue;
        }
        out.push(INode::In(x, w, s));
    }
    out.extend(bits.into_iter().map(|(v, neg)| INode::Bit(v, neg)));
    out.extend(rest);

    // Singleton propagation: a value pinned to a single point `k` under `And` (or excluded at a
    // single point `k` under `Or`) decides any sibling literal computed solely from that value.
    let points: Vec<(u32, u64)> = out
        .iter()
        .filter_map(|c| match c {
            INode::In(x, _, s) if all && s.0.len() == 1 && s.0[0].0 == s.0[0].1 => {
                Some((*x, s.0[0].0))
            }
            INode::In(x, w, s) if !all => {
                let comp = s.complement(mask_u64(*w));
                (comp.0.len() == 1 && comp.0[0].0 == comp.0[0].1).then(|| (*x, comp.0[0].0))
            }
            _ => None,
        })
        .collect();
    for &(x, k) in &points {
        let mut decided = Vec::new();
        for (j, c) in out.iter().enumerate() {
            let holds = match c {
                INode::In(y, _, s) if *y != x => {
                    eval_at_cut(cx, *y, x, k).map(|v| s.contains_val(v))
                }
                INode::Bit(b, neg) => eval_at_cut(cx, *b, x, k).map(|v| ((v & 1) == 1) != *neg),
                _ => None,
            };
            if let Some(h) = holds {
                decided.push((j, h));
            }
        }
        for &(j, h) in decided.iter().rev() {
            match (all, h) {
                (true, false) => return INode::Const(false),
                (true, true) => {
                    out.remove(j);
                }
                (false, true) => return INode::Const(true),
                (false, false) => {}
            }
        }
    }

    if !all
        && out.len() >= 2
        && let Some(terms) = out
            .iter()
            .map(as_literals)
            .collect::<Option<Vec<Vec<INode>>>>()
    {
        return factor_dnf(cx, terms);
    }
    match out.len() {
        0 => INode::Const(all),
        1 => out.pop().unwrap_or(INode::Const(all)),
        _ if all => INode::And(out),
        _ => INode::Or(out),
    }
}

fn as_literals(n: &INode) -> Option<Vec<INode>> {
    let is_lit = |n: &INode| matches!(n, INode::Bit(..) | INode::In(..));
    match n {
        INode::And(kids) if kids.iter().all(is_lit) => Some(kids.clone()),
        l if is_lit(l) => Some(vec![l.clone()]),
        _ => None,
    }
}

fn merge_cubes(a: &[INode], b: &[INode]) -> Option<Vec<INode>> {
    if a.len() != b.len() {
        return None;
    }
    // Most pairs differ in more than one literal, which nothing below merges.
    let differs = |a: &[INode], b: &[INode]| a.iter().filter(|l| !b.contains(l)).nth(1).is_some();
    if differs(a, b) || differs(b, a) {
        return None;
    }
    let only_a: Vec<&INode> = a.iter().filter(|l| !b.contains(l)).collect();
    let only_b: Vec<&INode> = b.iter().filter(|l| !a.contains(l)).collect();
    let rest = || a.iter().filter(|l| b.contains(l)).cloned();
    match (only_a.as_slice(), only_b.as_slice()) {
        ([], []) => Some(a.to_vec()),
        ([INode::Bit(v, n)], [INode::Bit(u, m)]) if v == u && n != m => Some(rest().collect()),
        ([INode::In(x, w, s)], [INode::In(y, _, t)]) if x == y => {
            let joined = s.join(t);
            let mut out: Vec<INode> = rest().collect();
            if joined != IntervalSet::full(mask_u64(*w)) {
                out.push(INode::In(*x, *w, joined));
            }
            Some(out)
        }
        _ => None,
    }
}

fn factor_dnf(cx: &Context, mut terms: Vec<Vec<INode>>) -> INode {
    'again: loop {
        for i in 0..terms.len() {
            for j in i + 1..terms.len() {
                if let Some(merged) = merge_cubes(&terms[i], &terms[j]) {
                    if merged.is_empty() {
                        return INode::Const(true);
                    }
                    terms[i] = merged;
                    terms.remove(j);
                    continue 'again;
                }
            }
        }
        break;
    }
    let mk_term = |t: Vec<INode>| match t.len() {
        0 => INode::Const(true),
        1 => t.into_iter().next().unwrap_or(INode::Const(true)),
        _ => INode::And(t),
    };
    if terms.len() == 1 {
        return mk_term(terms.pop().unwrap());
    }
    // Factor literals present in every cube.
    let mut common: Vec<INode> = Vec::new();
    for lit in &terms[0] {
        if terms[1..].iter().all(|t| t.contains(lit)) && !common.contains(lit) {
            common.push(lit.clone());
        }
    }
    if common.is_empty() {
        return INode::Or(terms.into_iter().map(mk_term).collect());
    }
    let mut rest_terms: Vec<Vec<INode>> = Vec::with_capacity(terms.len());
    for t in terms {
        let rem: Vec<INode> = t.into_iter().filter(|l| !common.contains(l)).collect();
        if rem.is_empty() {
            return combine_nnf(cx, common, true);
        }
        rest_terms.push(rem);
    }
    let inner = factor_dnf(cx, rest_terms);
    common.push(inner);
    combine_nnf(cx, common, true)
}

// ----- Phase 2: mixed-radix atomic-interval truth table & synthesis -------------------------------

enum GridVar {
    Bit(u32),
    Value(u32, u16, Vec<(u64, u64)>),
}

impl GridVar {
    fn size(&self) -> usize {
        match self {
            GridVar::Bit(_) => 2,
            GridVar::Value(_, _, classes) => classes.len(),
        }
    }

    fn node_id(&self) -> u32 {
        match self {
            GridVar::Bit(v) | GridVar::Value(v, ..) => *v,
        }
    }
}

struct Space {
    vars: Vec<GridVar>,
    strides: Vec<usize>,
    len: usize,
}

impl Space {
    fn digit(&self, i: usize, v: usize) -> usize {
        (i / self.strides[v]) % self.vars[v].size()
    }

    fn index_of(&self, id: u32) -> Option<usize> {
        self.vars.iter().position(|v| v.node_id() == id)
    }
}

fn gather_vars(n: &INode, bits: &mut Vec<u32>, cuts: &mut Vec<(u32, u16, Vec<u64>)>) {
    match n {
        INode::Const(_) => {}
        INode::Bit(v, _) => {
            if !bits.contains(v) {
                bits.push(*v);
            }
        }
        INode::In(x, w, s) => {
            let m = mask_u64(*w);
            let p = match cuts.iter().position(|e| e.0 == *x) {
                Some(p) => p,
                None => {
                    cuts.push((*x, *w, vec![0]));
                    cuts.len() - 1
                }
            };
            for &(a, b) in &s.0 {
                cuts[p].2.push(a);
                if b < m {
                    cuts[p].2.push(b + 1);
                }
            }
        }
        INode::And(kids) | INode::Or(kids) => {
            for k in kids {
                gather_vars(k, bits, cuts);
            }
        }
    }
}

#[inline]
fn set_bit_run(out: &mut [u64], mut start: usize, end: usize) {
    while start < end {
        let word = start / 64;
        let stop = end.min((word + 1) * 64);
        let count = stop - start;
        out[word] |= (u64::MAX >> (64 - count)) << (start % 64);
        start = stop;
    }
}

fn eval_truth_words(sp: &Space, n: &INode, out: &mut [u64]) {
    match n {
        INode::Const(k) => out.fill(if *k { u64::MAX } else { 0 }),
        INode::Bit(v, neg) => {
            out.fill(0);
            let Some(j) = sp.index_of(*v) else {
                return;
            };
            let classes = (0..sp.vars[j].size())
                .filter(|&k| (k == 1) != *neg)
                .fold(0u32, |a, k| a | (1u32 << k));
            fill_var_classes(sp, j, classes, out);
        }
        INode::In(x, _, s) => {
            out.fill(0);
            let Some(j) = sp.index_of(*x) else {
                return;
            };
            let classes = match &sp.vars[j] {
                GridVar::Value(_, _, c) => c
                    .iter()
                    .enumerate()
                    .filter(|&(_, &(p, _))| s.contains_val(p))
                    .fold(0u32, |a, (k, _)| a | (1u32 << k)),
                GridVar::Bit(_) => 0,
            };
            fill_var_classes(sp, j, classes, out);
        }
        INode::And(kids) | INode::Or(kids) => {
            let and = matches!(n, INode::And(_));
            if let Some((first, rest)) = kids.split_first() {
                eval_truth_words(sp, first, out);
                if !rest.is_empty() {
                    let mut child = vec![0u64; out.len()];
                    for kid in rest {
                        eval_truth_words(sp, kid, &mut child);
                        for (a, &b) in out.iter_mut().zip(&child) {
                            *a = if and { *a & b } else { *a | b };
                        }
                    }
                }
            } else {
                out.fill(if and { u64::MAX } else { 0 });
            }
        }
    }
    if !sp.len.is_multiple_of(64)
        && let Some(last) = out.last_mut()
    {
        *last &= u64::MAX >> (64 - (sp.len % 64));
    }
}

fn fill_var_classes(sp: &Space, j: usize, classes: u32, out: &mut [u64]) {
    let stride = sp.strides[j];
    let period = stride * sp.vars[j].size();
    let span = if period <= 64 && 64usize.is_multiple_of(period) {
        sp.len.min(64)
    } else {
        sp.len
    };
    for k in 0..sp.vars[j].size() {
        if (classes >> k) & 1 != 0 {
            for start in (k * stride..span).step_by(period) {
                set_bit_run(out, start, start + stride);
            }
        }
    }
    if span < sp.len {
        let word = out[0];
        out.fill(word);
    }
}

/// Checks whether the unsigned interval `[lo, hi]` contains NO value allowed by `facts`.
fn interval_disjoint_from_facts(lo: u64, hi: u64, w: u16, facts: &Facts) -> bool {
    let m = mask_u64(w);
    let u_lo = facts.urange().lo().to_u64().unwrap_or(0) & m;
    let u_hi = facts.urange().hi().to_u64().unwrap_or(m) & m;
    if hi < u_lo || lo > u_hi {
        return true;
    }
    // Check signed range if it does not cover `[lo, hi]`.
    let h = 1u64 << (w - 1);
    let s_lo = facts.srange().lo().to_u64().unwrap_or(h) & m;
    let s_hi = facts.srange().hi().to_u64().unwrap_or(h - 1) & m;
    let s_set = IntervalSet(vec![(s_lo ^ h, s_hi ^ h)]).flip_sign(h, m);
    if s_set.meet(&IntervalSet(vec![(lo, hi)])).0.is_empty() {
        return true;
    }
    // Known-bits check for a singleton interval `[lo, lo]`.
    if lo == hi
        && let Ok(ww) = Width::new(w)
        && !facts.contains(&BitVec::wrapping_from_u64(ww, lo))
    {
        return true;
    }
    false
}

/// Checks whether EVERY `(vx, vy) in [ax, bx] x [ay, by]` violates `worlds_mask` for `(x, y)`.
fn pair_intervals_disjoint_from_worlds(
    (ax, bx): (u64, u64),
    (ay, by): (u64, u64),
    w: u16,
    wmask: u8,
) -> bool {
    let m = mask_u64(w);
    let h = 1u64 << (w - 1);
    // Test each of the 5 ordering worlds (`EQ`, `LT_LT`, `LT_GT`, `GT_LT`, `GT_GT`).
    // Actually simpler: compute the possible worlds that `[ax, bx] x [ay, by]` CAN realize!
    let mut possible = 0u8;
    // Equal possible iff intervals overlap.
    if ax.max(ay) <= bx.min(by) {
        possible |= worlds::holding(CmpOp::Eq);
    }
    // Unsigned `<` possible iff `ax < by`; unsigned `>` possible iff `bx > ay`.
    let can_ult = ax < by;
    let can_ugt = bx > ay;
    // Signed order: split `[ax, bx]` and `[ay, by]` into non-negative (`< h`) and negative (`>= h`).
    let x_pos = ax < h;
    let x_neg = bx >= h;
    let y_pos = ay < h;
    let y_neg = by >= h;
    // (ult, slt) = LT_LT (bit 0): same sign and x <u y.
    if (x_pos && y_pos && ax < by.min(h - 1)) || (x_neg && y_neg && ax.max(h) < by) {
        possible |= 1;
    }
    // (ult, sgt) = LT_GT (bit 1): x non-neg (< h), y neg (>= h).
    if x_pos && y_neg {
        possible |= 2;
    }
    // (ugt, slt) = GT_LT (bit 2): x neg (>= h), y non-neg (< h).
    if x_neg && y_pos {
        possible |= 4;
    }
    // (ugt, sgt) = GT_GT (bit 3): same sign and x >u y.
    if (x_pos && y_pos && bx.min(h - 1) > ay) || (x_neg && y_neg && bx > ay.max(h)) {
        possible |= 8;
    }
    let _ = (m, can_ult, can_ugt);
    (possible & wmask) == 0
}

/// On a fully specified single-word grid, k unary tests of one variable can
/// distinguish at most 2^k functions of the other variables (cofactors).
/// Each nonconstant leaf costs at least one, so these lower bounds add.
fn leaf_lower_bound(sp: &Space, values: u64) -> usize {
    debug_assert!(sp.len <= 64);
    let mut bound = 0;
    for (j, var) in sp.vars.iter().enumerate() {
        // Align each class with class zero, masking away all other classes.
        let mut mask = [0];
        fill_var_classes(sp, j, 1, &mut mask);
        let mut seen = [0; MAX_CLASSES];
        let mut count = 0;
        for k in 0..var.size() {
            let cofactor = (values >> (k * sp.strides[j])) & mask[0];
            if !seen[..count].contains(&cofactor) {
                seen[count] = cofactor;
                count += 1;
            }
        }
        bound += count.next_power_of_two().ilog2() as usize;
    }
    bound
}

fn depends(sp: &Space, t: &[Option<bool>], v: usize) -> bool {
    let s = sp.strides[v];
    let n = sp.vars[v].size();
    (0..sp.len).any(|i| {
        sp.digit(i, v) == 0 && {
            let mut cared = (0..n).filter_map(|k| t[i + k * s]);
            cared.next().is_some_and(|first| cared.any(|x| x != first))
        }
    })
}

fn project(
    sp: &Space,
    t: &[Option<bool>],
    keep: &[usize],
    deps: &[usize],
    any: bool,
) -> Vec<Option<bool>> {
    let mut out = t.to_vec();
    for &v in deps.iter().filter(|v| !keep.contains(v)) {
        project_var(sp, &mut out, v, any);
    }
    out
}

fn project_var(sp: &Space, out: &mut [Option<bool>], v: usize, any: bool) {
    let s = sp.strides[v];
    let n = sp.vars[v].size();
    for base in (0..sp.len).step_by(s * n) {
        for offset in 0..s {
            let mut value = None;
            for digit in 0..n {
                if let Some(x) = out[base + offset + digit * s] {
                    value = Some(x);
                    if x == any {
                        break;
                    }
                }
            }
            for digit in 0..n {
                out[base + offset + digit * s] = value;
            }
        }
    }
}

fn split_bidecomp(
    sp: &Space,
    t: &[Option<bool>],
    deps: &[usize],
    and: bool,
) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = deps.len();
    let most = if n <= MAX_SPLIT { n / 2 } else { 1 };
    for size in 1..=most {
        for pick in (1u32..(1u32 << n)).filter(|m| m.count_ones() as usize == size) {
            let left: Vec<usize> = (0..n)
                .filter(|&k| (pick >> k) & 1 == 1)
                .map(|k| deps[k])
                .collect();
            let right: Vec<usize> = deps.iter().copied().filter(|v| !left.contains(v)).collect();
            let pa = project(sp, t, &left, deps, and);
            let pb = project(sp, t, &right, deps, and);
            let agrees = (0..sp.len).all(|i| match (t[i], pa[i], pb[i]) {
                (None, ..) => true,
                (Some(x), Some(a), Some(b)) => x == if and { a && b } else { a || b },
                _ => false,
            });
            if agrees {
                return Some((left, right));
            }
        }
    }
    None
}

fn synth_literal(sp: &Space, t: &[Option<bool>], v: usize) -> INode {
    let mut at: Vec<Option<bool>> = vec![None; sp.vars[v].size()];
    for (i, &x) in t.iter().enumerate() {
        if let Some(x) = x {
            at[sp.digit(i, v)] = Some(x);
        }
    }
    match &sp.vars[v] {
        GridVar::Bit(b) => INode::Bit(*b, at[1] == Some(false) || at[0] == Some(true)),
        GridVar::Value(x, w, classes) => {
            let make = |free: bool| {
                let on = (0..classes.len())
                    .filter(|&k| at[k] == Some(true) || (free && at[k].is_none()))
                    .map(|k| classes[k])
                    .collect();
                INode::In(*x, *w, IntervalSet::normal(on))
            };
            let tight = make(false);
            let loose = make(true);
            if loose.cost() < tight.cost() {
                loose
            } else {
                tight
            }
        }
    }
}

fn synth_sop(cx: &Context, sp: &Space, t: &[Option<bool>], deps: &[usize]) -> INode {
    let full: Vec<u32> = deps
        .iter()
        .map(|&v| (1u32 << sp.vars[v].size()) - 1)
        .collect();
    let rel: Vec<usize> = (0..sp.len)
        .filter(|&i| (0..sp.vars.len()).all(|v| deps.contains(&v) || sp.digit(i, v) == 0))
        .collect();
    let within = |cube: &[u32], i: usize| {
        deps.iter()
            .enumerate()
            .all(|(j, &v)| ((cube[j] >> sp.digit(i, v)) & 1) == 1)
    };
    let inside = |cube: &[u32]| rel.iter().all(|&i| t[i] != Some(false) || !within(cube, i));
    let mut covered = vec![false; sp.len];
    let mut terms: Vec<Vec<INode>> = Vec::new();
    for &i in &rel {
        if t[i] != Some(true) || covered[i] {
            continue;
        }
        let mut cube: Vec<u32> = deps.iter().map(|&v| 1u32 << sp.digit(i, v)).collect();
        for j in 0..deps.len() {
            let mut whole = cube.clone();
            whole[j] = full[j];
            if inside(&whole) {
                cube = whole;
                continue;
            }
            for k in 0..sp.vars[deps[j]].size() {
                let mut grown = cube.clone();
                grown[j] |= 1u32 << k;
                if grown[j] != cube[j] && inside(&grown) {
                    cube = grown;
                }
            }
        }
        for &m in &rel {
            if within(&cube, m) {
                covered[m] = true;
            }
        }
        let lits: Vec<INode> = deps
            .iter()
            .enumerate()
            .filter(|&(j, _)| cube[j] != full[j])
            .map(|(j, &v)| match &sp.vars[v] {
                GridVar::Bit(b) => INode::Bit(*b, cube[j] == 1),
                GridVar::Value(x, w, classes) => INode::In(
                    *x,
                    *w,
                    IntervalSet::normal(
                        (0..classes.len())
                            .filter(|&k| ((cube[j] >> k) & 1) == 1)
                            .map(|k| classes[k])
                            .collect(),
                    ),
                ),
            })
            .collect();
        terms.push(lits);
    }
    if terms.is_empty() {
        return INode::Const(false);
    }
    factor_dnf(cx, terms)
}

fn synth_build(cx: &Context, sp: &Space, t: &[Option<bool>]) -> INode {
    let mut t = t.to_vec();
    let mut deps = Vec::new();
    for v in 0..sp.vars.len() {
        if depends(sp, &t, v) {
            deps.push(v);
        } else {
            // Fill the don't-care rows before checking the next variable. Two
            // correlated variables can each be removable, but not together.
            project_var(sp, &mut t, v, true);
        }
    }
    match deps.as_slice() {
        [] => return INode::Const(t.iter().flatten().next().copied().unwrap_or(false)),
        [v] => return synth_literal(sp, &t, *v),
        _ => {}
    }
    for and in [true, false] {
        if let Some((a, b)) = split_bidecomp(sp, &t, &deps, and) {
            let mut kids = Vec::new();
            for part in [a, b] {
                match synth_build(cx, sp, &project(sp, &t, &part, &deps, and)) {
                    INode::And(g) if and => kids.extend(g),
                    INode::Or(g) if !and => kids.extend(g),
                    other => kids.push(other),
                }
            }
            return if and {
                INode::And(kids)
            } else {
                INode::Or(kids)
            };
        }
    }
    // Irreducible core: compare prime-implicant SOP vs dual POS and keep the cheaper one.
    let sop_node = synth_sop(cx, sp, &t, &deps);
    let neg_t: Vec<Option<bool>> = t.iter().map(|o| o.map(|b| !b)).collect();
    let pos_node = synth_sop(cx, sp, &neg_t, &deps).negate();
    if pos_node.cost() < sop_node.cost() {
        pos_node
    } else {
        sop_node
    }
}

/// Engine-pass grid limits (kept tight so bottom-up `compares::step` never burns `PassWork`
/// on wide independent conjunct chains). Explicit [`minimize_predicate`] uses [`MAX_VARS`] /
/// [`MAX_POINTS`].
const ENGINE_MAX_VARS: usize = 8;
const ENGINE_MAX_POINTS: usize = 512;

fn var_stats(n: &INode) -> (bool, bool) {
    let mut seen: Vec<u32> = Vec::new();
    let mut repeated = false;
    let mut has_interval = false;
    let mut stack = vec![n];
    while let Some(cur) = stack.pop() {
        match cur {
            INode::Const(_) => {}
            INode::Bit(v, _) => {
                if seen.contains(v) {
                    repeated = true;
                } else {
                    seen.push(*v);
                }
            }
            INode::In(x, _, _) => {
                has_interval = true;
                if seen.contains(x) {
                    repeated = true;
                } else {
                    seen.push(*x);
                }
            }
            INode::And(kids) | INode::Or(kids) => {
                stack.extend(kids.iter());
            }
        }
    }
    (repeated, has_interval)
}

type MinResult = (INode, Reliance, Vec<u32>, usize);

/// Minimizes an NNF [`INode`] over its mixed-radix atomic-interval grid, applying exact
/// don't-cares from `assumptions` (care predicates, per-variable `Facts`, and inter-variable
/// ordering relations). Returns `(minimized_node, reliance, var_ids, total_classes)`.
fn minimize_grid(
    cx: &mut Context,
    n: &INode,
    assumptions: Option<&Assumptions>,
    max_vars: usize,
    max_points: usize,
    repeated_var: bool,
    charge_work: &mut impl FnMut(u64) -> Result<(), Stop>,
) -> Result<Option<MinResult>, Stop> {
    let (mut bits, mut cuts) = (Vec::new(), Vec::new());
    gather_vars(n, &mut bits, &mut cuts);
    if bits.len() + cuts.len() > max_vars {
        return Ok(None);
    }
    let orig_ids: Vec<u32> = bits
        .iter()
        .copied()
        .chain(cuts.iter().map(|c| c.0))
        .collect();

    // Parse up to `MAX_CARE_SEEDS` assumption constraints that mention at least one variable in `n`.
    let mut care_nodes: Vec<(INode, Reliance)> = Vec::new();
    if let Some(a) = assumptions {
        for (cid, ce, facts) in a.constraints() {
            if care_nodes.len() >= MAX_CARE_SEEDS {
                break;
            }
            if facts.width() != Width::W1 {
                continue;
            }
            let Some(cv) = facts.as_constant() else {
                continue;
            };
            let neg = cv.is_zero();
            let mut leaves = 0usize;
            if let Some(cnode) = read_nnf(cx, ce.index(), neg, &mut leaves, 0) {
                let cnode = simplify_nnf(cx, cnode);
                let (mut cb, mut cc) = (Vec::new(), Vec::new());
                gather_vars(&cnode, &mut cb, &mut cc);
                let shares = cb.iter().any(|id| orig_ids.contains(id))
                    || cc.iter().any(|c| orig_ids.contains(&c.0));
                if shares {
                    // Only include care seeds whose extra variables stay within `MAX_VARS`.
                    let extra_b = cb.iter().filter(|id| !bits.contains(id)).count();
                    let extra_c = cc
                        .iter()
                        .filter(|c| !cuts.iter().any(|e| e.0 == c.0))
                        .count();
                    if bits.len() + cuts.len() + extra_b + extra_c <= max_vars {
                        gather_vars(&cnode, &mut bits, &mut cuts);
                        care_nodes.push((cnode, Reliance::of(cid)));
                    }
                }
            }
        }
    }

    let mut vars: Vec<GridVar> = bits.into_iter().map(GridVar::Bit).collect();
    let mut total_classes = vars.len() * 2;
    for (x, w, mut c) in cuts {
        c.sort_unstable();
        c.dedup();
        if c.len() > MAX_CLASSES {
            return Ok(None);
        }
        let m = mask_u64(w);
        let classes: Vec<(u64, u64)> = c
            .iter()
            .enumerate()
            .map(|(k, &a)| (a, c.get(k + 1).map_or(m, |&b| b - 1)))
            .collect();
        total_classes += classes.len();
        vars.push(GridVar::Value(x, w, classes));
    }
    if vars.is_empty() || vars.len() > max_vars {
        return Ok(None);
    }

    let mut strides = Vec::with_capacity(vars.len());
    let mut len = 1usize;
    for v in &vars {
        strides.push(len);
        let Some(next) = len.checked_mul(v.size()).filter(|&l| l <= max_points) else {
            return Ok(None);
        };
        len = next;
    }

    let sp = Space { vars, strides, len };
    let words = sp.len.div_ceil(64);
    let mut cared = vec![u64::MAX; words];
    if !sp.len.is_multiple_of(64)
        && let Some(last) = cared.last_mut()
    {
        *last = u64::MAX >> (64 - (sp.len % 64));
    }
    let mut reliance = Reliance::NONE;
    let mut any_pruned = false;

    // 1. Apply parsed `care` assumption predicates.
    if !care_nodes.is_empty() {
        let mut buf = vec![0u64; words];
        for (cnode, rel) in &care_nodes {
            eval_truth_words(&sp, cnode, &mut buf);
            let mut changed = false;
            for (c, &b) in cared.iter_mut().zip(&buf) {
                let next = *c & b;
                if next != *c {
                    *c = next;
                    changed = true;
                }
            }
            if changed {
                reliance |= *rel;
                any_pruned = true;
            }
        }
    }

    // 2. Prune unreachable atomic classes via single-variable `Facts`.
    for j in 0..sp.vars.len() {
        let var_id = sp.vars[j].node_id();
        let (facts, rel) = match assumptions {
            Some(a) => match cx.facts_under(cx.handle(var_id), a) {
                Ok(Some((f, r))) => (f, r),
                Ok(None) => return Ok(None),
                Err(_) => continue,
            },
            None => match cx.facts(cx.handle(var_id)) {
                Ok(f) => (f, Reliance::NONE),
                Err(_) => continue,
            },
        };
        let mut allowed_mask = 0u32;
        match &sp.vars[j] {
            GridVar::Bit(_) => {
                if let Some(cv) = facts.as_constant() {
                    allowed_mask = if cv.is_zero() { 0b01 } else { 0b10 };
                } else {
                    allowed_mask = 0b11;
                }
            }
            GridVar::Value(_, w, classes) => {
                for (k, &(lo, hi)) in classes.iter().enumerate() {
                    if !interval_disjoint_from_facts(lo, hi, *w, &facts) {
                        allowed_mask |= 1u32 << k;
                    }
                }
            }
        }
        let full_mask = (1u32 << sp.vars[j].size()) - 1;
        if allowed_mask != full_mask {
            let mut mask_words = vec![0u64; words];
            fill_var_classes(&sp, j, allowed_mask, &mut mask_words);
            let mut changed = false;
            for (c, &b) in cared.iter_mut().zip(&mask_words) {
                let next = *c & b;
                if next != *c {
                    *c = next;
                    changed = true;
                }
            }
            if changed {
                reliance |= rel;
                any_pruned = true;
            }
        }
    }

    // 3. Prune unreachable variable pairs via `Assumptions` ordering relations.
    if let Some(a) = assumptions
        && !a.store.env.relations.is_empty()
    {
        // Few variables against any number of orderings: look each pair up, in index order.
        let mut ids: Vec<u32> = sp.vars.iter().map(GridVar::node_id).collect();
        ids.sort_unstable();
        ids.dedup();
        let pairs = (ids.iter().enumerate()).flat_map(|(k, &x)| {
            let above = &ids[k + 1..];
            above.iter().map(move |&y| (x, y))
        });
        for (x, y) in pairs {
            let Some(&(worlds, rel)) = a.store.env.relations.get(&(x, y)) else {
                continue;
            };
            let (Some(jx), Some(jy)) = (sp.index_of(x), sp.index_of(y)) else {
                continue;
            };
            let (GridVar::Value(_, wx, cx_classes), GridVar::Value(_, wy, cy_classes)) =
                (&sp.vars[jx], &sp.vars[jy])
            else {
                continue;
            };
            if wx != wy {
                continue;
            }
            let mut pruned_any = false;
            for i in 0..sp.len {
                if ((cared[i / 64] >> (i % 64)) & 1) == 0 {
                    continue;
                }
                let dx = sp.digit(i, jx);
                let dy = sp.digit(i, jy);
                if pair_intervals_disjoint_from_worlds(cx_classes[dx], cy_classes[dy], *wx, worlds)
                {
                    cared[i / 64] &= !(1u64 << (i % 64));
                    pruned_any = true;
                }
            }
            if pruned_any {
                reliance |= rel;
                any_pruned = true;
            }
        }
    }

    // If no grid point was pruned by care/facts/relations AND every variable appears at most once
    // in `n`, a truth-table minimization cannot reduce leaf count below `n`.
    if !any_pruned && !repeated_var {
        return Ok(None);
    }

    if cared.iter().all(|&w| w == 0) {
        return Ok(None);
    }

    // Charge grid synthesis work to `Counter::PassWork`.
    charge_work(sp.len as u64)?;

    let mut values = vec![0u64; words];
    eval_truth_words(&sp, n, &mut values);
    // Keep the grid charge and all care checks. Derived inputs can expose
    // extra reductions through singleton propagation during factoring.
    if !any_pruned
        && words == 1
        && sp
            .vars
            .iter()
            .all(|v| cx.node(v.node_id()).op == OpCode::Sym)
        && leaf_lower_bound(&sp, values[0]) >= n.cost()
    {
        return Ok(None);
    }
    let table: Vec<Option<bool>> = (0..sp.len)
        .map(|i| {
            (((cared[i / 64] >> (i % 64)) & 1) != 0)
                .then(|| ((values[i / 64] >> (i % 64)) & 1) != 0)
        })
        .collect();

    let synth = synth_build(cx, &sp, &table);
    let var_ids = sp.vars.iter().map(GridVar::node_id).collect();
    Ok(Some((synth, reliance, var_ids, total_classes)))
}

// ----- Emission -----------------------------------------------------------------------------------

/// Emits an [`IntervalSet`] on `x` (width `w`) with minimal comparisons.
fn emit_set(cx: &mut Context, x: u32, w: u16, set: &IntervalSet) -> Result<u32, Error> {
    let m = mask_u64(w);
    if set.0.is_empty() {
        return cx.mk_const_u64(1, 0);
    }
    if *set == IntervalSet::full(m) {
        return cx.mk_const_u64(1, 1);
    }
    let comp = set.complement(m);
    if comp.0.len() == 1 && comp.0[0].0 == comp.0[0].1 {
        let k = cx.mk_const_u64(w, comp.0[0].0)?;
        return cx.c_cmp(CmpOp::Ne, x, k);
    }
    // Single wrapped interval `[0, hi] U [lo, m]`: check signed single bound first, else negated
    // interior range check `!((x - (hi+1)) <=u (lo - hi - 2))` or `(x - lo) <=u (hi - lo)`.
    if set.0.len() == 2 && set.0[0].0 == 0 && set.0[1].1 == m {
        let (hi0, lo1) = (set.0[0].1, set.0[1].0);
        let h = 1u64 << (w - 1);
        if hi0 == h - 1 {
            // `[0, smax] U [lo1, m]` <=> `lo1 <=s x`
            let k = cx.mk_const_u64(w, lo1)?;
            return cx.c_cmp(CmpOp::Sle, k, x);
        }
        if lo1 == h {
            // `[0, hi0] U [smin, m]` <=> `x <=s hi0`
            let k = cx.mk_const_u64(w, hi0)?;
            return cx.c_cmp(CmpOp::Sle, x, k);
        }
        // General wrapped interval: `(x - lo1) <=u ((hi0 - lo1) & m)`.
        let klo = cx.mk_const_u64(w, lo1)?;
        let span = cx.mk_const_u64(w, hi0.wrapping_sub(lo1) & m)?;
        let delta = cx.c_bin(BinOp::Sub, x, klo)?;
        return cx.c_cmp(CmpOp::Ule, delta, span);
    }
    let mut disj: Option<u32> = None;
    for &(lo, hi) in &set.0 {
        let piece = if lo == hi {
            let k = cx.mk_const_u64(w, lo)?;
            cx.c_cmp(CmpOp::Eq, x, k)?
        } else if lo == 0 {
            let k = cx.mk_const_u64(w, hi)?;
            cx.c_cmp(CmpOp::Ule, x, k)?
        } else if hi == m {
            let k = cx.mk_const_u64(w, lo)?;
            cx.c_cmp(CmpOp::Ule, k, x)?
        } else {
            let klo = cx.mk_const_u64(w, lo)?;
            let span = cx.mk_const_u64(w, hi - lo)?;
            let delta = cx.c_bin(BinOp::Sub, x, klo)?;
            cx.c_cmp(CmpOp::Ule, delta, span)?
        };
        disj = Some(match disj {
            None => piece,
            Some(prev) => cx.c_bin(BinOp::Or, prev, piece)?,
        });
    }
    Ok(disj.expect("non-empty set"))
}

fn emit_inode(cx: &mut Context, n: &INode, stops: &mut Vec<u32>) -> Result<u32, Error> {
    match n {
        INode::Const(b) => cx.mk_const_u64(1, u64::from(*b)),
        INode::Bit(v, neg) => {
            if !stops.contains(v) {
                stops.push(*v);
            }
            if *neg { cx.c_un(UnOp::Not, *v) } else { Ok(*v) }
        }
        INode::In(x, w, set) => {
            if !stops.contains(x) {
                stops.push(*x);
            }
            emit_set(cx, *x, *w, set)
        }
        INode::And(kids) => {
            let mut acc = emit_inode(cx, &kids[0], stops)?;
            for k in &kids[1..] {
                let rhs = emit_inode(cx, k, stops)?;
                acc = cx.c_bin(BinOp::And, acc, rhs)?;
            }
            Ok(acc)
        }
        INode::Or(kids) => {
            let mut acc = emit_inode(cx, &kids[0], stops)?;
            for k in &kids[1..] {
                let rhs = emit_inode(cx, k, stops)?;
                acc = cx.c_bin(BinOp::Or, acc, rhs)?;
            }
            Ok(acc)
        }
    }
}

/// Core driver shared between [`step`] (inside `compares`) and [`minimize_predicate`].
fn minimize_core(
    cx: &mut Context,
    n: u32,
    assumptions: Option<&Assumptions>,
    max_vars: usize,
    max_points: usize,
    charge_work: &mut impl FnMut(u64) -> Result<(), Stop>,
) -> Result<Option<MinResult>, Stop> {
    let mut leaves = 0usize;
    let Some(parsed) = read_nnf(cx, n, false, &mut leaves, 0) else {
        return Ok(None);
    };
    if leaves < 2 {
        return Ok(None);
    }
    let orig_cost = parsed.cost();
    let simp = simplify_nnf(cx, parsed);
    let mut best = simp.clone();
    let mut best_rel = Reliance::NONE;
    let mut best_vars: Vec<u32> = Vec::new();
    let mut best_classes = 0usize;

    let has_assumptions = assumptions.is_some_and(|a| !a.is_empty());
    let (repeated_var, has_interval) = var_stats(&simp);
    let run_grid =
        !matches!(simp, INode::Const(_)) && (has_assumptions || repeated_var || has_interval);
    if run_grid
        && let Some((grid_node, grid_rel, vars, classes)) = minimize_grid(
            cx,
            &simp,
            assumptions,
            max_vars,
            max_points,
            repeated_var,
            charge_work,
        )?
        && grid_node.cost() < best.cost()
    {
        best = grid_node;
        best_rel = grid_rel;
        best_vars = vars;
        best_classes = classes;
    }

    if best.cost() >= orig_cost && !matches!(best, INode::Const(_)) {
        return Ok(None);
    }
    Ok(Some((best, best_rel, best_vars, best_classes)))
}

/// Engine pass hook called from `compares::step` on 1-bit `And` / `Or` / `Not` / `Xor` nodes
/// that single-variable interval / relation passes did not already collapse.
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    if node.width != 1
        || !matches!(
            node.op,
            OpCode::And | OpCode::Or | OpCode::Not | OpCode::Xor
        )
    {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let Some((best, rel, vars, classes)) = minimize_core(
        cx,
        n,
        r.assumptions,
        ENGINE_MAX_VARS,
        ENGINE_MAX_POINTS,
        &mut |pts| {
            r.meter.charge(Counter::PassWork, pts)?;
            Ok(())
        },
    )?
    else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let before = cx.len() as u32;
    let mut stops = Vec::new();
    let emitted = r.build(cx, |cx| emit_inode(cx, &best, &mut stops))?;
    if emitted == n {
        return Ok(Step::Normal(Fin::FINAL));
    }
    stops.retain(|&id| id < before);
    stops.sort_unstable();
    stops.dedup();
    r.explain_with(|| Explanation::IntervalBool {
        vars: vars.iter().map(|&id| cx.handle(id)).collect(),
        classes,
    });
    let fin = Fin::relying(rel);
    finish(r, cx, PassKind::Compares, n, emitted, before, &stops, fin)
}

/// Public standalone entry point: minimizes a 1-bit Boolean-over-interval predicate `pred`
/// under optional `assumptions` within `budget`, returning `Ok(Some((minimized, reliance)))`
/// if strictly simplified, or `Ok(None)` if unchanged or over budget.
pub(crate) fn minimize_predicate(
    cx: &mut Context,
    pred: Expr,
    assumptions: Option<&Assumptions>,
    budget: Budget,
) -> Result<Option<(Expr, Reliance)>, Error> {
    let id = cx.id(pred)?;
    if cx.wid(id) != 1 {
        return Err(crate::WidthError::Mismatch {
            left: 1,
            right: cx.wid(id),
        }
        .into());
    }
    let mut rem_work = budget.pass_work;
    let current = assumptions.map(|a| a.refreshed(cx)).transpose()?;
    let best = match minimize_core(
        cx,
        id,
        current.as_deref(),
        MAX_VARS,
        MAX_POINTS,
        &mut |pts| {
            if pts > rem_work {
                Err(Stop::Exhausted(Exhausted::PassWork))
            } else {
                rem_work -= pts;
                Ok(())
            }
        },
    ) {
        Ok(Some(res)) => res,
        Ok(None) | Err(Stop::Exhausted(_)) => return Ok(None),
        Err(Stop::Error(e)) => return Err(e),
    };
    let mut stops = Vec::new();
    let emitted = emit_inode(cx, &best.0, &mut stops)?;
    if emitted == id {
        return Ok(None);
    }
    Ok(Some((cx.handle(emitted), best.1)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FnEnv, ParseOptions, SymbolKey};

    #[test]
    fn cofactor_bound_never_exceeds_synthesis_cost_on_three_by_three_tables() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let sp = Space {
            vars: vec![
                GridVar::Value(x.index(), 8, vec![(0, 127), (128, 128), (129, 255)]),
                GridVar::Value(y.index(), 8, vec![(0, 0), (1, 254), (255, 255)]),
            ],
            strides: vec![1, 3],
            len: 9,
        };
        for values in 0..512_u64 {
            let t: Vec<_> = (0..sp.len).map(|i| Some(values >> i & 1 != 0)).collect();
            let cost = synth_build(&cx, &sp, &t).cost();
            assert!(leaf_lower_bound(&sp, values) <= cost, "table {values:09b}");
        }
        // y = 0, other, -1 give true, false and x = MIN respectively.
        assert_eq!(leaf_lower_bound(&sp, 0b010_000_111), 3);
    }

    #[test]
    fn full_word_grid_aligns_cofactors_and_handles_complement_endpoints() {
        let variable = |id, w| GridVar::Value(id, w, (0..1_u64 << w).map(|k| (k, k)).collect());
        let sp = Space {
            vars: vec![variable(0, 4), variable(1, 2)],
            strides: vec![1, 16],
            len: 64,
        };
        // Four distinct rows. Five distinct columns, including the all-zero column.
        let values = 1 | (1 << 17) | (1 << 34) | (1 << 63);
        assert_eq!(leaf_lower_bound(&sp, values), 2 + 3);
        let m = u64::MAX;
        for k in [0, 1, m / 2, m - 1, m] {
            assert_eq!(IntervalSet(vec![(k, k)]).complement(m).cost(m), 1);
        }
    }

    #[test]
    fn division_guard_respects_care_rows_and_work_limit() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let guard = crate::traps::sdiv(&mut cx, x, y).unwrap();
        let mut budget = Budget {
            pass_work: 9,
            ..Budget::default()
        };
        assert!(
            minimize_predicate(&mut cx, guard, None, budget)
                .unwrap()
                .is_none()
        );
        let min = cx.constant_u64(Width::W8, 128).unwrap();
        let pin = cx.eq(x, min).unwrap();
        let mut assumptions = Assumptions::new();
        let cid = assumptions.assume_true(&mut cx, pin).unwrap();
        let (reduced, rel) = minimize_predicate(&mut cx, guard, Some(&assumptions), budget)
            .unwrap()
            .expect("a pinned dividend simplifies the guard");
        assert_eq!(rel, Reliance::of(cid));
        for v in 0..256 {
            let env = FnEnv(|k: &SymbolKey, w| {
                let value = match k {
                    SymbolKey::Str(s) if s.as_ref() == "x" => 128,
                    _ => v,
                };
                Some(BitVec::wrapping_from_u64(w, value))
            });
            let out = cx.eval(&[guard, reduced], &env).unwrap();
            assert_eq!(out[0], out[1]);
        }
        budget.pass_work = 8;
        assert!(
            minimize_predicate(&mut cx, guard, Some(&assumptions), budget)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn correlated_inputs_retain_their_value_on_cared_rows() {
        use crate::engine::{Engine, Run};

        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W1);
        let care = cx.parse("(x & y) | (~x & ~y)", &o).unwrap();
        let pred = cx.parse("x & y", &o).unwrap();
        let mut a = Assumptions::new();
        a.assume_true(&mut cx, care).unwrap();
        let (minimized, _) = minimize_predicate(&mut cx, pred, Some(&a), Budget::default())
            .unwrap()
            .expect("one input suffices");
        let simplified = Engine::standard()
            .run(&mut cx, &[pred], Run::default().with_assumptions(&a))
            .unwrap()
            .roots[0]
            .expr;
        for value in [false, true] {
            let bit = BitVec::from_bool(value);
            let env = FnEnv(|_: &SymbolKey, _: Width| Some(bit));
            assert_eq!(cx.eval(&[minimized, simplified], &env).unwrap(), [bit; 2]);
        }
    }

    #[test]
    fn minimizes_multi_variable_interval_predicate_and_care_assumptions() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W32);
        // Contradictory nested interval + unrelated bits:
        // `(n == 0x23) & (n <u 0x23 & ~(h | (t != 0) | (n >=u 0x29)))` => `false`!
        let dead = cx
            .parse(
                "(n == 0x23) & ((n <u 0x23) & ~(h:1 | (t != 0) | (n >=u 0x29)))",
                &o,
            )
            .unwrap();
        let (min_dead, rel_dead) = minimize_predicate(&mut cx, dead, None, Budget::default())
            .unwrap()
            .expect("must fold contradiction to false");
        assert_eq!(
            cx.as_const(min_dead).unwrap(),
            Some(BitVec::zero(Width::W1))
        );
        assert!(rel_dead.is_none());

        // Redundant multi-variable SOP factoring:
        // `(n >=u 0x24 & n <=u 0x28 & !h) | (n >=u 0x24 & n <=u 0x28 & h)` -> `(n - 0x24) <=u 4`!
        let red = cx
            .parse(
                "((n >=u 0x24) & (n <=u 0x28) & ~h:1) | ((n >=u 0x24) & (n <=u 0x28) & h:1)",
                &o,
            )
            .unwrap();
        let (min_red, rel_red) = minimize_predicate(&mut cx, red, None, Budget::default())
            .unwrap()
            .expect("must eliminate irrelevant bit h");
        assert!(rel_red.is_none());
        // Exhaustively verify equivalence on edge values of `n` and `h`.
        for n_val in [0u64, 0x23, 0x24, 0x26, 0x28, 0x29, 0xffff_ffff] {
            for h_val in [0u64, 1] {
                let env = FnEnv(|k: &SymbolKey, w: Width| match k {
                    SymbolKey::Str(s) if s.as_ref() == "n" => {
                        Some(BitVec::wrapping_from_u64(w, n_val))
                    }
                    SymbolKey::Str(s) if s.as_ref() == "h" => {
                        Some(BitVec::wrapping_from_u64(w, h_val))
                    }
                    _ => Some(BitVec::zero(w)),
                });
                assert_eq!(
                    cx.eval(&[red], &env).unwrap(),
                    cx.eval(&[min_red], &env).unwrap(),
                    "mismatch at n={n_val:#x}, h={h_val}"
                );
            }
        }

        // Care assumption don't-care with exact Reliance tracking:
        // Given `!(0x24 <=u n & n <=u 0x28 & !h)` (i.e., past `if (0x24 <= n && n <= 0x28 && !h) return;`),
        // the guard `h | (n <u 0x24) | (n >u 0x28)` is ALWAYS TRUE!
        let mut a = Assumptions::new();
        let care_pred = cx
            .parse("~((n >=u 0x24) & (n <=u 0x28) & ~h:1)", &o)
            .unwrap();
        let cid = a.assume_true(&mut cx, care_pred).unwrap();
        let guard = cx.parse("h:1 | (n <u 0x24) | (n >u 0x28)", &o).unwrap();
        let (min_guard, rel_guard) =
            minimize_predicate(&mut cx, guard, Some(&a), Budget::default())
                .unwrap()
                .expect("care assumption must fold guard to true");
        assert_eq!(
            cx.as_const(min_guard).unwrap(),
            Some(BitVec::one(Width::W1))
        );
        assert!(rel_guard.may_use(cid));
    }

    #[test]
    fn mixed_signed_unsigned_and_inter_var_relations_preserve_semantics() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W8);
        // `(x <s 0 & x <u 0x80) | (x >=s 0 & x <u 10)` => `x <u 10` (first disjunct empty!).
        let pred = cx
            .parse("((x <s 0) & (x <u 0x80)) | ((x >=s 0) & (x <u 10))", &o)
            .unwrap();
        let (min_p, rel_p) = minimize_predicate(&mut cx, pred, None, Budget::default())
            .unwrap()
            .expect("must simplify mixed signed/unsigned intervals");
        assert!(rel_p.is_none());
        for xv in 0u64..256 {
            let env = FnEnv(|_: &SymbolKey, w: Width| Some(BitVec::wrapping_from_u64(w, xv)));
            assert_eq!(
                cx.eval(&[pred], &env).unwrap(),
                cx.eval(&[min_p], &env).unwrap(),
                "mismatch at x={xv}"
            );
        }

        // Inter-variable assumption `x <u y` with `y <=u 5`: makes `x >=u 5` impossible!
        let mut a = Assumptions::new();
        let lt = cx.parse("x <u y", &o).unwrap();
        let le5 = cx.parse("y <=u 5", &o).unwrap();
        let c1 = a.assume_true(&mut cx, lt).unwrap();
        let c2 = a.assume_true(&mut cx, le5).unwrap();
        let q = cx.parse("(x >=u 5) | (b:1 & (x <u 5))", &o).unwrap();
        let (min_q, rel_q) = minimize_predicate(&mut cx, q, Some(&a), Budget::default())
            .unwrap()
            .expect("inter-var relation must fold q to b");
        assert!(rel_q.may_use(c1) || rel_q.may_use(c2));
        for xv in 0u64..10 {
            for yv in 0u64..10 {
                if !(xv < yv && yv <= 5) {
                    continue;
                }
                for bv in [0u64, 1] {
                    let env = FnEnv(|k: &SymbolKey, w: Width| match k {
                        SymbolKey::Str(s) if s.as_ref() == "x" => {
                            Some(BitVec::wrapping_from_u64(w, xv))
                        }
                        SymbolKey::Str(s) if s.as_ref() == "y" => {
                            Some(BitVec::wrapping_from_u64(w, yv))
                        }
                        SymbolKey::Str(s) if s.as_ref() == "b" => {
                            Some(BitVec::wrapping_from_u64(w, bv))
                        }
                        _ => Some(BitVec::zero(w)),
                    });
                    assert_eq!(
                        cx.eval(&[q], &env).unwrap(),
                        cx.eval(&[min_q], &env).unwrap()
                    );
                }
            }
        }
    }
}
