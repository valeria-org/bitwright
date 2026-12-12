//! Same-width word relations shared by passes and host rewrites.
//!
//! An edge certifies `(a ^ b) & mask == delta`. Chaining edges intersects their masks
//! and XORs their deltas. Independent paths can cover disjoint bits of a query. Only
//! paths that supplied bits contribute to the answer's reliance. No sampled candidate,
//! failed proof, or assumption local to a select arm enters this table.

use super::{Fin, Runner, Stop};
use crate::engine::budget::Counter;
use crate::expr::{Context, OpCode};
use crate::facts::known::{bv_and, bv_not, bv_or, bv_xor, leading_zeros, low_mask, trailing_zeros};
use crate::hash::IdMap;
use crate::{BinOp, BitVec};

const MAX_EDGES: usize = 1024;
const MAX_STEPS: usize = 64;

#[derive(Clone, Copy)]
struct Edge {
    ends: (u32, u32),
    mask: BitVec,
    delta: BitVec,
    proof: Fin,
}

#[derive(Default)]
pub(in crate::engine) struct Table {
    seeded: bool,
    edges: Vec<Edge>,
    by_node: IdMap<u32, Vec<usize>>,
    // Keep the fast path for full-word proofs even when the bounded graph fills.
    full: IdMap<(u32, u32), Fin>,
}

impl Table {
    pub(super) fn link(&mut self, a: u32, b: u32, mask: BitVec, delta: BitVec, proof: Fin) {
        if a == b || mask.is_zero() || self.edges.len() >= MAX_EDGES {
            return;
        }
        let index = self.edges.len();
        self.edges.push(Edge {
            ends: (a, b),
            mask,
            delta,
            proof,
        });
        self.by_node.entry(a).or_default().push(index);
        self.by_node.entry(b).or_default().push(index);
    }

    /// Keep a successful proof even if the rewrite that asked for it loses on cost.
    #[cfg(feature = "prove")]
    pub(super) fn record(&mut self, a: u32, b: u32, mask: BitVec, proof: Fin) {
        if mask.is_ones() {
            self.full.insert((a.min(b), a.max(b)), proof);
        }
        self.link(a, b, mask, BitVec::zero(mask.width()), proof);
    }
}

/// A slice returned to the original width agrees with its source wherever the
/// extracted bits land back at their original indices. No high bits are promised.
pub(in crate::engine) fn aligned_source(cx: &Context, x: u32, m: &BitVec) -> Option<u32> {
    let cast = cx.node(x);
    if !matches!(cast.op, OpCode::Zext | OpCode::Sext) {
        return None;
    }
    let slice = cx.node(cast.a);
    if slice.op != OpCode::Extract
        || cx.wid(slice.a) != cast.width
        || u32::from(cast.width) - leading_zeros(m) > u32::from(slice.width)
    {
        return None;
    }
    if slice.b == 0 {
        return Some(slice.a);
    }
    let shift = cx.node(slice.a);
    if !matches!(shift.op, OpCode::RotL | OpCode::RotR | OpCode::Shl) {
        return None;
    }
    let amount = cx.const_val(shift.b)?;
    let w = u32::from(cast.width);
    let aligned = if shift.op == OpCode::Shl {
        amount.to_u64()? == u64::from(slice.b)
    } else {
        let modulus = BitVec::wrapping_from_u64(amount.width(), u64::from(w));
        let k = BitVec::bin_unchecked(BinOp::URem, &amount, &modulus).to_u64()?;
        k == u64::from(if shift.op == OpCode::RotL {
            slice.b
        } else {
            w - slice.b
        })
    };
    aligned.then_some(shift.a)
}

fn seed(r: &mut Runner<'_, '_>, cx: &Context) -> Result<(), Stop> {
    let t = &mut r.relations;
    if t.seeded {
        return Ok(());
    }
    t.seeded = true;
    let Some(assumptions) = r.assumptions else {
        return Ok(());
    };
    let env = &assumptions.store.env;
    // Include backward-propagated constraints on XOR, e.g. (a ^ b) & K == D.
    // Walk the deterministic entry list once, bounded independently of path size.
    let entries = &assumptions.store.entries;
    let cost = env.slice_rels.len() + env.offset_rels.len() + entries.len().min(128);
    if cost != 0 {
        r.meter.charge(Counter::PassWork, cost as u64)?;
    }
    let mut add = |a, b, mask, delta, rel| {
        let (ra, fa) = env.find(a);
        let (rb, fb) = env.find(b);
        t.link(ra, rb, mask, delta, Fin::relying(rel | fa | fb));
    };
    for &(a, b, mask, delta, rel) in &env.slice_rels {
        add(a, b, mask, delta, rel);
    }
    // Addition of a multiple of 2^k preserves the bottom k bits, even on wrap.
    for &(a, b, offset, rel) in &env.offset_rels {
        let w = cx.width_of(a);
        add(
            a,
            b,
            low_mask(w, trailing_zeros(&offset)),
            BitVec::zero(w),
            rel,
        );
    }
    for &(expr, facts, rel) in entries.iter().take(128) {
        let n = cx.node(expr.index());
        if n.op == OpCode::Xor {
            let k = facts.known();
            let mask = bv_or(&k.known_zero(), &k.known_one());
            add(n.a, n.b, mask, k.known_one(), rel);
        }
    }
    Ok(())
}

/// Whole-word equality, including two identical projections of wider words.
pub(in crate::engine) fn compare(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    a: u32,
    b: u32,
) -> Result<Option<(bool, Fin)>, Stop> {
    let all = BitVec::ones(cx.width_of(a));
    if let Some((diff, fin)) = xor_on(r, cx, a, b, &all)? {
        return Ok(Some((diff.is_zero(), fin)));
    }
    Ok(None)
}

/// Known value of `(a ^ b) & m`. A miss, including the local search limit, is unknown.
pub(in crate::engine) fn xor_on(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    a: u32,
    b: u32,
    m: &BitVec,
) -> Result<Option<(BitVec, Fin)>, Stop> {
    let w = m.width();
    if cx.width_of(a) != w || cx.width_of(b) != w {
        return Ok(None);
    }
    if let Some(answer) = direct(r, cx, a, b, m)? {
        return Ok(Some(answer));
    }
    // Transport the demand through one matching pair of views. Use direct
    // queries below so the cost is bounded independently of expression depth.
    let (x, y) = (cx.node(a), cx.node(b));
    if matches!(x.op, OpCode::Zext | OpCode::Sext)
        && matches!(y.op, OpCode::Zext | OpCode::Sext)
        && cx.wid(x.a) == cx.wid(y.a)
    {
        let src = cx.width_of(x.a);
        let upper = u32::from(w.bits()) - leading_zeros(m) > u32::from(src.bits());
        if upper && x.op != y.op {
            return Ok(None);
        }
        let mut demand = m.trunc(src).map_err(|e| Stop::Error(e.into()))?;
        if upper && x.op == OpCode::Sext {
            demand = bv_or(&demand, &BitVec::smin(src));
        }
        if let Some((delta, fin)) = direct(r, cx, x.a, y.a, &demand)? {
            let wide = if x.op == OpCode::Sext {
                delta.sext(w)
            } else {
                delta.zext(w)
            }
            .map_err(|e| Stop::Error(e.into()))?;
            return Ok(Some((bv_and(&wide, m), fin)));
        }
    } else if x.op == y.op && x.op == OpCode::Extract && x.b == y.b && cx.wid(x.a) == cx.wid(y.a) {
        let wide = m
            .zext(cx.width_of(x.a))
            .map_err(|e| Stop::Error(e.into()))?;
        let demand = crate::facts::known::bv_shl(&wide, x.b);
        if let Some((delta, fin)) = direct(r, cx, x.a, y.a, &demand)? {
            let value = delta
                .extract(x.b as u16, w)
                .map_err(|e| Stop::Error(e.into()))?;
            return Ok(Some((value, fin)));
        }
    } else if x.op == y.op
        && matches!(x.op, OpCode::And | OpCode::Or)
        && let Some((left, mask)) = super::demanded::observed(cx, a)
        && let Some((right, other)) = super::demanded::observed(cx, b)
        && mask == other
    {
        return direct(r, cx, left, right, &bv_and(&mask, m));
    }
    Ok(None)
}

fn direct(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    a: u32,
    b: u32,
    m: &BitVec,
) -> Result<Option<(BitVec, Fin)>, Stop> {
    let w = m.width();
    let zero = BitVec::zero(w);
    if a == b || m.is_zero() {
        return Ok(Some((zero, Fin::FINAL)));
    }
    if let Some(&proof) = r.relations.full.get(&(a.min(b), a.max(b))) {
        return Ok(Some((zero, proof)));
    }
    let a = aligned_source(cx, a, m).unwrap_or(a);
    let b = aligned_source(cx, b, m).unwrap_or(b);
    if a == b {
        return Ok(Some((zero, Fin::FINAL)));
    }
    if let (Some(x), Some(y)) = (cx.const_val(a), cx.const_val(b)) {
        return Ok(Some((bv_and(&bv_xor(&x, &y), m), Fin::FINAL)));
    }
    if r.assumptions.is_none() && r.relations.edges.is_empty() {
        return Ok(None);
    }
    seed(r, cx)?;
    let t = &r.relations;
    let find = |x| {
        r.assumptions.map_or((x, Fin::FINAL), |s| {
            let (rep, rel) = s.store.env.find(x);
            (rep, Fin::relying(rel))
        })
    };
    let (a, fa) = find(a);
    let (b, fb) = find(b);
    if a == b {
        return Ok(Some((zero, fa.and(fb))));
    }
    if !t.by_node.contains_key(&a) || !t.by_node.contains_key(&b) {
        return Ok(None);
    }
    let mut pending = std::collections::VecDeque::from([(a, *m, zero, fa)]);
    let mut seen = IdMap::default();
    seen.insert(a, *m);
    let (mut need, mut value, mut proof) = (*m, zero, fb);
    let mut left = MAX_STEPS;
    while let Some((at, bits, delta, path)) = pending.pop_front() {
        for &idx in &t.by_node[&at] {
            if left == 0 {
                return Ok(None);
            }
            left -= 1;
            r.meter.charge(Counter::PassWork, 1)?;
            let e = &t.edges[idx];
            let to = if e.ends.0 == at { e.ends.1 } else { e.ends.0 };
            let mut active = bv_and(&bv_and(&bits, &e.mask), &need);
            if let Some(prior) = seen.get(&to) {
                active = bv_and(&active, &bv_not(prior));
            }
            if active.is_zero() {
                continue;
            }
            let diff = bv_and(&bv_xor(&delta, &e.delta), &active);
            let via = path.and(e.proof);
            if to == b {
                need = bv_xor(&need, &active);
                value = bv_or(&value, &diff);
                proof = proof.and(via);
                if need.is_zero() {
                    return Ok(Some((value, proof)));
                }
            } else {
                let visited = seen.entry(to).or_insert(zero);
                *visited = bv_or(visited, &active);
                pending.push_back((to, active, diff, via));
            }
        }
    }
    Ok(None)
}

/// XOR reads just its result bits. Subtraction reads the entire prefix through
/// the highest requested bit, including any possible borrow into that bit.
pub(super) fn constant_on(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    x: u32,
    mask: &BitVec,
) -> Result<Option<(BitVec, Fin)>, Stop> {
    let n = cx.node(x);
    match n.op {
        OpCode::Xor => xor_on(r, cx, n.a, n.b, mask),
        OpCode::Sub => {
            let prefix = low_mask(mask.width(), u32::from(n.width) - leading_zeros(mask));
            Ok(xor_on(r, cx, n.a, n.b, &prefix)?.filter(|(v, _)| v.is_zero()))
        }
        _ => Ok(None),
    }
}
