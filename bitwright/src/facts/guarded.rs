//! Facts and operand relations that hold on one path through a selector tree.

use super::backward::{Preimage, backward, odd_product};
use super::constraint::{Env, worlds};
use super::{CmpOp, Context, Facts, IdMap, TOp};
use crate::{BitVec, Width};

#[derive(Default)]
pub(super) struct Bounds<'a> {
    facts: IdMap<u32, Facts>,
    // Store each pair in ascending node order. The mask describes both signed
    // and unsigned order, including their common equality case.
    orders: IdMap<(u32, u32), u8>,
    preimages: IdMap<u32, Preimage>,
    pub(super) infeasible: bool,
    env: Option<&'a Env>,
}

impl Bounds<'_> {
    fn representative(&self, id: u32) -> u32 {
        self.env.map_or(id, |env| env.find(id).0)
    }

    pub(super) fn fact(&self, id: u32) -> Option<Facts> {
        self.facts.get(&self.representative(id)).copied()
    }

    pub(super) fn preimage(&self, id: u32) -> Option<u32> {
        let rep = self.representative(id);
        self.preimages
            .get(&rep)
            .into_iter()
            .chain(self.env.and_then(|env| env.preimages.get(&rep)))
            .min()
            .map(|p| p.product)
    }

    pub(super) fn image_facts(&self, id: u32) -> Option<Facts> {
        let scoped = self.env.and_then(|env| {
            env.assumed
                .get(&id)
                .or_else(|| env.assumed.get(&self.representative(id)))
                .map(|&(f, _)| f)
        });
        match (self.fact(id), scoped) {
            (Some(local), Some(scoped)) => local.meet(&scoped),
            (local, scoped) => local.or(scoped),
        }
    }

    pub(super) fn subjects(&self) -> impl Iterator<Item = u32> + '_ {
        self.facts
            .keys()
            .copied()
            .chain(self.orders.keys().flat_map(|&(a, b)| [a, b]))
            .chain(self.preimages.keys().copied())
    }

    pub(super) fn may_occur_below(&self, cx: &Context, id: u32) -> bool {
        let meta = cx.meta[id as usize];
        self.subjects().any(|bound| {
            let rep = self.representative(bound);
            rep < id
                && (self.env.is_some_and(|env| env.has_equal_members(rep))
                    || (!cx.is_const(bound)
                        && cx.meta[bound as usize].height < meta.height
                        && meta.ops & (1u128 << cx.node(bound).op as u8) != 0))
        })
    }

    pub(super) fn decide(&self, op: CmpOp, a: u32, b: u32) -> Option<bool> {
        let (a, b) = (self.representative(a), self.representative(b));
        let mask = if a == b {
            worlds::holding(CmpOp::Eq)
        } else {
            let (lo, hi) = if a < b { (a, b) } else { (b, a) };
            let mask = self.orders.get(&(lo, hi)).copied().unwrap_or(worlds::ALL)
                & self
                    .env
                    .and_then(|e| e.relation(lo, hi))
                    .map_or(worlds::ALL, |(m, _)| m);
            if a < b { mask } else { worlds::swap(mask) }
        };
        worlds::decide(mask, op)
    }

    fn intersect_order(&mut self, a: u32, b: u32, mask: u8) -> Option<()> {
        if a == b {
            return (mask & worlds::holding(CmpOp::Eq) != 0).then_some(());
        }
        let (key, mut mask) = if a < b {
            ((a, b), mask)
        } else {
            ((b, a), worlds::swap(mask))
        };
        if let Some((m, _)) = self.env.and_then(|env| env.relation(key.0, key.1)) {
            mask &= m;
        }
        let old = self.orders.entry(key).or_insert(worlds::ALL);
        *old &= mask;
        (*old != 0).then_some(())
    }

    // Compose through one intermediate at a time. A cutoff retains the direct
    // edges and the implications already proved. Limit the graph itself as a
    // compound Boolean guard may expose many comparisons in one decision.
    fn close_orders(&mut self, left: &mut usize) -> Option<()> {
        if self.orders.len() < 2 || self.orders.len() > 8 || *left == 0 {
            return Some(());
        }
        let mut nodes: Vec<_> = self.orders.keys().flat_map(|&(a, b)| [a, b]).collect();
        nodes.sort_unstable();
        nodes.dedup();
        for mid in nodes {
            let edges: Vec<_> = self
                .orders
                .iter()
                .filter_map(|(&(a, b), &m)| {
                    if a == mid {
                        Some((b, m))
                    } else if b == mid {
                        Some((a, worlds::swap(m)))
                    } else {
                        None
                    }
                })
                .collect();
            for (i, &(a, ma)) in edges.iter().enumerate() {
                for &(b, mb) in &edges[..i] {
                    if *left == 0 {
                        return Some(());
                    }
                    *left -= 1;
                    let relation = worlds::compose(worlds::swap(ma), mb);
                    if relation != worlds::ALL {
                        self.intersect_order(a, b, relation)?;
                    }
                }
            }
        }
        Some(())
    }

    fn propagate(
        &mut self,
        cx: &Context,
        path: &[(u32, bool)],
        facts: impl Fn(u32) -> Option<Facts>,
        left: &mut usize,
    ) -> Option<()> {
        let base = |c| {
            facts(c)
                .or_else(|| cx.const_val(c).map(|k| Facts::constant(&k)))
                .unwrap_or_else(|| Facts::top(cx.width_of(c)))
        };
        let mut pending = Vec::new();
        // Revisit a transfer if a sibling guard later tightens one of its operands.
        let mut users = IdMap::<u32, Vec<u32>>::default();
        for &(id, truth) in path {
            let guard = Facts::constant(&BitVec::from_bool(truth));
            let rep = self.representative(id);
            self.fact(id).unwrap_or_else(|| base(id)).meet(&guard)?;
            self.facts.insert(rep, guard);
            pending.push(id);
        }
        while *left != 0 {
            let Some(id) = pending.pop() else { break };
            *left -= 1;
            let node = cx.node(id);
            let result = self.fact(id).expect("pending guard restriction");
            let op = cx.top_of(id);
            if matches!(op, TOp::Top(_) | TOp::Const(_) | TOp::Fp(_)) {
                continue;
            }
            if let TOp::Cmp(cmp) = op
                && let Some(v) = result.as_constant()
            {
                let holds = worlds::holding(cmp);
                let m = if v.is_zero() {
                    worlds::ALL & !holds
                } else {
                    holds
                };
                self.intersect_order(self.representative(node.a), self.representative(node.b), m)?;
            }
            if let Some((operand, _)) = odd_product(cx, id) {
                let rep = self.representative(operand);
                Preimage::new(id, &result).retain(&mut self.preimages, rep);
            }
            let mut current = [Facts::top(Width::W1); 3];
            for (f, child) in current.iter_mut().zip(node.children()) {
                let rep = self.representative(child);
                let parents = users.entry(rep).or_default();
                if !parents.contains(&id) {
                    parents.push(id);
                }
                *f = self.fact(child).unwrap_or_else(|| base(child));
            }
            let refined = backward(&op, &result, &current.each_ref()[..node.op.arity()])?;
            for ((child, old), restriction) in node.children().zip(current).zip(refined) {
                if let Some(f) = restriction {
                    let rep = self.representative(child);
                    let old = self.fact(child).unwrap_or(old);
                    let new = old.meet(&f)?;
                    if old != new {
                        self.facts.insert(rep, new);
                        for &parent in &users[&rep] {
                            if parent != id && !pending.contains(&parent) {
                                pending.push(parent);
                            }
                        }
                        if cx.node(child).op.arity() != 0 && !pending.contains(&child) {
                            pending.push(child);
                        }
                    }
                }
            }
        }
        self.close_orders(left)
    }
}

/// Backward transfer through the guard and expressions it narrows. Every fact
/// derived so far holds on this path even when optional propagation stops early.
pub(super) fn bounds<'a>(
    cx: &Context,
    path: &[(u32, bool)],
    env: Option<&'a Env>,
    facts: impl Fn(u32) -> Option<Facts>,
    left: &mut usize,
) -> Bounds<'a> {
    let budget = (*left).min(32);
    let mut remaining = budget;
    let mut bounds = Bounds {
        env,
        ..Default::default()
    };
    bounds.infeasible = bounds.propagate(cx, path, facts, &mut remaining).is_none();
    *left -= budget - remaining;
    bounds
}

#[cfg(test)]
mod tests;
