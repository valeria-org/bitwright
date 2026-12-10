//! Facts and operand relations that hold on one path through a selector tree.

use super::backward::backward;
use super::constraint::worlds;
use super::{CmpOp, Context, Facts, IdMap, TOp};
use crate::{BitVec, Width};

#[derive(Default)]
pub(super) struct Bounds {
    pub(super) facts: IdMap<u32, Facts>,
    // Store each pair in ascending node order. The mask describes both signed
    // and unsigned order, including their common equality case.
    orders: IdMap<(u32, u32), u8>,
}

impl Bounds {
    pub(super) fn subjects(&self) -> impl Iterator<Item = u32> + '_ {
        self.facts
            .keys()
            .copied()
            .chain(self.orders.keys().flat_map(|&(a, b)| [a, b]))
    }

    pub(super) fn decide(&self, op: CmpOp, a: u32, b: u32) -> Option<bool> {
        let mask = if a == b {
            worlds::holding(CmpOp::Eq)
        } else if a < b {
            *self.orders.get(&(a, b))?
        } else {
            worlds::swap(*self.orders.get(&(b, a))?)
        };
        worlds::decide(mask, op)
    }

    fn record_order(&mut self, op: CmpOp, a: u32, b: u32, truth: bool) -> Option<()> {
        let holds = worlds::holding(op);
        let mask = if truth { holds } else { worlds::ALL & !holds };
        let (key, mask) = if a <= b {
            ((a, b), mask)
        } else {
            ((b, a), worlds::swap(mask))
        };
        let old = self.orders.entry(key).or_insert(worlds::ALL);
        *old &= mask;
        (*old != 0).then_some(())
    }
}

/// Backward transfer through the guard and expressions it narrows. Every fact
/// derived so far holds on this path even when optional propagation stops early.
pub(super) fn bounds(
    cx: &Context,
    path: &[(u32, bool)],
    facts: impl Fn(u32) -> Option<Facts>,
    left: &mut usize,
) -> Option<Bounds> {
    let base = |c| {
        facts(c)
            .or_else(|| cx.const_val(c).map(|k| Facts::constant(&k)))
            .unwrap_or_else(|| Facts::top(cx.width_of(c)))
    };
    let mut bounds = Bounds::default();
    let mut pending = Vec::new();
    for &(id, truth) in path {
        let guard = Facts::constant(&BitVec::from_bool(truth));
        if let Some(previous) = bounds.facts.insert(id, guard) {
            previous.meet(&guard)?;
        }
        pending.push(id);
    }
    // A long decoder inside a guard must leave room for the actual target
    // search. Stopping here drops further refinements, never a feasible value.
    for _ in 0..(*left).min(32) {
        let Some(id) = pending.pop() else { break };
        *left -= 1;
        let node = cx.node(id);
        let result = bounds.facts[&id];
        let op = cx.top_of(id);
        if matches!(op, TOp::Top(_) | TOp::Const(_) | TOp::Fp(_)) {
            continue;
        }
        if let TOp::Cmp(cmp) = op
            && let Some(v) = result.as_constant()
        {
            bounds.record_order(cmp, node.a, node.b, !v.is_zero())?;
        }
        let mut current = [Facts::top(Width::W1); 3];
        for (f, child) in current.iter_mut().zip(node.children()) {
            *f = bounds
                .facts
                .get(&child)
                .copied()
                .unwrap_or_else(|| base(child));
        }
        let refined = backward(&op, &result, &current.each_ref()[..node.op.arity()])?;
        for ((child, old), restriction) in node.children().zip(current).zip(refined) {
            if let Some(f) = restriction {
                let old = bounds.facts.get(&child).copied().unwrap_or(old);
                let new = old.meet(&f)?;
                if old != new {
                    bounds.facts.insert(child, new);
                    if cx.node(child).op.arity() != 0 {
                        pending.push(child);
                    }
                }
            }
        }
    }
    Some(bounds)
}

#[cfg(test)]
mod tests;
