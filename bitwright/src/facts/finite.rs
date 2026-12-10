//! Bounded disjunctions for selectors and the scalar operations that decode their values.

use std::collections::BTreeSet;
use std::rc::Rc;

use super::{Context, Facts, IdMap, OpCode};
use crate::BitVec;

type Values = Rc<[BitVec]>;
pub(crate) const MAX_VALUES: usize = 256;

struct Search<'a> {
    cx: &'a Context,
    scoped: bool,
    left: usize,
    limit: usize,
    memo: IdMap<u32, Values>,
}

impl Search<'_> {
    fn spend(&mut self, work: usize) -> Option<()> {
        self.left = self.left.checked_sub(work)?;
        Some(())
    }

    fn facts(&self, id: u32) -> Option<Facts> {
        if self.scoped
            && let Some((f, _)) = self.cx.facts.overlay.get(id, self.cx.width_of(id))
        {
            return Some(f);
        }
        self.cx.cached_facts(id)
    }

    fn condition(&self, id: u32) -> Option<bool> {
        self.cx
            .const_val(id)
            .or_else(|| self.facts(id)?.as_constant())
            .map(|v| !v.is_zero())
    }

    fn values(&mut self, id: u32, depth: u8) -> Option<Values> {
        if let Some(v) = self.memo.get(&id) {
            return Some(Rc::clone(v));
        }
        self.spend(1)?;
        let depth = depth.checked_sub(1)?;
        let n = self.cx.node(id);
        let facts = self.facts(id);
        let vals: Values = if let Some(k) = self.cx.const_val(id).or_else(|| facts?.as_constant()) {
            Rc::from([k])
        } else if n.op == OpCode::Select {
            self.alternatives(id, facts, depth)?
        } else if !has_select(self.cx, id) {
            // A small range or bit mask can supply the other operand of a decoder.
            // Charge the maximum number of candidates Facts may scan.
            self.spend(64)?;
            facts?.enumerate_values(16)?.into()
        } else if n.op.as_un().is_some()
            || matches!(n.op, OpCode::Zext | OpCode::Sext | OpCode::Extract)
        {
            let a = self.values(n.a, depth)?;
            self.spend(a.len())?;
            let mut out = BTreeSet::new();
            for v in a.iter() {
                out.insert(self.cx.eval_node(id, |_| *v, |_, _| None).ok()?);
            }
            self.collect(out)?
        } else if n.op.as_bin().is_some() || n.op.as_cmp().is_some() || n.op == OpCode::Concat {
            let (a, b) = (self.cx.node(n.a), self.cx.node(n.b));
            let mut out = BTreeSet::new();
            if a.op == OpCode::Select && b.op == OpCode::Select && a.a == b.a {
                // Both operands follow the same guard. Cross-arm pairs are unreachable.
                let guard = self.condition(a.a);
                if guard != Some(false) {
                    self.pairs(id, a.b, b.b, depth, facts, &mut out)?;
                }
                if guard != Some(true) {
                    self.pairs(id, a.c, b.c, depth, facts, &mut out)?;
                }
            } else {
                self.pairs(id, n.a, n.b, depth, facts, &mut out)?;
            }
            self.collect(out)?
        } else {
            return None;
        };
        self.memo.insert(id, Rc::clone(&vals));
        Some(vals)
    }

    // Collect a tree of choices in one set. A linear dispatcher should neither copy
    // every suffix of its target list nor use a recursion frame for each target.
    fn alternatives(&mut self, root: u32, facts: Option<Facts>, depth: u8) -> Option<Values> {
        let mut pending = vec![root];
        let mut seen = IdMap::default();
        let mut out = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if seen.insert(id, ()).is_some() {
                continue;
            }
            self.spend(1)?;
            let n = self.cx.node(id);
            let scoped_inner = self.scoped
                && id != root
                && n.op == OpCode::Select
                && self
                    .cx
                    .facts
                    .overlay
                    .get(id, self.cx.width_of(id))
                    .is_some_and(|(_, rel)| !rel.is_none());
            if n.op == OpCode::Select && !scoped_inner && !self.memo.contains_key(&id) {
                if let Some(k) = self.facts(id).and_then(|f| f.as_constant()) {
                    if facts.is_none_or(|f| f.contains(&k)) {
                        out.insert(k);
                    }
                } else {
                    let guard = self.condition(n.a);
                    if guard != Some(false) {
                        pending.push(n.b);
                    }
                    if guard != Some(true) {
                        pending.push(n.c);
                    }
                }
            } else {
                let values = self.values(id, depth)?;
                self.spend(values.len())?;
                out.extend(
                    values
                        .iter()
                        .copied()
                        .filter(|v| facts.is_none_or(|f| f.contains(v))),
                );
            }
            if out.len() > self.limit {
                return None;
            }
        }
        self.collect(out)
    }

    fn pairs(
        &mut self,
        id: u32,
        a: u32,
        b: u32,
        depth: u8,
        facts: Option<Facts>,
        out: &mut BTreeSet<BitVec>,
    ) -> Option<()> {
        let lhs = self.values(a, depth)?;
        let rhs = self.values(b, depth)?;
        self.spend(if a == b {
            lhs.len()
        } else {
            lhs.len() * rhs.len()
        })?;
        let first = self.cx.node(id).a;
        for x in lhs.iter() {
            let ys = if a == b {
                std::slice::from_ref(x)
            } else {
                &rhs[..]
            };
            for y in ys {
                let v = self
                    .cx
                    .eval_node(id, |c| if c == first { *x } else { *y }, |_, _| None)
                    .ok()?;
                if facts.is_none_or(|f| f.contains(&v)) {
                    out.insert(v);
                    if out.len() > self.limit {
                        return None;
                    }
                }
            }
        }
        Some(())
    }

    fn collect(&self, set: BTreeSet<BitVec>) -> Option<Values> {
        (set.len() <= self.limit).then(|| set.into_iter().collect())
    }
}

fn has_select(cx: &Context, id: u32) -> bool {
    cx.meta[id as usize].ops & (1u128 << OpCode::Select as u8) != 0
}

/// Every feasible value is included. A cutoff discards the whole partial answer.
pub(crate) fn candidates(
    cx: &Context,
    id: u32,
    facts: Facts,
    scoped: bool,
    limit: u32,
) -> Option<Vec<BitVec>> {
    let mut budget = cx.config().fact_work;
    candidates_with_work(cx, id, facts, scoped, limit, &mut budget)
}

pub(super) fn candidates_with_work(
    cx: &Context,
    id: u32,
    facts: Facts,
    scoped: bool,
    limit: u32,
    remaining: &mut u32,
) -> Option<Vec<BitVec>> {
    if limit == 0 || !has_select(cx, id) {
        return None;
    }
    let budget = (*remaining).min(cx.config().fact_work).min(4096);
    let mut search = Search {
        cx,
        scoped,
        left: budget as usize,
        limit: (limit as usize).clamp(16, MAX_VALUES),
        memo: IdMap::default(),
    };
    let vals = search.values(id, 48);
    *remaining -= budget - search.left as u32;
    let vals = vals?;
    let out: Vec<_> = vals.iter().copied().filter(|v| facts.contains(v)).collect();
    (out.len() <= limit as usize).then_some(out)
}
