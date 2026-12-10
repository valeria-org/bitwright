//! Bounded disjunctions for selectors and the scalar operations that decode their values.

use std::collections::BTreeSet;
use std::rc::Rc;

use super::{Context, Facts, IdMap, OpCode};
use crate::BitVec;
use crate::expr::complementary_conds;

type Values = Rc<[BitVec]>;
pub(crate) const MAX_VALUES: usize = 256;

// Forgetting older decisions widens a path. Keeping only a few bounds limits the
// number of contexts a shared selector can be evaluated in.
const MAX_GUARDS: usize = 4;
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
struct Path {
    guards: [(u32, bool); MAX_GUARDS],
    len: usize,
}

impl Path {
    fn decisions(&self) -> &[(u32, bool)] {
        &self.guards[..self.len]
    }

    fn with(mut self, guard: u32, truth: bool) -> Self {
        if self.len == MAX_GUARDS {
            self.guards.rotate_left(1);
        } else {
            self.len += 1;
        }
        self.guards[self.len - 1] = (guard, truth);
        self
    }
}

struct Search<'a> {
    cx: &'a Context,
    scoped: bool,
    left: usize,
    limit: usize,
    memo: IdMap<(u32, Path), Values>,
    bounds: IdMap<Path, IdMap<u32, Facts>>,
}

fn facts_at(cx: &Context, scoped: bool, id: u32) -> Option<Facts> {
    if scoped && let Some((f, _)) = cx.facts.overlay.get(id, cx.width_of(id)) {
        return Some(f);
    }
    cx.cached_facts(id)
}

impl Search<'_> {
    fn spend(&mut self, work: usize) -> Option<()> {
        self.left = self.left.checked_sub(work)?;
        Some(())
    }

    fn path_bounds(&mut self, path: Path) -> &IdMap<u32, Facts> {
        self.bounds.entry(path).or_insert_with(|| {
            super::guarded::bounds(
                self.cx,
                path.decisions(),
                |c| facts_at(self.cx, self.scoped, c),
                &mut self.left,
            )
            .unwrap_or_default()
        })
    }

    fn condition(&mut self, id: u32, path: Path) -> Option<bool> {
        for &(guard, truth) in path.decisions().iter().rev() {
            if id == guard {
                return Some(truth);
            }
            if complementary_conds(self.cx, id, guard) {
                return Some(!truth);
            }
        }
        if let Some(k) = self
            .cx
            .const_val(id)
            .or_else(|| facts_at(self.cx, self.scoped, id)?.as_constant())
        {
            return Some(!k.is_zero());
        }
        let n = self.cx.node(id);
        let op = n.op.as_cmp()?;
        // Only ask for path-local bounds when an earlier comparison tested an
        // operand of this one. Independent selector guards need no fact work.
        if !path.decisions().iter().any(|&(guard, _)| {
            let g = self.cx.node(guard);
            g.op.as_cmp().is_some()
                && [n.a, n.b]
                    .iter()
                    .any(|&v| (v == g.a || v == g.b) && !self.cx.is_const(v))
        }) {
            return None;
        }
        self.spend(1)?;
        let (cx, scoped) = (self.cx, self.scoped);
        let bounds = self.path_bounds(path);
        let f = |i| bounds.get(&i).copied().or_else(|| facts_at(cx, scoped, i));
        super::decide_cmp(op, &f(n.a)?, &f(n.b)?)
    }

    fn values(&mut self, id: u32, depth: u8, path: Path) -> Option<Values> {
        self.spend(1)?;
        if let Some(v) = self.memo.get(&(id, path)) {
            return Some(Rc::clone(v));
        }
        let depth = depth.checked_sub(1)?;
        let n = self.cx.node(id);
        let facts = facts_at(self.cx, self.scoped, id);
        let vals: Values = if let Some(k) = self.cx.const_val(id).or_else(|| facts?.as_constant()) {
            Rc::from([k])
        } else if n.op == OpCode::Select {
            self.alternatives(id, facts, depth, path)?
        } else if !has_select(self.cx, id) {
            self.scalar(id, facts, depth, path)?
        } else {
            self.decode(id, facts, depth, path)?
        };
        self.memo.insert((id, path), Rc::clone(&vals));
        Some(vals)
    }

    // Skip a selector-free decoder when none of the narrowed nodes can occur in
    // it. Both node order and the cached subtree opcode mask are cheap to test.
    fn scalar(&mut self, id: u32, facts: Option<Facts>, depth: u8, path: Path) -> Option<Values> {
        if path.len != 0 {
            let cx = self.cx;
            let bounds = self.path_bounds(path);
            let own = bounds.get(&id).copied();
            let ops = cx.meta[id as usize].ops;
            let below = bounds
                .keys()
                .any(|&bound| bound < id && ops & (1u128 << cx.node(bound).op as u8) != 0);
            if let Some(f) = own
                && let Some(values) = f.enumerate_with_work(self.limit as u32, &mut self.left)
            {
                return Some(values.into());
            }
            if below && let Some(values) = self.decode(id, facts, depth, path) {
                return Some(values);
            }
        }
        Some(facts?.enumerate_with_work(16, &mut self.left)?.into())
    }

    fn decode(&mut self, id: u32, facts: Option<Facts>, depth: u8, path: Path) -> Option<Values> {
        let n = self.cx.node(id);
        let mut out = BTreeSet::new();
        if n.op.as_un().is_some() || matches!(n.op, OpCode::Zext | OpCode::Sext | OpCode::Extract) {
            let a = self.values(n.a, depth, path)?;
            self.spend(a.len())?;
            for v in a.iter() {
                out.insert(self.cx.eval_node(id, |_| *v, |_, _| None).ok()?);
            }
        } else if n.op.as_bin().is_some() || n.op.as_cmp().is_some() || n.op == OpCode::Concat {
            if let Some(g) = self.shared_guard(n.a, n.b)
                && self.condition(g, path).is_none()
            {
                for truth in [true, false] {
                    self.pairs(id, depth, path.with(g, truth), facts, &mut out)?;
                }
            } else {
                self.pairs(id, depth, path, facts, &mut out)?;
            }
        } else {
            return None;
        }
        self.collect(out)
    }

    fn shared_guard(&mut self, a: u32, b: u32) -> Option<u32> {
        if a == b || !has_select(self.cx, a) || !has_select(self.cx, b) {
            return None;
        }
        let x = self.driving_guard(a)?;
        let y = self.driving_guard(b)?;
        (x == y || complementary_conds(self.cx, x, y)).then_some(x)
    }

    // Follow a short decoder with one selector-bearing input per operation. Two
    // different such decoders may still choose their inputs with the same guard.
    fn driving_guard(&mut self, mut id: u32) -> Option<u32> {
        for _ in 0..12 {
            self.spend(1)?;
            let n = self.cx.node(id);
            if n.op == OpCode::Select {
                return Some(n.a);
            }
            let mut children = n.children().filter(|&c| has_select(self.cx, c));
            id = children.next()?;
            if children.any(|c| c != id) {
                return None;
            }
        }
        None
    }

    fn alternatives(
        &mut self,
        root: u32,
        facts: Option<Facts>,
        depth: u8,
        path: Path,
    ) -> Option<Values> {
        // A selected value must satisfy all scoped filters above it. Carry their
        // intersection by index so long selector chains stay iterative.
        let mut filters = vec![facts];
        let entry_path = path;
        let mut pending = vec![(root, path, 0usize)];
        let mut seen = IdMap::default();
        let mut contexts = IdMap::default();
        let mut out = BTreeSet::new();
        while let Some((id, mut path, mut filter)) = pending.pop() {
            self.spend(1)?;
            let n = self.cx.node(id);
            // A shared selector can be reached along exponentially many paths.
            // After two distinct incoming contexts, evaluate it once under just
            // the decisions that hold for the entire walk.
            if n.op == OpCode::Select && contexts.get(&id) == Some(&2) {
                path = entry_path;
                filter = 0;
            }
            if seen.insert((id, path, filter), ()).is_some() {
                continue;
            }
            if n.op == OpCode::Select {
                let count = contexts.entry(id).or_insert(0_u8);
                *count = (*count + 1).min(2);
                let inner = facts_at(self.cx, self.scoped, id);
                if let Some(k) = inner.and_then(|f| f.as_constant()) {
                    if filters[filter].is_none_or(|f| f.contains(&k)) {
                        out.insert(k);
                    }
                } else {
                    if self.scoped
                        && id != root
                        && let Some(inner) = inner
                    {
                        let combined = match filters[filter] {
                            Some(f) => f.meet(&inner),
                            None => Some(inner),
                        };
                        if combined.is_none() {
                            continue;
                        }
                        if combined != filters[filter] {
                            filter = filters.len();
                            filters.push(combined);
                        }
                    }
                    match self.condition(n.a, path) {
                        Some(truth) => pending.push((if truth { n.b } else { n.c }, path, filter)),
                        None => {
                            pending.push((n.b, path.with(n.a, true), filter));
                            pending.push((n.c, path.with(n.a, false), filter));
                        }
                    }
                }
            } else {
                let values = self.values(id, depth, path)?;
                self.spend(values.len())?;
                out.extend(
                    values
                        .iter()
                        .copied()
                        .filter(|v| filters[filter].is_none_or(|f| f.contains(v))),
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
        depth: u8,
        path: Path,
        facts: Option<Facts>,
        out: &mut BTreeSet<BitVec>,
    ) -> Option<()> {
        let n = self.cx.node(id);
        let diagonal = n.a == n.b || self.selected(n.a, path) == self.selected(n.b, path);
        let lhs = self.values(n.a, depth, path)?;
        let rhs = if diagonal {
            Rc::clone(&lhs)
        } else {
            self.values(n.b, depth, path)?
        };
        for x in lhs.iter() {
            let ys = if diagonal {
                std::slice::from_ref(x)
            } else {
                &rhs[..]
            };
            for y in ys {
                self.spend(1)?;
                let v = self
                    .cx
                    .eval_node(id, |c| if c == n.a { *x } else { *y }, |_, _| None)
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

    // Two distinct selectors can resolve to the very same expression on this path.
    fn selected(&mut self, mut id: u32, path: Path) -> u32 {
        for _ in 0..MAX_GUARDS {
            let n = self.cx.node(id);
            if n.op != OpCode::Select {
                break;
            }
            match self.condition(n.a, path) {
                Some(true) => id = n.b,
                Some(false) => id = n.c,
                None => break,
            }
        }
        id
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
    scope: Option<&super::Assumptions>,
    limit: u32,
) -> Option<Vec<BitVec>> {
    let mut budget = cx.config().fact_work;
    let scoped = scope.is_some() && scope == cx.facts.overlay_key.as_ref();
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
        bounds: IdMap::default(),
    };
    let vals = search.values(id, 48, Path::default());
    *remaining -= budget - search.left as u32;
    let vals = vals?;
    let out: Vec<_> = vals.iter().copied().filter(|v| facts.contains(v)).collect();
    (out.len() <= limit as usize).then_some(out)
}

#[cfg(test)]
mod tests;
