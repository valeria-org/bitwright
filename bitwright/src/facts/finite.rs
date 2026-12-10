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
        if self.decisions().contains(&(guard, truth)) {
            return self;
        }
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
    bounds: IdMap<Path, super::guarded::Bounds>,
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

    fn path_bounds(&mut self, path: Path) -> &super::guarded::Bounds {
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

    fn recorded_condition(&self, id: u32, path: Path) -> Option<bool> {
        for &(guard, truth) in path.decisions().iter().rev() {
            if id == guard {
                return Some(truth);
            }
            if complementary_conds(self.cx, id, guard) {
                return Some(!truth);
            }
        }
        None
    }

    fn condition(&mut self, id: u32, path: Path) -> Option<bool> {
        if let Some(truth) = self.recorded_condition(id, path) {
            return Some(truth);
        }
        if let Some(k) = self
            .cx
            .const_val(id)
            .or_else(|| facts_at(self.cx, self.scoped, id)?.as_constant())
        {
            return Some(!k.is_zero());
        }
        if !path
            .decisions()
            .iter()
            .any(|&(g, _)| self.may_share_inputs(id, g))
        {
            return None;
        }
        self.spend(1)?;
        let (cx, scoped) = (self.cx, self.scoped);
        let bounds = self.path_bounds(path);
        if let Some(k) = bounds.facts.get(&id).and_then(Facts::as_constant) {
            return Some(!k.is_zero());
        }
        let n = cx.node(id);
        let op = n.op.as_cmp()?;
        if let Some(truth) = bounds.decide(op, n.a, n.b) {
            return Some(truth);
        }
        let f = |i| {
            bounds
                .facts
                .get(&i)
                .copied()
                .or_else(|| facts_at(cx, scoped, i))
        };
        super::decide_cmp(op, &f(n.a)?, &f(n.b)?)
    }

    // Keep guards connected to this value, including indirect connections:
    // a bound on x can refine y through x == y. Compute and cache under the
    // same widened path, so another visit can safely reuse it.
    fn relevant_path(&self, id: u32, path: Path) -> Path {
        if path.len == 0 {
            return path;
        }
        let mut inputs = self.inputs(id);
        let mut kept = 0u8;
        loop {
            let before = kept;
            for (i, &(guard, _)) in path.decisions().iter().enumerate() {
                if kept & (1 << i) == 0 {
                    let other = self.inputs(guard);
                    if inputs.may_overlap(other) {
                        kept |= 1 << i;
                        inputs = inputs.union(other);
                    }
                }
            }
            if kept.count_ones() as usize == path.len {
                return path;
            }
            if kept == before {
                break;
            }
        }
        let mut result = Path::default();
        for (i, &(guard, truth)) in path.decisions().iter().enumerate() {
            if kept & (1 << i) != 0 {
                result = result.with(guard, truth);
            }
        }
        result
    }

    fn inputs(&self, id: u32) -> super::Inputs {
        self.cx.facts.base.inputs(id, self.cx.wid(id))
    }

    fn may_share_inputs(&self, a: u32, b: u32) -> bool {
        self.inputs(a).may_overlap(self.inputs(b))
    }

    fn values(&mut self, id: u32, depth: u8, path: Path) -> Option<Values> {
        self.spend(1)?;
        let path = self.relevant_path(id, path);
        if let Some(v) = self.memo.get(&(id, path)) {
            return Some(Rc::clone(v));
        }
        let depth = depth.checked_sub(1)?;
        let n = self.cx.node(id);
        let facts = facts_at(self.cx, self.scoped, id);
        let constant = self
            .cx
            .const_val(id)
            .or_else(|| facts?.as_constant())
            .or_else(|| {
                if n.width == 1 {
                    self.recorded_condition(id, path).map(BitVec::from_bool)
                } else {
                    None
                }
            });
        let vals: Values = if let Some(k) = constant {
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
    // it. Height and the cached opcode mask are independent of creation order.
    fn scalar(&mut self, id: u32, facts: Option<Facts>, depth: u8, path: Path) -> Option<Values> {
        if path.len != 0 {
            let cx = self.cx;
            let bounds = self.path_bounds(path);
            let own = bounds.facts.get(&id).copied();
            let meta = cx.meta[id as usize];
            let below = bounds.subjects().any(|bound| {
                cx.meta[bound as usize].height < meta.height
                    && !cx.is_const(bound)
                    && meta.ops & (1u128 << cx.node(bound).op as u8) != 0
            });
            if let Some(f) = own
                && let Some(values) = f.enumerate_with_work(self.limit as u32, &mut self.left)
            {
                return Some(values.into());
            }
            if below && let Some(values) = self.decode(id, facts, depth, path) {
                return Some(values);
            }
        }
        Some(
            facts?
                .enumerate_with_work(self.limit as u32, &mut self.left)?
                .into(),
        )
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
            self.pairs(id, depth, path, facts.as_ref(), &mut out, MAX_GUARDS)?;
        } else {
            return None;
        }
        self.collect(out)
    }

    fn shared_guard(&mut self, a: u32, b: u32, path: Path) -> Option<u32> {
        if a == b
            || self.cx.is_const(a)
            || self.cx.is_const(b)
            || !(has_select(self.cx, a) || has_select(self.cx, b))
            || !self.may_share_inputs(a, b)
        {
            return None;
        }
        let x = self.driving_guard(a, path);
        if x.is_some_and(|g| self.is_guard_value(b, g)) {
            return x;
        }
        let y = self.driving_guard(b, path)?;
        if self.is_guard_value(a, y) {
            return Some(y);
        }
        let x = x?;
        if x == y || complementary_conds(self.cx, x, y) {
            return Some(x);
        }
        // A decision on x < k can also settle x < j on one side of the split.
        // Sharing an operand justifies trying x. The path facts then decide y.
        let (p, q) = (self.cx.node(x), self.cx.node(y));
        p.op.as_cmp()?;
        q.op.as_cmp()?;
        [p.a, p.b]
            .iter()
            .any(|&v| (v == q.a || v == q.b) && !self.cx.is_const(v))
            .then_some(x)
    }

    // A selector inside the guard can drive the Boolean's own computation.
    // Check the Boolean used as data before looking through it for that selector.
    fn is_guard_value(&self, id: u32, guard: u32) -> bool {
        let n = self.cx.node(id);
        let bit = if matches!(n.op, OpCode::Zext | OpCode::Sext) {
            n.a
        } else {
            id
        };
        self.cx.wid(bit) == 1 && (bit == guard || complementary_conds(self.cx, bit, guard))
    }

    // Follow decisions already made on this path and look through short decoders.
    // A one-bit arithmetic input can be the very condition used by the other side.
    fn driving_guard(&mut self, mut id: u32, path: Path) -> Option<u32> {
        for _ in 0..12 {
            self.spend(1)?;
            let n = self.cx.node(id);
            if n.op == OpCode::Select {
                match self.condition(n.a, path) {
                    Some(truth) => id = if truth { n.b } else { n.c },
                    None => return Some(n.a),
                }
                continue;
            }
            if self.cx.is_const(id) || n.op.is_array_sort() {
                return None;
            }
            let selects = has_select(self.cx, id);
            if !selects && n.width == 1 {
                return self.condition(id, path).is_none().then_some(id);
            }
            let mut children = n.children().filter(|&c| {
                if selects {
                    has_select(self.cx, c)
                } else {
                    !self.cx.is_const(c)
                }
            });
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
            let n = self.cx.node(id);
            // A shared selector can be reached along exponentially many paths.
            // After two distinct incoming contexts, evaluate it once under just
            // the decisions that hold for the entire walk.
            if n.op == OpCode::Select && contexts.get(&id) == Some(&2) {
                path = entry_path;
                filter = 0;
            }
            path = self.relevant_path(id, path);
            if seen.insert((id, path, filter), ()).is_some() {
                continue;
            }
            // Each paid selector visit enqueues at most two edges, including
            // edges to an already visited arm.
            self.spend(1)?;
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
                        Some(truth) => {
                            let arm = if truth { n.b } else { n.c };
                            pending.push((arm, path.with(n.a, truth), filter));
                        }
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
        facts: Option<&Facts>,
        out: &mut BTreeSet<BitVec>,
        splits_left: usize,
    ) -> Option<()> {
        let n = self.cx.node(id);
        let (a, b) = (self.selected(n.a, path), self.selected(n.b, path));
        if splits_left > 0
            && let Some(g) = self.shared_guard(a, b, path)
        {
            for truth in [true, false] {
                self.pairs(id, depth, path.with(g, truth), facts, out, splits_left - 1)?;
            }
            return Some(());
        }
        let diagonal = a == b
            || (path.len != 0
                && !self.cx.is_const(a)
                && !self.cx.is_const(b)
                && self.path_bounds(path).decide(crate::ops::CmpOp::Eq, a, b) == Some(true));
        if diagonal {
            // These operators have a constant diagonal even when the operand
            // domain is too large to enumerate. Remainder is zero at (0,0) too.
            let constant = match n.op {
                OpCode::Sub | OpCode::Xor | OpCode::URem | OpCode::SRem => {
                    Some(BitVec::zero(self.cx.width_of(id)))
                }
                OpCode::Eq | OpCode::Ule | OpCode::Sle => Some(BitVec::from_bool(true)),
                OpCode::Ne | OpCode::Ult | OpCode::Slt => Some(BitVec::from_bool(false)),
                _ => None,
            };
            if let Some(v) = constant {
                self.spend(1)?;
                if facts.is_none_or(|f| f.contains(&v)) {
                    out.insert(v);
                }
                return (out.len() <= self.limit).then_some(());
            }
        }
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
