//! Bounded disjunctions for selectors and the native and host operations that decode them.

use std::collections::BTreeSet;
use std::rc::Rc;

use super::{Context, Facts, IdMap, Inputs, OpCode};
use crate::BitVec;
use crate::expr::complementary_conds;

mod table;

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
    equal_inputs: Inputs,
    preimage_inputs: Inputs,
    left: usize,
    speculative: Option<usize>,
    limit: usize,
    memo: IdMap<(u32, Path), Values>,
    images: crate::ext::Images,
    bounds: IdMap<Path, super::guarded::Bounds<'a>>,
}

fn facts_at(cx: &Context, scoped: bool, id: u32) -> Option<Facts> {
    if scoped && let Some((f, _)) = cx.facts.overlay.get(id, cx.width_of(id)) {
        return Some(f);
    }
    cx.cached_facts(id)
}

impl<'a> Search<'a> {
    fn spend(&mut self, work: usize) -> Option<()> {
        self.left = self.left.checked_sub(work)?;
        Some(())
    }

    fn path_bounds(&mut self, path: Path) -> &super::guarded::Bounds<'a> {
        self.bounds.entry(path).or_insert_with(|| {
            super::guarded::bounds(
                self.cx,
                path.decisions(),
                self.cx
                    .facts
                    .overlay_key
                    .as_ref()
                    .filter(|_| self.scoped)
                    .map(|a| &a.store.env),
                |c| facts_at(self.cx, self.scoped, c),
                &mut self.left,
            )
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

    // A true conjunction or false disjunction can itself force incompatible
    // comparisons, even when the arm is a constant with no shared inputs.
    fn feasible_arm(&mut self, guard: u32, truth: bool, path: Path) -> bool {
        if let Some(bounds) = self.bounds.get(&path) {
            return !bounds.infeasible;
        }
        let mut n = self.cx.node(guard);
        let mut truth = truth;
        if n.op == OpCode::Not {
            n = self.cx.node(n.a);
            truth = !truth;
        }
        !matches!((n.op, truth), (OpCode::And, true) | (OpCode::Or, false))
            || !self.path_bounds(path).infeasible
    }

    fn visit_arms(
        &mut self,
        node: crate::expr::Node,
        path: Path,
        mut visit: impl FnMut(u32, Path),
    ) {
        let known = self.condition(node.a, path);
        for (arm, truth) in [(node.b, true), (node.c, false)] {
            if known.is_some_and(|v| v != truth) {
                continue;
            }
            let next = path.with(node.a, truth);
            if self.feasible_arm(node.a, truth, next) {
                visit(arm, next);
            }
        }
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
        if let Some(k) = bounds.fact(id).and_then(|f| f.as_constant()) {
            return Some(!k.is_zero());
        }
        let n = cx.node(id);
        let op = n.op.as_cmp()?;
        if let Some(truth) = bounds.decide(op, n.a, n.b) {
            return Some(truth);
        }
        let f = |i| bounds.fact(i).or_else(|| facts_at(cx, scoped, i));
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
        let inputs = self.cx.facts.base.inputs(id, self.cx.wid(id));
        if inputs.may_overlap(self.equal_inputs) {
            inputs.union(self.equal_inputs)
        } else {
            inputs
        }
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

    fn scalar(&mut self, id: u32, facts: Option<Facts>, depth: u8, path: Path) -> Option<Values> {
        let scoped_product = self.preimage_inputs.may_overlap(self.inputs(id));
        let below = if path.len != 0 || scoped_product {
            if let Some(values) = self.preimage(id, path, facts) {
                return Some(values);
            }
            let cx = self.cx;
            let bounds = self.path_bounds(path);
            let below = bounds.may_occur_below(cx, id);
            let own = bounds.fact(id);
            if let Some(f) = own
                && let Some(values) = f.enumerate_with_work(self.limit as u32, &mut self.left)
            {
                return Some(values.into());
            }
            below
        } else {
            false
        };
        let structural = has_table_read(self.cx, id)
            || has_ext(self.cx, id)
            || (below && has_division(self.cx, id))
            || has_scoped_division(self.cx, self.scoped, id);
        if below || scoped_product || structural {
            // A membership collision can send every arm through an unrelated
            // decoder. Share a budget for unsuccessful refinements across arms:
            // one genuinely related decoder can still use it for a deep proof.
            if !structural
                && !self.inputs(id).exact_pair()
                && let Some(spare) = self.speculative
                && let Some(f) = facts
            {
                let scan = self.left.min(self.limit);
                let mut left = scan;
                let fallback = f.enumerate_with_work(self.limit as u32, &mut left);
                self.left -= scan - left;
                if let Some(fallback) = fallback {
                    let reserve = self.left.saturating_sub(spare);
                    self.left -= reserve;
                    let granted = self.left;
                    self.speculative = None;
                    let refined = (granted != 0)
                        .then(|| self.decode(id, facts, depth, path))
                        .flatten();
                    let spent = granted - self.left;
                    self.left += reserve;
                    self.speculative = Some(spare);
                    if let Some(values) = refined
                        && values.len() < fallback.len()
                    {
                        return Some(values);
                    }
                    self.speculative = Some(spare - spent);
                    return Some(fallback.into());
                }
            }
            if let Some(values) = self.decode(id, facts, depth, path) {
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
        if n.op == OpCode::ArrSelect {
            return self.table_read(n.a, n.b, depth, path);
        }
        if n.op.as_ext().is_some() {
            return self.extension(id, depth, path, facts.as_ref());
        }
        let mut out = BTreeSet::new();
        if n.op.as_un().is_some() || matches!(n.op, OpCode::Zext | OpCode::Sext | OpCode::Extract) {
            let a = self.values(n.a, depth, path)?;
            self.spend(a.len())?;
            for v in a.iter() {
                let result = self.cx.eval_node(id, |_| *v, |_, _| None).ok()?;
                if facts.is_none_or(|f| f.contains(&result)) {
                    out.insert(result);
                }
            }
        } else if n.op.as_bin().is_some() || n.op.as_cmp().is_some() || n.op == OpCode::Concat {
            self.pairs(id, depth, path, facts.as_ref(), &mut out, MAX_GUARDS)?;
        } else {
            return None;
        }
        self.collect(out)
    }

    // Split on shared decisions before taking the product of the remaining
    // argument covers. A product can add infeasible tuples, but it contains all
    // feasible ones. Never publish a prefix after a cutoff or a bad callback.
    fn extension(
        &mut self,
        id: u32,
        depth: u8,
        path: Path,
        facts: Option<&Facts>,
    ) -> Option<Values> {
        let cx = self.cx;
        let n = cx.node(id);
        let (arity, output) = n.op.as_ext()?;
        let op = cx.registry.as_deref()?.op_at(n.aux)?;
        if op.traits().opaque {
            return None;
        }
        self.spend(1)?;
        let args = &[n.a, n.b, n.c][..arity];
        let widths: Vec<_> = args.iter().map(|&a| cx.width_of(a)).collect();
        let sig = op.signature(&widths).ok()?;
        if sig.width(output)? != cx.width_of(id) {
            return None;
        }
        let mut out = BTreeSet::new();
        let mut pending = vec![(path, MAX_GUARDS)];
        while let Some((path, splits)) = pending.pop() {
            let mut selected = [0; 3];
            for (i, &a) in args.iter().enumerate() {
                selected[i] = self.selected(a, path);
            }
            if splits > 0
                && let Some(g) = (1..arity).find_map(|i| {
                    selected[..i]
                        .iter()
                        .find_map(|&a| self.shared_guard(a, selected[i], path))
                })
            {
                self.spend(1)?;
                for truth in [false, true] {
                    let branch = path.with(g, truth);
                    if self.feasible_arm(g, truth, branch) {
                        pending.push((branch, splits - 1));
                    }
                }
                continue;
            }

            // Repeated arguments, including arms known equal on this path,
            // share one choice. The three arguments can have different widths.
            enum Choice {
                Repeat(usize),
                Domain(Values),
            }
            let mut choices = Vec::with_capacity(arity);
            let mut count = 1usize;
            for (i, &arg) in args.iter().enumerate() {
                let same = (0..i).find(|&j| {
                    selected[i] == selected[j]
                        || ((path.len != 0 || self.scoped)
                            && widths[i] == widths[j]
                            && self.path_bounds(path).decide(
                                crate::CmpOp::Eq,
                                selected[i],
                                selected[j],
                            ) == Some(true))
                });
                if let Some(j) = same {
                    choices.push(Choice::Repeat(j));
                } else {
                    let domain = self.values(arg, depth, path)?;
                    count = count.checked_mul(domain.len())?;
                    choices.push(Choice::Domain(domain));
                }
            }
            if count > self.left {
                return None;
            }
            let mut tuple = [BitVec::from_bool(false); 3];
            for mut index in 0..count {
                self.spend(1)?;
                for (i, choice) in choices.iter().enumerate() {
                    tuple[i] = match choice {
                        Choice::Repeat(j) => tuple[*j],
                        Choice::Domain(domain) => {
                            let v = domain[index % domain.len()];
                            index /= domain.len();
                            v
                        }
                    };
                }
                let args = &tuple[..arity];
                let v = self.images.project(n.aux, args, output, || {
                    crate::ext::run_eval_at(op, &sig, args)
                })?;
                if facts.is_none_or(|f| f.contains(&v)) {
                    out.insert(v);
                    if out.len() > self.limit {
                        return None;
                    }
                }
            }
        }
        self.collect(out)
    }

    // Multiplication by an odd word permutes the residues modulo 2^width.
    // Its inverse preserves a small disjunction even if the candidates have
    // no common low bits to propagate through the ordinary facts domain.
    fn preimage(&mut self, id: u32, path: Path, facts: Option<Facts>) -> Option<Values> {
        let bounds = self.path_bounds(path);
        let product = bounds.preimage(id)?;
        let image = bounds.image_facts(product)?;
        let own = bounds.fact(id);
        let (_, factor) = super::backward::odd_product(self.cx, product)?;
        let mut values = image.enumerate_with_work(self.limit as u32, &mut self.left)?;
        self.spend(values.len())?;
        let inv = super::backward::odd_inverse(&factor);
        for value in &mut values {
            *value = BitVec::bin_unchecked(crate::BinOp::Mul, value, &inv);
        }
        values.retain(|v| own.is_none_or(|f| f.contains(v)) && facts.is_none_or(|f| f.contains(v)));
        values.sort_unstable();
        Some(values.into())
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
        if x.is_some_and(|g| self.is_guard_value(b, g) || self.guard_controls_scalar(g, b)) {
            return x;
        }
        let y = self.driving_guard(b, path);
        if y.is_some_and(|g| self.is_guard_value(a, g) || self.guard_controls_scalar(g, a)) {
            return y;
        }
        let (x, y) = (x?, y?);
        if x == y || complementary_conds(self.cx, x, y) {
            return Some(x);
        }
        // A decision on x < k can settle x < j, and an ordering of (x,y)
        // can settle another ordering of that pair. If only x is shared,
        // unconstrained y and z still allow all four truth combinations.
        let (p, q) = (self.cx.node(x), self.cx.node(y));
        p.op.as_cmp()?;
        q.op.as_cmp()?;
        for (u, v) in [(p.a, p.b), (p.b, p.a)] {
            if self.cx.is_const(u) {
                continue;
            }
            let other = if u == q.a {
                q.b
            } else if u == q.b {
                q.a
            } else {
                continue;
            };
            if v == other || (self.cx.is_const(v) && self.cx.is_const(other)) {
                return Some(x);
            }
            // Masks, extensions and declarations can order the thresholds
            // even when neither is a literal constant.
            if let (Some(a), Some(b)) = (
                facts_at(self.cx, self.scoped, v),
                facts_at(self.cx, self.scoped, other),
            ) {
                let unsigned = a.urange.hi() <= b.urange.lo() || b.urange.hi() <= a.urange.lo();
                let signed = super::range::sle(&a.srange.hi(), &b.srange.lo())
                    || super::range::sle(&b.srange.hi(), &a.srange.lo());
                if unsigned || signed {
                    return Some(x);
                }
            }
        }
        None
    }

    fn guard_controls_scalar(&self, guard: u32, scalar: u32) -> bool {
        let g = self.cx.node(guard);
        if g.op.as_cmp().is_none() || has_select(self.cx, scalar) {
            return false;
        }
        let tested = if self.cx.is_const(g.a) {
            g.b
        } else if self.cx.is_const(g.b) {
            g.a
        } else {
            return false;
        };
        let inputs = self.inputs(scalar);
        // Only a known shared input justifies a split on the scalar side.
        tested == scalar
            || (inputs.exact_pair()
                && inputs.first == inputs.second
                && inputs == self.inputs(tested))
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
        for step in 0..12 {
            // The caller already visits this operand. Charge each additional
            // node followed to find a guard, and each actual split in pairs().
            if step != 0 {
                self.spend(1)?;
            }
            let n = self.cx.node(id);
            if n.op == OpCode::Select {
                match self.condition(n.a, path) {
                    Some(truth) => id = if truth { n.b } else { n.c },
                    None => return Some(n.a),
                }
                continue;
            }
            if self.cx.is_const(id) || n.op.is_array_sort() || self.cx.is_opaque_call(id) {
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
                    self.visit_arms(n, path, |arm, next| pending.push((arm, next, filter)));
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
            self.spend(1)?;
            for truth in [true, false] {
                let branch = path.with(g, truth);
                if self.feasible_arm(g, truth, branch) {
                    self.pairs(id, depth, branch, facts, out, splits_left - 1)?;
                }
            }
            return Some(());
        }
        let limit = self.limit;
        let mut keep = |v| {
            if facts.is_none_or(|f| f.contains(&v)) {
                out.insert(v);
            }
            (out.len() <= limit).then_some(())
        };
        let w = self.cx.width_of(id);
        let zero = BitVec::zero(w);
        let has_relations = path.len != 0 || self.scoped;
        if matches!(n.op, OpCode::UDiv | OpCode::URem)
            && has_relations
            && self.path_bounds(path).decide(crate::ops::CmpOp::Ult, a, b) == Some(true)
        {
            // Strict unsigned order implies a nonzero divisor and quotient zero.
            if n.op == OpCode::UDiv {
                self.spend(1)?;
                return keep(zero);
            }
            for &v in self.values(n.a, depth, path)?.iter() {
                self.spend(1)?;
                keep(v)?;
            }
            return Some(());
        }
        let diagonal = a == b
            || (has_relations
                && !self.cx.is_const(a)
                && !self.cx.is_const(b)
                && self.path_bounds(path).decide(crate::ops::CmpOp::Eq, a, b) == Some(true));
        if diagonal {
            if matches!(n.op, OpCode::SDiv | OpCode::UDiv) {
                let operands = [a, b].map(|i| {
                    let local = (path.len != 0)
                        .then(|| self.path_bounds(path).fact(i))
                        .flatten();
                    local
                        .or_else(|| facts_at(self.cx, self.scoped, i))
                        .or_else(|| self.cx.const_val(i).map(|k| Facts::constant(&k)))
                });
                // Both total division operators yield all ones for 0/0.
                if operands.iter().flatten().all(|f| f.contains(&zero)) {
                    self.spend(1)?;
                    keep(BitVec::ones(w))?;
                }
                if operands
                    .iter()
                    .flatten()
                    .all(|f| f.as_constant() != Some(zero))
                {
                    self.spend(1)?;
                    keep(BitVec::one(w))?;
                }
                return Some(());
            }
            // These operators have a constant diagonal even when the operand
            // domain is too large to enumerate. Remainder is zero at (0,0) too.
            let constant = match n.op {
                OpCode::Sub | OpCode::Xor | OpCode::URem | OpCode::SRem => Some(zero),
                OpCode::Eq | OpCode::Ule | OpCode::Sle => Some(BitVec::from_bool(true)),
                OpCode::Ne | OpCode::Ult | OpCode::Slt => Some(BitVec::from_bool(false)),
                _ => None,
            };
            if let Some(v) = constant {
                self.spend(1)?;
                return keep(v);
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
                keep(v)?;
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

fn has_table_read(cx: &Context, id: u32) -> bool {
    cx.meta[id as usize].ops & (1u128 << OpCode::ArrSelect as u8) != 0
}

fn has_ext(cx: &Context, id: u32) -> bool {
    cx.meta[id as usize].ops & OpCode::EXT_OPS_MASK != 0
}

fn has_division(cx: &Context, id: u32) -> bool {
    const MASK: u128 = (1u128 << OpCode::UDiv as u8)
        | (1u128 << OpCode::URem as u8)
        | (1u128 << OpCode::SDiv as u8)
        | (1u128 << OpCode::SRem as u8);
    cx.meta[id as usize].ops & MASK != 0
}

fn has_scoped_division(cx: &Context, scoped: bool, id: u32) -> bool {
    scoped
        && has_division(cx, id)
        && cx.facts.overlay_key.as_ref().is_some_and(|scope| {
            let env = &scope.store.env;
            !env.root.is_empty() || !env.relations.is_empty()
        })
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
    let scope = cx.facts.overlay_key.as_ref().filter(|_| scoped);
    let mut preimage_inputs = scope.map_or(Inputs::EMPTY, |a| a.store.env.preimage_inputs);
    let structural = has_select(cx, id)
        || has_table_read(cx, id)
        || has_ext(cx, id)
        || has_scoped_division(cx, scoped, id);
    if limit == 0 || (!structural && scope.is_none_or(|a| a.store.env.preimages.is_empty())) {
        return None;
    }
    let budget = (*remaining).min(cx.config().fact_work).min(4096);
    let mut left = budget as usize;
    // An equality can connect syntactically disjoint inputs across branches.
    // Mark all participating inputs as potentially related; a large scope
    // falls back to retaining decisions without walking the entire scope.
    let mut equal_inputs = Inputs::EMPTY;
    if let Some(scope) = scope {
        let classes = &scope.store.env.root;
        if classes.len() <= left.min(32) {
            left -= classes.len();
            for (&member, &(rep, _)) in classes {
                for id in [member, rep] {
                    equal_inputs = equal_inputs.union(cx.facts.base.inputs(id, cx.wid(id)));
                }
            }
        } else {
            equal_inputs = Inputs::UNKNOWN;
        }
    }
    if preimage_inputs.may_overlap(equal_inputs) {
        preimage_inputs = preimage_inputs.union(equal_inputs);
    }
    if !structural && !preimage_inputs.may_overlap(cx.facts.base.inputs(id, cx.wid(id))) {
        *remaining -= budget - left as u32;
        return None;
    }
    let mut search = Search {
        cx,
        scoped,
        left,
        speculative: Some(left.div_ceil(4)),
        equal_inputs,
        preimage_inputs,
        limit: (limit as usize).clamp(16, MAX_VALUES),
        memo: IdMap::default(),
        images: crate::ext::Images::default(),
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
