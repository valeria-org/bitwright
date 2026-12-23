//! Conjunctions of finite word orders before bit-blasting.
//!
//! Collapse mutually reachable terms: every path implies <=, so they must
//! be equal. A strict edge within such a class is impossible. On the DAG
//! the least feasible value at each class is the largest lower bound that
//! reaches it (adding one on strict edges), with the dual rule for upper
//! bounds. Never wrap at either end of the word.
//!
//! This is complete for plain symbols, constants and a single order. Treating
//! compound terms as independent and dropping another order both relax the
//! question, so a contradiction still applies. Candidate assignments, including
//! greedy choices for disequalities, must satisfy the *original* assertions.

mod finite;
mod masks;
mod offsets;

use super::{BinOp, BitVec, CmpOp, Context, Deadline, Error, Expr, Model, complete, holds, prove};
use crate::engine::budget::{Counter, Meter};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};

/// Cap temporary storage independently of an unlimited simplifier budget.
const MAX_TERMS: usize = 1 << 16;
const MAX_ATOMS: usize = 1 << 18;

struct Orders {
    terms: Vec<u32>,
    links: Vec<offsets::Link>,
    atoms: Vec<(CmpOp, usize, usize)>,
    signed: bool,
    unsigned: bool,
}

impl Orders {
    fn read(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<Self> {
        let mut terms = Vec::new();
        let mut index = IdMap::default();
        let mut atoms = Vec::new();
        let (mut signed, mut unsigned) = (false, false);
        let mut stack = Vec::new();
        let mut seen = IdSet::default();
        for e in es {
            stack.push(e.index());
            while let Some(i) = stack.pop() {
                meter.visit().ok()?;
                let n = cx.node(i);
                if n.op == OpCode::And {
                    if seen.insert(i) {
                        if seen.len() > MAX_ATOMS {
                            return None;
                        }
                        stack.extend([n.b, n.a]);
                    }
                    continue;
                }
                let op = n.op.as_cmp()?;
                signed |= matches!(op, CmpOp::Slt | CmpOp::Sle);
                unsigned |= matches!(op, CmpOp::Ult | CmpOp::Ule);
                let mut term = |id| {
                    *index.entry(id).or_insert_with(|| {
                        let j = terms.len();
                        terms.push(id);
                        j
                    })
                };
                atoms.push((op, term(n.a), term(n.b)));
                if atoms.len() > MAX_ATOMS || terms.len() > MAX_TERMS {
                    return None;
                }
            }
        }
        if atoms.len() < 3 {
            return None;
        }
        let links = offsets::collect(cx, &atoms, &mut terms, index, meter)?;
        Some(Self {
            links,
            terms,
            atoms,
            signed,
            unsigned,
        })
    }

    fn reason(&self, cx: &Context, signed: bool, meter: &mut Meter<'_>) -> Option<Trial> {
        // Equalities participate in both orders. A signed ordering is never
        // chained with an unsigned one.
        let mut edges = vec![Vec::new(); self.terms.len()];
        let mut distinct = Vec::new();
        for &(op, a, b) in &self.atoms {
            meter.charge(Counter::PassWork, 1).ok()?;
            match op {
                CmpOp::Eq => {
                    edges[a].push((b, false));
                    edges[b].push((a, false));
                }
                CmpOp::Ne => distinct.push((a, b)),
                CmpOp::Slt | CmpOp::Sle if !signed => {}
                CmpOp::Ult | CmpOp::Ule if signed => {}
                _ => edges[a].push((b, matches!(op, CmpOp::Slt | CmpOp::Ult))),
            }
        }
        let (class, roots) = components(&edges, meter)?;
        let mut order = vec![Vec::new(); roots.len()];
        let mut lo = Vec::with_capacity(roots.len());
        let mut hi = Vec::with_capacity(roots.len());
        for &root in &roots {
            let w = cx.width_of(self.terms[root]);
            lo.push(BitVec::zero(w));
            hi.push(BitVec::ones(w));
        }
        for (i, &id) in self.terms.iter().enumerate() {
            meter
                .charge(Counter::PassWork, 1 + edges[i].len() as u64)
                .ok()?;
            let a = class[i];
            if let Some(k) = cx.const_val(id) {
                let k = flip(k, signed);
                if less(k, lo[a]) || less(hi[a], k) {
                    return Some(Trial::Conflict);
                }
                lo[a] = k;
                hi[a] = k;
            }
            for &(j, strict) in &edges[i] {
                let b = class[j];
                if a != b {
                    debug_assert!(a < b);
                    order[a].push((b, strict));
                } else if strict {
                    return Some(Trial::Conflict);
                }
            }
        }
        let definitions = self.atoms.iter().any(|&(op, _, _)| op == CmpOp::Eq)
            && self
                .terms
                .iter()
                .any(|&i| !matches!(cx.node(i).op, OpCode::Sym | OpCode::Const));
        if !bounds(
            &order,
            &mut lo,
            &mut hi,
            definitions || !distinct.is_empty(),
            meter,
        )? {
            return Some(Trial::Conflict);
        }
        if definitions && lo.iter().zip(&hi).any(|(l, h)| l == h) {
            match self.evaluate(cx, &class, signed, &mut lo, &mut hi, meter)? {
                Evaluation::Conflict => return Some(Trial::Conflict),
                Evaluation::Changed
                    if !bounds(&order, &mut lo, &mut hi, !distinct.is_empty(), meter)? =>
                {
                    return Some(Trial::Conflict);
                }
                _ => {}
            }
        }
        let mut different = Vec::new();
        if !distinct.is_empty() {
            different.resize(roots.len(), Vec::new());
            for (i, j) in distinct {
                meter.charge(Counter::PassWork, 1).ok()?;
                let (a, b) = (class[i], class[j]);
                if a == b || lo[a] == hi[a] && lo[a] == lo[b] && lo[b] == hi[b] {
                    return Some(Trial::Conflict);
                }
                different[a].push(b);
                different[b].push(a);
            }
            if crowded(&mut different, &lo, &hi, meter)? {
                return Some(Trial::Conflict);
            }
        }
        if !self.links.is_empty()
            && lo != hi
            && !offsets::assign(&self.links, &class, &order, &mut lo, &hi, meter)?
        {
            return Some(Trial::Conflict);
        }
        if !different.is_empty() {
            choose(&different, &order, &mut lo, &hi, meter)?;
        }
        let mut model = Model::new();
        for (i, &id) in self.terms.iter().enumerate() {
            let n = cx.node(id);
            if n.op == OpCode::Sym {
                let key = cx.symbol_key(crate::SymbolId(n.a))?;
                model.push((key.clone(), flip(lo[class[i]], signed)));
            }
        }
        Some(Trial::Candidate(model))
    }
    /// A singleton interval fixes every expression in its equivalence
    /// class. Evaluate each operation once all its arguments are fixed,
    /// propagating the result to all uses of its class. Unanchored cycles
    /// remain unknown. No value chosen by the model heuristic enters here.
    fn evaluate(
        &self,
        cx: &Context,
        class: &[usize],
        signed: bool,
        lo: &mut [BitVec],
        hi: &mut [BitVec],
        meter: &mut Meter<'_>,
    ) -> Option<Evaluation> {
        let mut slot: IdMap<u32, usize> = self
            .terms
            .iter()
            .copied()
            .zip(class.iter().copied())
            .collect();
        let mut nodes = self.terms.clone();
        let mut values: Vec<_> = lo
            .iter()
            .zip(&*hi)
            .map(|(&l, &h)| (l == h).then(|| flip(l, signed)))
            .collect();
        let mut uses = vec![Vec::new(); values.len()];
        let mut missing = Vec::new();
        let mut i = 0;
        while i < nodes.len() {
            meter.visit().ok()?;
            let n = cx.node(nodes[i]);
            // Extension calls, floats, and array operations are opaque.
            if (n.op as u8) < OpCode::Ext1o0 as u8 {
                let mut count = 0;
                for child in n.children() {
                    let k = *slot.entry(child).or_insert_with(|| {
                        let j = values.len();
                        nodes.push(child);
                        uses.push(Vec::new());
                        values.push(cx.const_val(child));
                        j
                    });
                    if nodes.len() > MAX_TERMS {
                        return None;
                    }
                    uses[k].push(i);
                    count += 1;
                }
                missing.push(count);
            } else {
                missing.push(0);
            }
            i += 1;
        }
        let mut todo: Vec<_> = (0..values.len()).filter(|&j| values[j].is_some()).collect();
        let mut result = Evaluation::Unchanged;
        while let Some(j) = todo.pop() {
            meter
                .charge(Counter::PassWork, 1 + uses[j].len() as u64)
                .ok()?;
            for &i in &uses[j] {
                missing[i] -= 1;
                if missing[i] != 0 {
                    continue;
                }
                let id = nodes[i];
                let v = cx
                    .eval_node(
                        id,
                        |a| values[slot[&a]].expect("all children ready"),
                        |_, _| None,
                    )
                    .ok()?;
                let k = slot[&id];
                if let Some(old) = values[k] {
                    if v != old {
                        return Some(Evaluation::Conflict);
                    }
                    continue;
                }
                if k < lo.len() {
                    let rank = flip(v, signed);
                    if less(rank, lo[k]) || less(hi[k], rank) {
                        return Some(Evaluation::Conflict);
                    }
                    lo[k] = rank;
                    hi[k] = rank;
                    result = Evaluation::Changed;
                }
                values[k] = Some(v);
                todo.push(k);
            }
        }
        Some(result)
    }
}

enum Evaluation {
    Unchanged,
    Changed,
    Conflict,
}

/// Propagate finite bounds in topological order. A bound beyond the
/// largest rank is an actual conflict. A depleted meter is only a miss.
fn bounds(
    order: &[Vec<(usize, bool)>],
    lo: &mut [BitVec],
    hi: &mut [BitVec],
    reverse: bool,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    for a in 0..order.len() {
        meter
            .charge(Counter::PassWork, 1 + order[a].len() as u64)
            .ok()?;
        for &(b, strict) in &order[a] {
            let Some(min) = successor(lo[a], strict) else {
                return Some(false);
            };
            if less(hi[b], min) {
                return Some(false);
            }
            if less(lo[b], min) {
                lo[b] = min;
            }
        }
    }
    if reverse {
        // Propagate back from upper bounds for singleton and cardinality checks.
        for a in (0..order.len()).rev() {
            meter
                .charge(Counter::PassWork, 1 + order[a].len() as u64)
                .ok()?;
            for &(b, strict) in &order[a] {
                let mut max = hi[b];
                if strict {
                    // The forward pass already established lo[a] < hi[b].
                    debug_assert!(!max.is_zero());
                    max = BitVec::bin_unchecked(BinOp::Sub, &max, &BitVec::one(max.width()));
                }
                if less(max, hi[a]) {
                    hi[a] = max;
                }
            }
        }
    }
    Some(true)
}

/// Flipping the sign bit maps signed order to unsigned rank and back.
fn flip(k: BitVec, signed: bool) -> BitVec {
    if signed {
        BitVec::bin_unchecked(BinOp::Xor, &k, &BitVec::smin(k.width()))
    } else {
        k
    }
}

fn less(a: BitVec, b: BitVec) -> bool {
    BitVec::cmp_unchecked(CmpOp::Ult, &a, &b)
}

fn successor(k: BitVec, strict: bool) -> Option<BitVec> {
    if !strict {
        return Some(k);
    }
    (!k.is_ones()).then(|| BitVec::bin_unchecked(BinOp::Add, &k, &BitVec::one(k.width())))
}

/// Iterative Kosaraju. The returned class numbers are in topological order.
fn components(
    edges: &[Vec<(usize, bool)>],
    meter: &mut Meter<'_>,
) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = edges.len();
    let mut back = vec![Vec::new(); n];
    let mut seen = vec![false; n];
    let mut order = Vec::with_capacity(n);
    let mut dfs = Vec::new();
    for i in 0..n {
        if seen[i] {
            continue;
        }
        seen[i] = true;
        dfs.push((i, 0));
        while let Some((a, k)) = dfs.pop() {
            meter.charge(Counter::PassWork, 1).ok()?;
            if let Some(&(b, _)) = edges[a].get(k) {
                back[b].push(a);
                dfs.push((a, k + 1));
                if !seen[b] {
                    seen[b] = true;
                    dfs.push((b, 0));
                }
            } else {
                order.push(a);
            }
        }
    }
    let mut class = vec![usize::MAX; n];
    let mut roots = Vec::new();
    let mut stack = Vec::new();
    for i in order.into_iter().rev() {
        if class[i] != usize::MAX {
            continue;
        }
        let c = roots.len();
        roots.push(i);
        class[i] = c;
        stack.push(i);
        while let Some(a) = stack.pop() {
            meter
                .charge(Counter::PassWork, 1 + back[a].len() as u64)
                .ok()?;
            for &b in &back[a] {
                if class[b] == usize::MAX {
                    class[b] = c;
                    stack.push(b);
                }
            }
        }
    }
    Some((class, roots))
}

/// An entire connected component of pairwise distinct classes needs at
/// least that many different ranks in the union's bounding interval.
/// Deduplicate first: repeated inequalities cannot fill in a missing pair.
fn crowded(
    different: &mut [Vec<usize>],
    lo: &[BitVec],
    hi: &[BitVec],
    meter: &mut Meter<'_>,
) -> Option<bool> {
    let mut seen = vec![false; lo.len()];
    let mut stack = Vec::new();
    for start in 0..lo.len() {
        if seen[start] || different[start].is_empty() {
            continue;
        }
        let (mut min, mut max) = (lo[start], hi[start]);
        let (mut count, mut degree) = (0usize, usize::MAX);
        stack.push(start);
        seen[start] = true;
        while let Some(i) = stack.pop() {
            let ns = &mut different[i];
            meter.charge(Counter::PassWork, 1 + ns.len() as u64).ok()?;
            ns.sort_unstable();
            ns.dedup();
            degree = degree.min(ns.len());
            count += 1;
            if less(lo[i], min) {
                min = lo[i];
            }
            if less(max, hi[i]) {
                max = hi[i];
            }
            for &j in ns.iter() {
                if !seen[j] {
                    seen[j] = true;
                    stack.push(j);
                }
            }
        }
        if degree == count - 1
            && BitVec::bin_unchecked(BinOp::Sub, &max, &min)
                .to_u64()
                .is_some_and(|span| span < (count - 1) as u64)
        {
            return Some(true);
        }
    }
    Some(false)
}

/// Greedy coloring in topological order. From here on failure is only a
/// miss: a different earlier choice might still give a model.
fn choose(
    different: &[Vec<usize>],
    order: &[Vec<(usize, bool)>],
    lo: &mut [BitVec],
    hi: &[BitVec],
    meter: &mut Meter<'_>,
) -> Option<()> {
    let mut used = std::collections::HashSet::new();
    for i in 0..lo.len() {
        meter
            .charge(
                Counter::PassWork,
                1 + (different[i].len() + order[i].len()) as u64,
            )
            .ok()?;
        used.clear();
        for &j in &different[i] {
            if j < i || lo[j] == hi[j] {
                used.insert(lo[j]);
            }
        }
        while used.contains(&lo[i]) {
            lo[i] = successor(lo[i], true)?;
        }
        if less(hi[i], lo[i]) {
            return None;
        }
        for &(b, strict) in &order[i] {
            let min = successor(lo[i], strict)?;
            if less(lo[b], min) {
                lo[b] = min;
            }
        }
    }
    Some(())
}

enum Trial {
    Conflict,
    Candidate(Model),
}

pub(super) fn trial(
    cx: &mut Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
) -> Result<Option<prove::IncrementalAnswer>, Error> {
    if !cfg.simplify
        || cfg.certificate
        || es.len() < 3 && !es.iter().any(|e| cx.node(e.index()).op == OpCode::And)
        || es.len() > MAX_ATOMS
    {
        return Ok(None);
    }
    let mut meter = Meter::new(cfg.simplify_budget, deadline);
    let mut answer = None;
    if let Some(trial) = masks::trial(cx, es, &mut meter) {
        match trial {
            Trial::Conflict => {
                answer = Some(prove::IncrementalAnswer::Unsat((0..es.len()).collect()))
            }
            Trial::Candidate(candidate) => {
                let model = complete(cx, es, &candidate)?;
                if super::holds_with_arrays_until(cx, es, &model, &[], deadline)? == Some(true) {
                    answer = Some(prove::IncrementalAnswer::Sat(model));
                }
            }
        }
    }
    if answer.is_none()
        && let Some(orders) = Orders::read(cx, es, &mut meter)
    {
        for signed in [false, true] {
            if signed && !orders.signed || !signed && orders.signed && !orders.unsigned {
                continue;
            }
            match orders.reason(cx, signed, &mut meter) {
                Some(Trial::Conflict) => {
                    answer = Some(prove::IncrementalAnswer::Unsat((0..es.len()).collect()));
                    break;
                }
                Some(Trial::Candidate(m)) => {
                    let model = complete(cx, es, &m)?;
                    if holds(cx, es, &model)? {
                        answer = Some(prove::IncrementalAnswer::Sat(model));
                        break;
                    }
                }
                None => {}
            }
        }
    }
    if answer.is_none()
        && let Some(trial) = finite::trial(cx, es, &mut meter)
    {
        match trial {
            Trial::Conflict => {
                answer = Some(prove::IncrementalAnswer::Unsat((0..es.len()).collect()))
            }
            Trial::Candidate(candidate) => {
                let model = complete(cx, es, &candidate)?;
                if holds(cx, es, &model)? {
                    answer = Some(prove::IncrementalAnswer::Sat(model));
                }
            }
        }
    }
    cfg.simplify_budget = cfg.simplify_budget.saturating_sub(&meter.spent);
    Ok(answer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prove::IncrementalAnswer::{Sat, Unsat};
    use crate::solve::{Config, DecidedBy, Solver, Status};
    use crate::{ParseOptions, Width};

    #[test]
    fn exact_against_truth_tables_and_safe_on_relaxations() -> Result<(), Error> {
        let w = Width::new(2)?;
        let mut cx = Context::new();
        let vars = [cx.symbol("x", w)?, cx.symbol("y", w)?, cx.symbol("z", w)?];
        let mut terms = vars.to_vec();
        for v in 0..4 {
            terms.push(cx.constant(&BitVec::wrapping_from_u64(w, v))?);
        }
        let sum = cx.add(vars[0], vars[1])?;
        let mut rng = crate::testutil::Rng(37011);
        for mode in 0..3 {
            let mut predicates = Vec::new();
            for op in CmpOp::ALL {
                if mode < 2
                    && !matches!(op, CmpOp::Eq)
                    && !matches!(
                        (mode, op),
                        (0, CmpOp::Ult | CmpOp::Ule) | (1, CmpOp::Slt | CmpOp::Sle)
                    )
                {
                    continue;
                }
                for &a in &vars {
                    for &b in &terms {
                        for (x, y) in [(a, b), (b, a)] {
                            let p = cx.cmp(op, x, y)?;
                            if cx.as_const(p)?.is_none() {
                                predicates.push(p);
                            }
                        }
                    }
                }
            }
            let mut masks = vec![0u64; predicates.len()];
            for assignment in 0..64 {
                let v = |shift: u32| BitVec::wrapping_from_u64(w, assignment >> shift);
                let env = [("x".into(), v(0)), ("y".into(), v(2)), ("z".into(), v(4))];
                for (mask, val) in masks.iter_mut().zip(cx.eval(&predicates, &env[..])?) {
                    if !val.is_zero() {
                        *mask |= 1 << assignment;
                    }
                }
            }
            for _ in 0..1500 {
                let mut es = Vec::new();
                let mut valid = u64::MAX;
                for _ in 0..3 + rng.below(7) {
                    let i = rng.below(predicates.len() as u64) as usize;
                    valid &= masks[i];
                    es.push(predicates[i]);
                }
                match trial(&mut cx, &es, &mut prove::Config::default(), None)? {
                    Some(Unsat(_)) => assert_eq!(valid, 0, "{es:?}"),
                    Some(Sat(m)) => {
                        assert_ne!(valid, 0, "{es:?}");
                        assert!(cx.eval(&es, &m[..])?.iter().all(|v| !v.is_zero()));
                    }
                    other => assert_eq!(mode, 2, "{es:?}: {other:?}"),
                }
            }
            if mode == 1 {
                // In the mixed case some terms depend on others.
                terms.push(sum);
            }
        }
        Ok(())
    }

    #[test]
    fn definitions_propagate_in_any_order_without_guessing_an_input() -> Result<(), Error> {
        for bits in [8, 63, 128, 512] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::new(bits)?);
            for (p, sat) in [
                (
                    "(z == (y * y) + 1) & (x == -1) & (y == x + 3) & (z == 5)",
                    true,
                ),
                (
                    "(z == (y * y) + 1) & (x == -1) & (y == x + 3) & (z == 4)",
                    false,
                ),
                (
                    "(z == (y * y) + 1) & (x == -1) & (y == x + 3) & (z <s 0)",
                    false,
                ),
                ("(x == y + 1) & (y == z - 1) & (z == x) & (z == 0)", true),
                ("(x == y + 1) & (y == z + 1) & (z == x) & (z == 0)", false),
                (
                    "(x <=s -5) & (-5 <=s x) & (y == x + 1) & (z == y * y) & (z <s 17)",
                    true,
                ),
                (
                    "(x == 0) & (y == udiv(x, x)) & (z == y + 1) & (z != 0)",
                    false,
                ),
            ] {
                let e = cx.parse(p, &opts)?;
                let answer = trial(&mut cx, &[e], &mut prove::Config::default(), None)?;
                match answer {
                    Some(Sat(m)) => {
                        assert!(sat, "{p}");
                        assert!(!cx.eval(&[e], &m[..])?[0].is_zero());
                    }
                    Some(Unsat(_)) => assert!(!sat, "{p}"),
                    other => panic!("missing answer for {p}: {other:?}"),
                }
            }
            // There are solutions, even though greedily setting x to its
            // smallest allowed value would falsify the final constraint.
            let p = "(x <=u 10) & (y == x + 1) & (z == y * y) & (z == 16)";
            let e = cx.parse(p, &opts)?;
            assert!(!matches!(
                trial(&mut cx, &[e], &mut prove::Config::default(), None)?,
                Some(Unsat(_))
            ));
        }
        Ok(())
    }

    #[test]
    fn wide_orders_do_not_wrap_and_only_apply_to_conjuncts() -> Result<(), Error> {
        for w in [8, 63, 128, 257, 512] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::new(w)?);
            for (p, expected) in [
                ("(x <s y) & (y <=s z) & (z <=s x)", Status::Unsat),
                ("(x <u y) & (y <=u z) & (z <=u x)", Status::Unsat),
                (
                    "(x <=u y) & (y <=u z) & (z <=u x) & (x != z)",
                    Status::Unsat,
                ),
                ("(x == -2) & (x <u y) & (y <u z)", Status::Unsat),
                ("(x == -3) & (x <u y) & (y <u z)", Status::Sat),
                ("(x == -1) & (x <s y) & (y == 0)", Status::Sat),
            ] {
                let e = cx.parse(p, &opts)?;
                let mut solver = Solver::default();
                solver.assert(&cx, e)?;
                assert_eq!(solver.check(&mut cx)?, expected, "{w}: {p}");
                assert_eq!(solver.decided_by(), Some(DecidedBy::Order), "{w}: {p}");
            }
            for p in [
                "(x <u y) | (y <=u z) | (z <=u x)",
                "(x <s y) & (y <u x) & (y == 0)",
                "(x <u 2) & (y <u 2) & (z <u 2) & (x != y) & (y != z) & (x != y)",
            ] {
                let e = cx.parse(p, &opts)?;
                let mut solver = Solver::default();
                solver.assert(&cx, e)?;
                assert_eq!(solver.check(&mut cx)?, Status::Sat, "{w}: {p}");
                assert!(!solver.value(&mut cx, e)?.unwrap().is_zero());
            }
        }
        Ok(())
    }

    #[test]
    fn counting_needs_every_pair_and_an_actual_shortage() -> Result<(), Error> {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W16);
        let es = ["x != y", "x != z", "y != z", "x <u 2", "y <u 2", "z <u 2"]
            .map(|s| cx.parse(s, &o).unwrap());
        for omitted in 0..=es.len() {
            let mut solver = Solver::new(Config::default().with_minimize_cores(false));
            for (i, &e) in es.iter().enumerate() {
                if i != omitted {
                    solver.assert(&cx, e)?;
                    solver.assert(&cx, e)?;
                }
            }
            let status = solver.check(&mut cx)?;
            if omitted == es.len() {
                assert_eq!(status, Status::Unsat);
                assert_eq!(solver.decided_by(), Some(DecidedBy::Order));
            } else {
                assert_eq!(status, Status::Sat);
            }
        }
        for mut cfg in [
            prove::Config::default().with_simplify(false),
            prove::Config::default().with_certificate(true),
            prove::Config::default().with_simplify_fuel(1),
        ] {
            assert_eq!(trial(&mut cx, &es, &mut cfg, None)?, None);
        }
        Ok(())
    }
}
