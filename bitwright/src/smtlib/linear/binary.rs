//! Conjunctions of linear constraints over two consecutive integers.
//! Shift each domain to {0, 1}. Clauses go directly to SAT. For the
//! remaining weighted bounds a subset of true literals whose total
//! weight exceeds the limit is a conflict, or a reason to force the
//! last (unassigned) member of the subset false.

use super::{Atom, Context, Expr, Limits, Number, Unknown, Work, integers::Outcome, sat};
use crate::{
    expr::OpCode,
    hash::{IdMap, IdSet},
};
use sat::Lit;

#[path = "window.rs"]
mod window;

/// Every extracted bound must be unconditional. A disjunction,
/// unrecognized leaf or exceeded size limit discards the entire plan.
pub(super) fn conjunction(
    cx: &Context,
    roots: &[Expr],
    active: &[(&Atom, Expr)],
    real: bool,
    cap: usize,
    work: &mut Work<'_>,
) -> Result<Option<Vec<Atom>>, Unknown> {
    let ids: IdMap<_, _> = active.iter().map(|&(a, v)| (v.index(), a)).collect();
    let mut stack: Vec<_> = roots.iter().map(|p| (p.index(), true)).collect();
    let mut seen = IdSet::default();
    let mut bounds = Vec::with_capacity(active.len());
    while let Some((id, positive)) = stack.pop() {
        if !seen.insert(u64::from(id) * 2 + u64::from(positive)) {
            continue;
        }
        if seen.len() > cap {
            return Ok(None);
        }
        work.step()?;
        let node = cx.node(id);
        match (node.op, positive) {
            (OpCode::And, true) | (OpCode::Or, false) => {
                stack.extend([(node.a, positive), (node.b, positive)])
            }
            (OpCode::Not, _) => stack.push((node.a, !positive)),
            (OpCode::Sym, _) => {
                let Some(&a) = ids.get(&id) else {
                    return Ok(None);
                };
                if !real && (a.strict || a.bound.den != 1) {
                    return Ok(None);
                }
                if positive {
                    bounds.push(a.clone());
                } else if let Ok(b) = a.opposite(real) {
                    bounds.push(b);
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(bounds))
}

struct Row {
    terms: Vec<(Lit, i128)>,
    limit: i128,
    slack: i128,
    queued: bool,
}

impl Row {
    /// Write every inequality as sum(w_i * l_i) <= limit. A negative
    /// coefficient -w becomes w on the opposite literal plus offset -w.
    fn normalize(a: &Atom, base: &[Number], bits: &[Option<Lit>]) -> Option<Self> {
        let orient = |v: i128| if a.lower { v.checked_neg() } else { Some(v) };
        let mut limit = orient(a.bound.num)?;
        let mut terms = Vec::with_capacity(a.row.len());
        let mut total = 0i128;
        for &(i, c) in a.row.iter() {
            let v = i as usize;
            if c.den != 1 {
                return None;
            }
            let w = orient(c.num)?;
            limit = limit.checked_sub(w.checked_mul(base[v].num)?)?;
            let Some(l) = bits[v] else {
                continue;
            };
            let weight = w.checked_abs()?;
            total = total.checked_add(weight)?;
            if w < 0 {
                limit = limit.checked_sub(w)?;
                terms.push((!l, weight));
            } else {
                terms.push((l, weight));
            }
        }
        // The entire range of possible slack values must fit in i128.
        if total <= limit {
            terms.clear();
        }
        Some(Self {
            terms,
            limit,
            slack: limit,
            queued: false,
        })
    }

    /// The bound is violated exactly when all terms are true.
    fn clause(&self) -> bool {
        let sum: i128 = self.terms.iter().map(|e| e.1).sum();
        self.terms.iter().all(|e| sum - e.1 <= self.limit)
    }

    fn reason(&self, set: &[bool]) -> Option<Vec<Lit>> {
        let mut left = self.limit;
        let mut clause = Vec::new();
        if self.slack >= 0 {
            let &(lit, weight) = self
                .terms
                .iter()
                .take_while(|e| e.1 > self.slack)
                .find(|&&(l, _)| !set[l.0 as usize] && !set[(!l).0 as usize])?;
            clause.push(!lit);
            left -= weight;
            if left < 0 {
                return Some(clause);
            }
        }
        // Largest weights first give a short sufficient explanation.
        for &(lit, w) in &self.terms {
            if set[lit.0 as usize] {
                clause.push(!lit);
                left -= w;
                if left < 0 {
                    return Some(clause);
                }
            }
        }
        unreachable!("the selected weights exceed the limit")
    }
}

struct Bounds {
    rows: Vec<Row>,
    watches: Vec<Vec<(usize, i128)>>,
    pending: Vec<usize>,
    trail: Vec<Lit>,
    set: Vec<bool>,
}

impl Bounds {
    fn new(n: usize) -> Self {
        Self {
            rows: Vec::new(),
            watches: vec![Vec::new(); 2 * n],
            pending: Vec::new(),
            trail: Vec::new(),
            set: vec![false; 2 * n],
        }
    }

    fn add(&mut self, mut row: Row) {
        row.terms.sort_unstable_by_key(|e| std::cmp::Reverse(e.1));
        let id = self.rows.len();
        for &(lit, w) in &row.terms {
            self.watches[lit.0 as usize].push((id, w));
        }
        if row.terms[0].1 > row.limit {
            self.pending.push(id);
            row.queued = true;
        }
        self.rows.push(row);
    }

    fn update(&mut self, lit: Lit, add: bool, work: &mut Work<'_>) -> Result<(), Unknown> {
        let index = lit.0 as usize;
        self.set[index] = add;
        // On backtracking a formerly false literal can become unset.
        // Revisit its row even though its contribution stays at zero.
        for i in [index, index ^ 1] {
            if add && i != index {
                break;
            }
            let watches = &self.watches[i];
            work.charge(watches.len() + 1)?;
            for &(id, w) in watches {
                let r = &mut self.rows[id];
                if i == index {
                    if add {
                        r.slack -= w;
                    } else {
                        r.slack += w;
                    }
                }
                if !r.queued && r.terms[0].1 > r.slack {
                    self.pending.push(id);
                    r.queued = true;
                }
            }
        }
        Ok(())
    }

    fn check(
        &mut self,
        trail: &[Lit],
        keep: usize,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Lit>>, Unknown> {
        while self.trail.len() > keep {
            let l = self.trail.pop().unwrap();
            self.update(l, false, work)?;
        }
        for &l in &trail[keep..] {
            self.update(l, true, work)?;
            self.trail.push(l);
        }
        while let Some(&i) = self.pending.last() {
            let row = &mut self.rows[i];
            if row.terms[0].1 > row.slack {
                work.charge(row.terms.len())?;
                if let Some(reason) = row.reason(&self.set) {
                    return Ok(Some(reason));
                }
            }
            self.pending.pop();
            row.queued = false;
        }
        Ok(None)
    }
}

// Add mandatory rows in the same orientation. For example, summing
// demands over one partition and capacities over another can eliminate
// every column. Any uncancelled coefficient needs an explicit endpoint
// in the maximizing direction, even for an integer variable.
fn combined_conflict(
    rows: &[Atom],
    ranges: &[(Option<i128>, Option<i128>)],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    let n = ranges.len();
    if n > 8192 || rows.len() > 32768 {
        return Ok(false);
    }
    let mut left = (work.limit.saturating_sub(work.propagations) / 16).min(262144);
    let overhead = 2 * n + rows.len();
    if left < overhead as u64 {
        return Ok(false);
    }
    left -= overhead as u64;
    work.charge(n + rows.len())?;
    let mut sums = vec![0i128; n];
    let mut target = 0i128;
    for a in rows {
        let k = a.row.len();
        if k < 2 {
            continue;
        }
        if k > 4096 || k as u64 > left || a.bound.den != 1 {
            return Ok(false);
        }
        left -= k as u64;
        work.charge(k)?;
        let add = |value: i128, term| {
            if a.lower {
                value.checked_add(term)
            } else {
                value.checked_sub(term)
            }
        };
        let Some(next) = add(target, a.bound.num) else {
            return Ok(false);
        };
        target = next;
        for &(v, c) in &*a.row {
            let coefficient = &mut sums[v as usize];
            let Some(sum) = add(*coefficient, c.num).filter(|_| c.den == 1) else {
                return Ok(false);
            };
            *coefficient = sum;
        }
    }
    work.charge(n)?;
    let maximum = sums
        .into_iter()
        .zip(ranges)
        .try_fold(0i128, |sum, (w, &(lo, hi))| {
            if w == 0 {
                return Some(sum);
            }
            let best = if w > 0 { hi? } else { lo? };
            sum.checked_add(w.checked_mul(best)?)
        });
    if work.expired() {
        return Err(Unknown::Deadline);
    }
    Ok(maximum.is_some_and(|x| x < target))
}

// An assignment instance has disjoint unit requests and disjoint
// capacity rows. Each 0/1 column can serve exactly one request and
// consumes one slot. A column with no resource has a private slot.
// Failure to augment a partial assignment proves a Hall violation.
fn assignment(
    rows: &[Atom],
    ranges: &[(Option<i128>, Option<i128>)],
    work: &mut Work<'_>,
) -> Result<Option<Outcome>, Unknown> {
    let n = ranges.len();
    if n > 4096 || rows.len() > 16384 {
        return Ok(None);
    }
    let mut left = (work.limit.saturating_sub(work.propagations) / 16).min(262144);
    let mut pay = |cost: usize| -> Result<bool, Unknown> {
        if cost as u64 > left {
            return Ok(false);
        }
        left -= cost as u64;
        work.charge(cost)?;
        Ok(true)
    };
    if !pay(6 * n + rows.len())? || ranges[1..].iter().any(|&r| r != (Some(0), Some(1))) {
        return Ok(None);
    }
    let mut requests = Vec::new();
    let mut required = vec![false; n];
    let mut bins = vec![None; n];
    let mut slots = 0;
    for a in rows {
        let k = a.row.len();
        if k < 2 {
            continue;
        }
        if k > n
            || !pay(k)?
            || a.strict
            || a.bound.den != 1
            || a.bound.num < 0
            || a.lower && a.bound != Number::ONE
        {
            return Ok(None);
        }
        let end = slots + a.bound.num.min(k as i128) as usize;
        for &(id, c) in &*a.row {
            let v = id as usize;
            if v == 0 || c != Number::ONE {
                return Ok(None);
            }
            if a.lower {
                if std::mem::replace(&mut required[v], true) {
                    return Ok(None);
                }
            } else if bins[v].replace(slots..end).is_some() {
                return Ok(None);
            }
        }
        if a.lower {
            requests.push(a);
        } else {
            slots = end;
        }
    }
    for bin in bins.iter_mut().skip(1) {
        if bin.is_none() {
            *bin = Some(slots..slots + 1);
            slots += 1;
        }
    }
    let mut owner = vec![None::<(usize, usize)>; slots];
    // For each request, store the search that reached it and the
    // preceding edge. All indices are bounded by the column count.
    let mut via = vec![(usize::MAX, 0, 0, 0); requests.len()];
    let mut pending = Vec::new();
    for root in 0..requests.len() {
        pending.clear();
        pending.push(root);
        via[root].0 = root;
        let (mut current, mut slot, mut col) = 'search: loop {
            let Some(i) = pending.pop() else {
                if work.expired() {
                    return Err(Unknown::Deadline);
                }
                return Ok(Some(Outcome::Infeasible));
            };
            let terms = &requests[i].row;
            if !pay(terms.len())? {
                return Ok(None);
            }
            for &(id, _) in &**terms {
                let v = id as usize;
                let choices = bins[v].clone().unwrap();
                if !pay(choices.len())? {
                    return Ok(None);
                }
                for target in choices {
                    let Some((next, _)) = owner[target] else {
                        break 'search (i, target, v);
                    };
                    if via[next].0 != root {
                        via[next] = (root, i, target, v);
                        pending.push(next);
                    }
                }
            }
        };
        loop {
            if !pay(1)? {
                return Ok(None);
            }
            owner[slot] = Some((current, col));
            if current == root {
                break;
            }
            (_, current, slot, col) = via[current];
        }
    }
    let mut point = vec![Number::ZERO; n];
    for (_, v) in owner.into_iter().flatten() {
        point[v] = Number::ONE;
    }
    for a in rows {
        if !pay(a.row.len() + 1)? || !a.holds(&point).unwrap_or(false) {
            return Ok(None);
        }
    }
    if work.expired() {
        return Err(Unknown::Deadline);
    }
    Ok(Some(Outcome::Point(point)))
}

pub(super) fn attempt(
    cx: &Context,
    ps: &[Expr],
    active: &[(&Atom, Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
    max_conflicts: u64,
) -> Result<Outcome, Unknown> {
    if n < 3 || n > cap || active.len() < n || active.len() > cap || ps.len() > cap {
        return Ok(Outcome::Open);
    }
    let Some(rows) = conjunction(cx, ps, active, false, cap, work)? else {
        return Ok(Outcome::Open);
    };
    // SMT integers are unbounded. A missing endpoint cannot be
    // replaced by a machine limit, even when the other bound is
    // within one unit of that limit.
    let mut ranges = vec![(None::<i128>, None::<i128>); n];
    let mut weighted = 0usize;
    let mut signs = [false; 2];
    for a in &rows {
        if a.row.len() >= 2 {
            signs[usize::from(a.lower)] = true;
        }
        if !a.lower && a.row.len() >= 4 {
            weighted += 1;
        }
        if let &[(v, Number::ONE)] = &*a.row {
            let (lo, hi) = &mut ranges[v as usize];
            if a.lower {
                *lo = Some(lo.map_or(a.bound.num, |x| x.max(a.bound.num)));
            } else {
                *hi = Some(hi.map_or(a.bound.num, |x| x.min(a.bound.num)));
            }
            if lo.zip(*hi).is_some_and(|(lo, hi)| lo > hi) {
                return Ok(Outcome::Infeasible);
            }
        }
    }
    if signs == [true, true] {
        if combined_conflict(&rows, &ranges, work)? {
            return Ok(Outcome::Infeasible);
        }
        if let Some(result) = assignment(&rows, &ranges, work)? {
            return Ok(result);
        }
    }
    // Every row is unconditional, so a short schedule or a capacity
    // contradiction can finish the query before clause construction.
    let mut candidate = None;
    if weighted >= 4 && window::inspect(&rows, &ranges, work, &mut candidate)? {
        return Ok(Outcome::Infeasible);
    }
    if max_conflicts.saturating_sub(work.conflicts) >= 64
        && let Some(s) = &candidate
        && let Some(point) = s.search(&rows, work, false)?
    {
        return Ok(Outcome::Point(point));
    }
    let mut base = vec![Number::ZERO; n];
    let mut bits = vec![None; n];
    let mut sat = sat::Solver::new();
    for (i, &(lo, hi)) in ranges.iter().enumerate().skip(1) {
        let (Some(lo), Some(hi)) = (lo, hi) else {
            return Ok(Outcome::Open);
        };
        base[i] = Number::integer(lo);
        if hi != lo {
            if hi.checked_sub(lo) != Some(1) {
                return Ok(Outcome::Open);
            }
            bits[i] = Some(Lit::pos(sat.new_var()));
        }
    }
    let mut pb = Bounds::new(sat.num_vars() as usize);
    for a in &rows {
        if a.row.len() == 1 && a.row[0].1 == Number::ONE {
            continue;
        }
        work.charge(a.row.len() + 1)?;
        let Some(row) = Row::normalize(a, &base, &bits) else {
            return Ok(Outcome::Open);
        };
        if row.limit < 0 {
            return Ok(Outcome::Infeasible);
        }
        if row.terms.is_empty() {
            continue;
        }
        if row.clause() {
            if !sat.add_clause(&row.terms.iter().map(|e| !e.0).collect::<Vec<_>>()) {
                return Ok(Outcome::Infeasible);
            }
        } else {
            pb.add(row);
        }
    }
    let start = work.conflicts;
    let budget = Limits {
        conflicts: max_conflicts.saturating_sub(start),
        propagations: work.limit.saturating_sub(work.propagations),
    };
    let mut previous = 0;
    enum Stop {
        Incomplete(Unknown),
        Witness(Vec<Number>),
    }
    let result = sat.solve_with_theory(budget, |trail, keep, c, p| {
        work.conflicts = start + c;
        work.charge((p - previous) as usize)
            .map_err(Stop::Incomplete)?;
        previous = p;
        // Only retry on difficult searches. The proposal ignores the
        // current branch and is checked against the entire conjunction.
        if c >= 2048
            && budget.conflicts > 2048
            && let Some(s) = candidate.take()
            && let Some(point) = s.search(&rows, work, true).map_err(Stop::Incomplete)?
        {
            return Err(Stop::Witness(point));
        }
        pb.check(trail, keep, work).map_err(Stop::Incomplete)
    });
    let result = match result {
        Ok(answer) => answer,
        Err(Stop::Incomplete(reason)) => return Err(reason),
        Err(Stop::Witness(point)) => return Ok(Outcome::Point(point)),
    };
    work.conflicts = start + sat.conflicts;
    work.charge((sat.propagations - previous) as usize)?;
    match result {
        sat::Answer::Sat(values) => {
            for (v, b) in base.iter_mut().zip(bits) {
                if b.is_some_and(|l| values[l.var() as usize]) {
                    v.num += 1;
                }
            }
            Ok(Outcome::Point(base))
        }
        sat::Answer::Unsat => Ok(Outcome::Infeasible),
        sat::Answer::Unknown => Err(work.budget()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn row(lower: bool, bound: i128, terms: &[(u32, i128)]) -> Atom {
        Atom {
            row: terms
                .iter()
                .map(|&(i, c)| (i, Number::integer(c)))
                .collect(),
            strict: false,
            lower,
            bound: Number::integer(bound),
        }
    }

    #[test]
    fn mandatory_rows_can_cancel_across_partitions() {
        let mut rows = vec![
            row(true, 2, &[(1, 1), (2, 1)]),
            row(true, 2, &[(3, 1), (4, 1)]),
            row(false, 2, &[(1, 1), (3, 1)]),
            row(false, 1, &[(2, 1), (4, 1)]),
        ];
        let mut bounds = vec![(None, None); 5];
        let conflict = |rows: &[Atom], bounds: &[(Option<i128>, Option<i128>)], limit| {
            combined_conflict(rows, bounds, &mut Work::new(limit, None)).unwrap()
        };
        assert!(conflict(&rows, &bounds, 10_000));
        assert!(!conflict(&rows, &bounds, 1));
        rows[3] = row(false, 2, &[(2, 1), (4, 1)]);
        assert!(!conflict(&rows, &bounds, 10_000));
        rows[3] = row(false, 1, &[(2, 2), (4, 1)]);
        // The remaining coefficient is -1. A finite upper bound alone
        // does not prevent column 2 from taking a negative value.
        bounds[2].1 = Some(1);
        assert!(!conflict(&rows, &bounds, 10_000));
        bounds[2].0 = Some(0);
        assert!(conflict(&rows, &bounds, 10_000));
        rows[0].bound = Number::integer(i128::MAX);
        assert!(!conflict(&rows, &bounds, 10_000));
    }
    #[test]
    fn local_shortage_with_spare_capacity_elsewhere() {
        let bounds = vec![(Some(0), Some(1)); 10];
        let mut rows = vec![
            row(true, 1, &[(1, 1), (2, 1)]),
            row(true, 1, &[(3, 1), (4, 1)]),
            row(true, 1, &[(5, 1), (6, 1)]),
            row(true, 1, &[(7, 1), (8, 1), (9, 1)]),
            row(false, 1, &[(1, 1), (3, 1), (5, 1)]),
            row(false, 1, &[(2, 1), (4, 1), (6, 1), (9, 1)]),
            row(false, 2, &[(7, 1), (8, 1)]),
        ];
        let check = |rows: &[Atom], budget| {
            assignment(rows, &bounds, &mut Work::new(budget, None)).unwrap()
        };
        // The global totals agree, yet the first three requests can
        // only occupy the first two slots.
        assert!(!combined_conflict(&rows, &bounds, &mut Work::new(10000, None)).unwrap());
        assert!(matches!(check(&rows, 10000), Some(Outcome::Infeasible)));
        assert!(check(&rows, 1).is_none());
        // Move one choice into the other resource. Its two positions
        // can now serve two different requests.
        rows[4] = row(false, 1, &[(1, 1), (3, 1)]);
        rows[6] = row(false, 2, &[(5, 1), (7, 1), (8, 1)]);
        let Some(Outcome::Point(point)) = check(&rows, 10000) else {
            panic!("expected a checked assignment")
        };
        assert!(rows.iter().all(|r| r.holds(&point).unwrap()));
        // A shared variable may satisfy both requests with one bit.
        rows.push(row(true, 1, &[(1, 1), (3, 1)]));
        assert!(check(&rows, 10000).is_none());
    }
}
