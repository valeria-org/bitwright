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

/// Every extracted bound must be unconditional. A disjunction,
/// unrecognized leaf or exceeded size limit discards the entire plan.
fn conjunction(
    cx: &Context,
    roots: &[Expr],
    active: &[(&Atom, Expr)],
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
                if a.strict || a.bound.den != 1 {
                    return Ok(None);
                }
                if positive {
                    bounds.push(a.clone());
                } else if let Ok(b) = a.opposite(false) {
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
    let Some(rows) = conjunction(cx, ps, active, cap, work)? else {
        return Ok(Outcome::Open);
    };
    // SMT integers are unbounded. A missing endpoint cannot be
    // replaced by a machine limit, even when the other bound is
    // within one unit of that limit.
    let mut ranges = vec![(None::<i128>, None::<i128>); n];
    for a in &rows {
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
    let result = sat.solve_with_theory(budget, |trail, keep, c, p| {
        work.conflicts = start + c;
        work.charge((p - previous) as usize)?;
        previous = p;
        pb.check(trail, keep, work)
    })?;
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
