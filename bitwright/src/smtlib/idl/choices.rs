//! Disjunctions of difference bounds. A selector requires a bound to
//! hold, leaving the other bounds in the same clause open. Check the
//! selected edges at each Boolean propagation fixpoint.

use super::{
    Context, Edge, Expr,
    graph::{self, ResultOfCheck, Work},
};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::prove::{Limits, Unknown, sat};

use std::cmp::Reverse;
use std::collections::BinaryHeap;

#[path = "domains.rs"]
mod domains;
#[path = "incremental.rs"]
pub(super) mod incremental;
#[path = "profile.rs"]
mod profile;
#[path = "resources.rs"]
mod resources;

struct Problem {
    fixed: Vec<Edge>,
    source: Vec<usize>,
    choices: Vec<Box<[Edge]>>,
    roots: usize,
}

impl Edge {
    pub(super) fn holds(self, values: &[i128]) -> bool {
        values[self.to as usize] - values[self.from as usize] <= self.bound
    }
}

/// Shortest distances to or from a common reference. A feasible potential
/// for all fixed edges makes the reweighted lengths nonnegative in either
/// direction. All comparisons, including against zero, are translation
/// invariant when vertex 0 is translated too.
fn distances(
    ps: &Problem,
    values: &[i128],
    base: usize,
    reverse: bool,
    work: &mut Work<'_>,
) -> Result<Vec<Option<i128>>, Unknown> {
    let mut adj = vec![vec![]; values.len()];
    for e in &ps.fixed {
        work.step()?;
        let (a, b) = (e.from as usize, e.to as usize);
        let w = e.bound + values[a] - values[b];
        debug_assert!(w >= 0);
        let (from, to) = if reverse { (b, a) } else { (a, b) };
        adj[from].push((to, w));
    }
    let mut dist = vec![None; values.len()];
    dist[base] = Some(0);
    let mut queue = BinaryHeap::from([Reverse((0, base))]);
    while let Some(Reverse((d, v))) = queue.pop() {
        work.step()?;
        if dist[v] != Some(d) {
            continue;
        }
        for &(u, w) in &adj[v] {
            work.step()?;
            if dist[u].is_none_or(|x| x > d + w) {
                dist[u] = Some(d + w);
                queue.push(Reverse((d + w, u)));
            }
        }
    }
    Ok(dist)
}

use crate::solve::domains::Rng;

type Window = (Option<i128>, Option<i128>);

impl Problem {
    fn windows(&self, values: &[i128], work: &mut Work<'_>) -> Result<Vec<Window>, Unknown> {
        let n = values.len();
        // Choose a well-connected reference. It need not be the literal 0.
        let mut degree = vec![0; n];
        for e in &self.fixed {
            degree[e.from as usize] += 1;
            degree[e.to as usize] += 1;
        }
        let base = (0..n).max_by_key(|&i| degree[i]).unwrap();
        let fwd = distances(self, values, base, false, work)?;
        let back = distances(self, values, base, true, work)?;
        let lo = |i: usize| back[i].map(|d| values[i] - d);
        let hi = |i: usize| fwd[i].map(|d| values[i] + d);
        Ok((0..n).map(|i| (lo(i), hi(i))).collect())
    }

    fn checked(&self, mut values: Vec<i128>) -> Option<Vec<i128>> {
        let origin = values[0];
        for v in &mut values {
            *v -= origin;
        }
        (self.fixed.iter().all(|e| e.holds(&values))
            && (0..self.choices.len()).all(|i| !self.violated(&values, i)))
        .then_some(values)
    }

    fn read(cx: &Context, ps: &[Expr], active: &[(Edge, Expr)], cap: usize) -> Option<Self> {
        let atoms: IdMap<_, _> = active.iter().map(|&(e, v)| (v.index(), e)).collect();
        let strip = |id: u32, neg: bool| {
            let n = cx.node(id);
            if n.op == OpCode::Not {
                (n.a, !neg)
            } else {
                (id, neg)
            }
        };
        let literal = |id, neg| {
            let (id, neg) = strip(id, neg);
            atoms.get(&id).map(|&e| if neg { e.opposite() } else { e })
        };
        let mut fixed = Vec::new();
        let mut source = Vec::new();
        let mut choices = Vec::new();
        // Bound total visits, including shared disjunctions inside many
        // clauses. Do not distribute disjunctions over conjunctions.
        let mut remaining = cap.min(i32::MAX as usize);
        let mut clause = Vec::new();
        let mut pending = Vec::new();
        let mut visited = IdSet::default();
        let mut stack = Vec::new();
        let mut seen = IdSet::default();
        for (root, p) in ps.iter().enumerate() {
            stack.push((p.index(), false));
            while let Some((id, neg)) = stack.pop() {
                let (id, neg) = strip(id, neg);
                if !seen.insert((id, neg)) {
                    continue;
                }
                if seen.len() > cap {
                    return None;
                }
                let n = cx.node(id);
                match (n.op, neg) {
                    (OpCode::And, false) | (OpCode::Or, true) => {
                        stack.extend([(n.a, neg), (n.b, neg)])
                    }
                    (OpCode::Or, false) | (OpCode::And, true) => {
                        pending.push((id, neg));
                        visited.clear();
                        clause.clear();
                        while let Some((id, neg)) = pending.pop() {
                            let (id, neg) = strip(id, neg);
                            if !visited.insert((id, neg)) {
                                continue;
                            }
                            remaining = remaining.checked_sub(1)?;
                            let n = cx.node(id);
                            match (n.op, neg) {
                                (OpCode::Or, false) | (OpCode::And, true) => {
                                    pending.extend([(n.a, neg), (n.b, neg)]);
                                }
                                _ => clause.push(literal(id, neg)?),
                            }
                        }
                        // Prefer loose bounds with a stable tie break.
                        clause.sort_unstable_by_key(|e| std::cmp::Reverse((e.bound, e.from)));
                        choices.push(clause.clone().into_boxed_slice());
                    }
                    (OpCode::Sym, _) => {
                        fixed.push(literal(id, neg)?);
                        source.push(root);
                    }
                    _ => return None,
                }
            }
        }
        Some(Self {
            fixed,
            source,
            choices,
            roots: ps.len(),
        })
    }

    fn all(&self) -> ResultOfCheck {
        ResultOfCheck::Conflict((0..self.roots).collect())
    }

    fn violated(&self, values: &[i128], i: usize) -> bool {
        !self.choices[i].iter().any(|e| e.holds(values))
    }

    /// Once every literal has been oriented, a common factor can be
    /// removed even for disjunctions. Fix one true edge from each
    /// clause. Dividing every weight preserves the sign of each cycle
    /// and shortest paths still give integral potentials. This avoids
    /// artificially large time windows from the grid for strict reals.
    fn reduced(
        mut self,
        n: usize,
        work: &mut Work<'_>,
        max_conflicts: u64,
    ) -> Result<ResultOfCheck, Unknown> {
        let mut unit = 0;
        for edge in self.fixed.iter().chain(self.choices.iter().flatten()) {
            work.step()?;
            unit = super::gcd(unit, edge.bound.abs());
            if unit == 1 {
                break;
            }
        }
        if unit <= 1 {
            return self.solve(n, work, max_conflicts);
        }
        for edge in self
            .fixed
            .iter_mut()
            .chain(self.choices.iter_mut().flatten())
        {
            edge.bound /= unit;
        }
        let mut result = self.solve(n, work, max_conflicts)?;
        if let ResultOfCheck::Model(model) = &mut result {
            for x in model {
                *x = x.checked_mul(unit).ok_or_else(super::overflow)?;
            }
        }
        Ok(result)
    }

    fn solve(
        &self,
        n: usize,
        work: &mut Work<'_>,
        max_conflicts: u64,
    ) -> Result<ResultOfCheck, Unknown> {
        let first = match graph::check(n, &self.fixed, work)? {
            ResultOfCheck::Model(m) => m,
            ResultOfCheck::Conflict(cycle) => {
                let mut roots: Vec<_> = cycle.iter().map(|&i| self.source[i]).collect();
                roots.sort_unstable();
                roots.dedup();
                return Ok(ResultOfCheck::Conflict(roots));
            }
        };
        if !(0..self.choices.len()).any(|i| self.violated(&first, i)) {
            return Ok(ResultOfCheck::Model(first));
        }
        if self.crowded(n, work)? {
            return Ok(self.all());
        }
        if let Some(result) = domains::trial(self, &first, work, max_conflicts)? {
            return Ok(result);
        }
        if let Some(result) = resources::trial(self, &first, work, max_conflicts)? {
            return Ok(result);
        }
        incremental::solve(self, first, work, max_conflicts)
    }

    /// A pair of opposite strictly negative bounds separates two
    /// start times by at least the smaller gap. A clique of k such
    /// variables therefore needs a span of at least (k-1) gaps.
    fn crowded(&self, n: usize, work: &mut Work<'_>) -> Result<bool, Unknown> {
        let mut lo = vec![None; n];
        let mut hi = vec![None; n];
        for &e in &self.fixed {
            if e.from == 0 {
                let h = &mut hi[e.to as usize];
                *h = Some(e.bound.min(h.unwrap_or(e.bound)));
            } else if e.to == 0 {
                let l = &mut lo[e.from as usize];
                *l = Some((-e.bound).max(l.unwrap_or(-e.bound)));
            }
        }
        let mut neighbours = vec![Vec::new(); n];
        let mut separation = vec![i128::MAX; n];
        for clause in &self.choices {
            work.step()?;
            let &[a, b] = &**clause else { continue };
            if a.from == b.to && a.to == b.from && a.bound < 0 && b.bound < 0 {
                let (i, j) = (a.from as usize, a.to as usize);
                let gap = (-a.bound).min(-b.bound);
                neighbours[i].push(j);
                neighbours[j].push(i);
                separation[i] = separation[i].min(gap);
                separation[j] = separation[j].min(gap);
            }
        }
        let mut seen = vec![false; n];
        let mut stack = Vec::new();
        for start in 0..n {
            if seen[start] || neighbours[start].is_empty() {
                continue;
            }
            let mut size = 0;
            let mut degree = usize::MAX;
            let mut gap = i128::MAX;
            let (mut l, mut h) = (i128::MAX, i128::MIN);
            seen[start] = true;
            stack.push(start);
            while let Some(i) = stack.pop() {
                work.step()?;
                let adjacent = &mut neighbours[i];
                adjacent.sort_unstable();
                adjacent.dedup();
                degree = degree.min(adjacent.len());
                size += 1;
                gap = gap.min(separation[i]);
                l = l.min(lo[i].unwrap_or(i128::MIN));
                h = h.max(hi[i].unwrap_or(i128::MAX));
                for &j in adjacent.iter() {
                    if !seen[j] {
                        seen[j] = true;
                        stack.push(j);
                    }
                }
            }
            if degree == size - 1
                && l != i128::MIN
                && h != i128::MAX
                && h - l < (size - 1) as i128 * gap
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

type Outcome = (ResultOfCheck, crate::prove::Model);
type Decision = Result<Outcome, Unknown>;

pub(super) fn trial(
    cx: &mut Context,
    ps: &[Expr],
    active: &[(Edge, Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
    max_conflicts: u64,
) -> Option<Decision> {
    if let Some(problem) = Problem::read(cx, ps, active, cap) {
        Some(
            problem
                .reduced(n, work, max_conflicts)
                .map(|r| (r, Vec::new())),
        )
    } else {
        if !work.incremental {
            match profile::trial(cx, ps, active, n, work, cap, max_conflicts) {
                Err(why) => return Some(Err(why)),
                Ok(Some(outcome)) => return Some(Ok(outcome)),
                Ok(None) => {}
            }
        }
        incremental::mixed(cx, ps, active, n, work, cap, max_conflicts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    #[test]
    fn disjunctive_bounds_against_exhaustive_schedules() {
        let mut rng = Rng(37016);
        let mut totals = [0; 2];
        for _ in 0..1800 {
            let mut fixed = Vec::new();
            for v in 1..=4 {
                fixed.push(Edge {
                    from: v,
                    to: 0,
                    bound: 1,
                });
                fixed.push(Edge {
                    from: 0,
                    to: v,
                    bound: 2,
                });
            }
            let mut choices = Vec::new();
            for _ in 0..2 + rng.below(15) {
                let mut edge = || {
                    let from = rng.below(5) as u32;
                    let to = (from + 1 + rng.below(4) as u32) % 5;
                    Edge {
                        from,
                        to,
                        bound: rng.below(6) as i128 - 3,
                    }
                };
                let (a, b) = (edge(), edge());
                let mut clause = if rng.chance(1, 4) {
                    vec![
                        Edge { bound: -1, ..a },
                        Edge {
                            from: a.to,
                            to: a.from,
                            bound: -1,
                        },
                    ]
                } else {
                    vec![a, b]
                };
                if rng.chance(1, 3) {
                    for _ in 0..1 + rng.below(3) {
                        let from = rng.below(5) as u32;
                        let to = (from + 1 + rng.below(4) as u32) % 5;
                        clause.push(Edge {
                            from,
                            to,
                            bound: rng.below(6) as i128 - 3,
                        });
                    }
                }
                choices.push(clause.into_boxed_slice());
            }
            let ps = Problem {
                fixed,
                source: (0..8).collect(),
                choices,
                roots: 9,
            };
            let valid = |m: &[i128]| {
                ps.fixed.iter().all(|e| e.holds(m))
                    && ps
                        .choices
                        .iter()
                        .all(|pair| pair.iter().any(|e| e.holds(m)))
            };
            let possible = (0..256i128).any(|x| {
                let at = |i: u32| ((x >> i) & 3i128) - 1;
                valid(&[0, at(0), at(2), at(4), at(6)])
            });
            let mut work = Work::new(1000000, None);
            match ps.solve(5, &mut work, 10000).unwrap() {
                ResultOfCheck::Model(m) => assert!(possible && valid(&m)),
                ResultOfCheck::Conflict(_) => assert!(!possible),
            }
            let factor = (1i128 << 32) + 1;
            let scale = |&e: &Edge| Edge {
                bound: e.bound * factor,
                ..e
            };
            let scaled = Problem {
                fixed: ps.fixed.iter().map(scale).collect(),
                source: ps.source.clone(),
                choices: ps
                    .choices
                    .iter()
                    .map(|clause| clause.iter().map(scale).collect())
                    .collect(),
                roots: ps.roots,
            };
            match scaled.reduced(5, &mut work, 10000).unwrap() {
                ResultOfCheck::Model(mut m) => {
                    for v in &mut m {
                        assert_eq!(*v % factor, 0);
                        *v /= factor;
                    }
                    assert!(possible && valid(&m))
                }
                ResultOfCheck::Conflict(_) => assert!(!possible),
            }
            totals[possible as usize] += 1;
        }
        assert!(totals.into_iter().all(|n| n > 200));
    }
}
