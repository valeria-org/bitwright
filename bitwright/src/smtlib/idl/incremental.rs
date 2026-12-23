//! Maintain a feasible potential for the assigned difference edges along
//! the SAT trail. Adding an edge can only lower distances. The old
//! potential reweights all previously active edges to nonnegative costs,
//! so one shortest-path search visits just the affected vertices. A path
//! back to the source with a strict decrease gives a negative cycle.

use super::{Edge, Limits, Problem, ResultOfCheck, Unknown, Work, sat};
use sat::Lit;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

#[path = "closure.rs"]
mod closure;
#[path = "cycles.rs"]
mod cycles;

#[derive(Clone, Copy)]
struct Arc {
    edge: Edge,
    guard: Option<Lit>,
}

struct Mark {
    source: Option<usize>,
    undo: usize,
}

struct Graph {
    values: Vec<i128>,
    out: Vec<Vec<Arc>>,
    marks: Vec<Mark>,
    undo: Vec<(usize, i128)>,
    // Per-insertion scratch, reset only at visited vertices.
    change: Vec<i128>,
    via: Vec<Option<Arc>>,
    touched: Vec<usize>,
    queue: BinaryHeap<Reverse<(i128, usize)>>,
}

impl Graph {
    fn new(values: Vec<i128>, fixed: &[Edge]) -> Self {
        let n = values.len();
        let mut out = vec![vec![]; n];
        for &edge in fixed {
            out[edge.from as usize].push(Arc { edge, guard: None });
        }
        Self {
            values,
            out,
            marks: vec![],
            undo: vec![],
            change: vec![0; n],
            via: vec![None; n],
            touched: vec![],
            queue: BinaryHeap::new(),
        }
    }

    fn rollback(&mut self, keep: usize) {
        debug_assert!(keep <= self.marks.len());
        while self.marks.len() > keep {
            let mark = self.marks.pop().unwrap();
            if let Some(i) = mark.source {
                self.out[i].pop();
            }
            while self.undo.len() > mark.undo {
                let (v, old) = self.undo.pop().unwrap();
                self.values[v] = old;
            }
        }
    }

    /// Keep a trail position even for a literal with no edge. Each
    /// accepted edge is active until the assigning literal is undone.
    fn extend(
        &mut self,
        lit: Lit,
        edge: Option<Edge>,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Lit>>, Unknown> {
        work.step()?;
        self.marks.push(Mark {
            source: None,
            undo: self.undo.len(),
        });
        let Some(edge) = edge else { return Ok(None) };
        let arc = Arc {
            edge,
            guard: Some(lit),
        };
        let source = edge.from as usize;
        if !edge.holds(&self.values) {
            let cycle = self.lower(arc, work)?;
            self.queue.clear();
            for v in self.touched.drain(..) {
                self.change[v] = 0;
                self.via[v] = None;
            }
            if cycle.is_some() {
                return Ok(cycle);
            }
        }
        self.out[source].push(arc);
        self.marks.last_mut().unwrap().source = Some(source);
        Ok(None)
    }

    fn lower(&mut self, arc: Arc, work: &mut Work<'_>) -> Result<Option<Vec<Lit>>, Unknown> {
        let (u, v) = (arc.edge.from as usize, arc.edge.to as usize);
        let d = self.values[u] + arc.edge.bound - self.values[v];
        self.change[v] = d;
        self.touched.push(v);
        self.queue.push(Reverse((d, v)));
        while let Some(Reverse((delta, i))) = self.queue.pop() {
            work.step()?;
            if self.change[i] != delta {
                continue;
            }
            if i == u {
                return self.explain(arc, work).map(Some);
            }
            self.undo.push((i, self.values[i]));
            self.values[i] += delta;
            for &a in &self.out[i] {
                work.step()?;
                let j = a.edge.to as usize;
                // At a settled target this expression is nonnegative.
                // Otherwise it is the tentative distance change relative
                // to the old potential at that target.
                let new = self.values[i] + a.edge.bound - self.values[j];
                if new < self.change[j] {
                    if self.change[j] == 0 {
                        self.touched.push(j);
                    }
                    self.via[j] = Some(a);
                    self.change[j] = new;
                    self.queue.push(Reverse((new, j)));
                }
            }
        }
        Ok(None)
    }

    /// A theory lemma is trusted by Boolean conflict analysis. Verify
    /// the actual path and sum before excluding the conjunction of guards.
    fn explain(&self, new: Arc, work: &mut Work<'_>) -> Result<Vec<Lit>, Unknown> {
        let invalid = || Unknown::Unsupported("invalid difference cycle".into());
        let mut clause = vec![!new.guard.unwrap()];
        let mut weight = new.edge.bound;
        let mut v = new.edge.from;
        let mut remaining = self.values.len();
        while v != new.edge.to {
            work.step()?;
            remaining = remaining.checked_sub(1).ok_or_else(invalid)?;
            let a = self.via[v as usize].ok_or_else(invalid)?;
            if a.edge.to != v {
                return Err(invalid());
            }
            weight += a.edge.bound;
            if let Some(l) = a.guard {
                clause.push(!l);
            }
            v = a.edge.from;
        }
        if weight >= 0 {
            return Err(invalid());
        }
        Ok(clause)
    }
}

/// Reuse the difference search for a private, already encoded candidate.
/// Only affirmative answers transfer back to the caller, which checks
/// all original rows against the resulting point.
pub(in super::super) fn candidate(
    sat: &mut sat::Solver,
    edges: &[Option<Edge>],
    n: usize,
    work: &mut Work<'_>,
    max_conflicts: u64,
) -> Option<(Vec<i128>, Vec<bool>)> {
    let mut graph = Graph::new(vec![0; n], &[]);
    let bits = match run(&mut graph, sat, edges, work, max_conflicts) {
        Ok(answer) => answer?,
        Err(Unknown::Budget { .. }) => {
            // A final batch might exceed the local propagation budget.
            work.propagations = work.limit;
            return None;
        }
        Err(_) => return None,
    };
    let origin = graph.values[0];
    for x in &mut graph.values {
        *x -= origin;
    }
    Some((graph.values, bits))
}

pub(super) fn solve(
    p: &Problem,
    first: Vec<i128>,
    work: &mut Work<'_>,
    max_conflicts: u64,
) -> Result<ResultOfCheck, Unknown> {
    let mut sat = sat::Solver::new();
    let mut edges = Vec::new();
    for clause in &p.choices {
        work.charge(clause.len())?;
        if let &[a, b] = &**clause {
            sat.new_var();
            // SAT initially picks the negative literal, hence a first.
            edges.extend([Some(b), Some(a)]);
        } else {
            let lits: Vec<_> = clause
                .iter()
                .map(|&e| {
                    edges.extend([Some(e), None]);
                    Lit::pos(sat.new_var())
                })
                .collect();
            sat.add_clause(&lits);
        }
    }
    let mut graph = Graph::new(first, &p.fixed);
    match run(&mut graph, &mut sat, &edges, work, max_conflicts)? {
        Some(_) => p
            .checked(graph.values)
            .map(ResultOfCheck::Model)
            .ok_or_else(|| Unknown::Unsupported("invalid difference model".into())),
        None => Ok(p.all()),
    }
}

fn run(
    graph: &mut Graph,
    sat: &mut sat::Solver,
    edges: &[Option<Edge>],
    work: &mut Work<'_>,
    max_conflicts: u64,
) -> Result<Option<Vec<bool>>, Unknown> {
    let mut dense = closure::Closure::new(graph, edges, work)?;
    let initial = work.conflicts;
    let (c0, p0) = (sat.conflicts, sat.propagations);
    let limits = Limits {
        conflicts: max_conflicts.saturating_sub(initial),
        propagations: work.limit.saturating_sub(work.propagations),
    };
    let mut previous = 0;
    let answer = sat.solve_with_theory(limits, |trail, keep, c, propagations| {
        work.conflicts = initial + c;
        work.charge((propagations - previous) as usize)?;
        previous = propagations;
        let keep = if let Some(matrix) = &mut dense {
            match matrix.check(trail, keep, work)? {
                closure::Step::Continue(result) => return Ok(result),
                closure::Step::Sparse => {
                    // Replay the current trail once on the sparse graph.
                    // All already learned implications remain valid.
                    dense = None;
                    0
                }
            }
        } else {
            keep
        };
        graph.rollback(keep);
        for &lit in &trail[keep..] {
            if let Some(cycle) = graph.extend(lit, edges[lit.0 as usize], work)? {
                return Ok(Some(cycle));
            }
        }
        Ok::<_, Unknown>(None)
    })?;
    work.conflicts = initial + (sat.conflicts - c0);
    work.charge((sat.propagations - p0 - previous) as usize)?;
    match answer {
        sat::Answer::Sat(v) => {
            if let Some(matrix) = dense {
                matrix.model(&mut graph.values);
            }
            Ok(Some(v))
        }
        sat::Answer::Unsat => Ok(None),
        sat::Answer::Unknown => Err(work.budget()),
    }
}

/// For general Boolean structure, let the existing circuit encoder name
/// each comparison, with the original terms available for model replay.
pub(super) fn mixed(
    cx: &mut super::Context,
    ps: &[super::Expr],
    active: &[(Edge, super::Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
    max_conflicts: u64,
) -> Option<super::Decision> {
    use super::super::boolean;
    let boolean::Encoding {
        mut sat,
        bounds,
        symbols,
    } = match boolean::encode(cx, ps, active, work, cap, boolean::Mode::Incremental) {
        Err(why) => return Some(Err(why)),
        Ok(input) => input?,
    };
    let edges: Vec<_> = bounds
        .into_iter()
        .map(|b| {
            b.map(|(i, neg)| {
                let e = active[i].0;
                if neg { e.opposite() } else { e }
            })
        })
        .collect();
    if !work.incremental
        && edges.len() >= 32
        && let Err(why) = boolean::common_bounds(
            &mut sat,
            &edges,
            |e| (e.from, e.to),
            |a, b| a.bound >= b.bound,
            work,
        )
    {
        return Some(Err(why));
    }
    // No edge is active yet. Any initial potential is feasible.
    // Different starting values avoid accidental aliases at zero
    // between otherwise unrelated array indices.
    let first = if work.spread_indices {
        (0..n).map(|i| i as i128).collect()
    } else {
        vec![0; n]
    };
    // Array refinement can introduce thousands of related index
    // tests. Seed short cycles on the first encoding and again after
    // substantial growth. Reused SAT clauses stay in this check only.
    if work.spread_indices
        && (65..=8192).contains(&n)
        && active.len() > work.cycle_threshold
        && active.len() <= 30_000
    {
        if let Err(why) = cycles::seed(&mut sat, &edges, n, work) {
            return Some(Err(why));
        }
        work.cycle_threshold = active.len() + active.len() / 2;
    }
    let mut graph = Graph::new(first, &[]);
    let result = run(&mut graph, &mut sat, &edges, work, max_conflicts);
    if let Some(cache) = &mut work.circuit
        && matches!(result, Ok(Some(_)))
    {
        cache.sat = Some(sat);
    }
    Some(result.map(|result| {
        if let Some(bits) = result {
            let origin = graph.values[0];
            for v in &mut graph.values {
                *v -= origin;
            }
            let m = boolean::model(&symbols, &bits);
            (ResultOfCheck::Model(graph.values), m)
        } else {
            (ResultOfCheck::Conflict((0..ps.len()).collect()), Vec::new())
        }
    }))
}

#[cfg(test)]
mod tests {
    use super::super::graph;
    use super::*;
    use crate::testutil::Rng;

    fn work() -> Work<'static> {
        Work::new(10_000_000, None)
    }

    #[test]
    fn reversible_distances_and_lemmas_match_fresh_graphs() {
        let mut rng = Rng(653475);
        let mut cycles = 0;
        for _ in 0..250 {
            let n = 2 + rng.below(10) as usize;
            let make = |rng: &mut Rng| {
                let from = rng.below(n as u64) as u32;
                let to = (from + 1 + rng.below(n as u64 - 1) as u32) % n as u32;
                Edge {
                    from,
                    to,
                    bound: rng.below(15) as i128 - 7,
                }
            };
            let fixed: Vec<_> = (0..n)
                .map(|_| {
                    let e = make(&mut rng);
                    Edge {
                        bound: e.bound.abs() + i128::from(e.to) - i128::from(e.from),
                        ..e
                    }
                })
                .collect();
            let ResultOfCheck::Model(m) = graph::check(n, &fixed, &mut work()).unwrap() else {
                panic!()
            };
            let mut g = Graph::new(m, &fixed);
            let mut trail = Vec::new();
            for _ in 0..80 {
                if !trail.is_empty() && rng.chance(1, 5) {
                    let k = rng.below(trail.len() as u64) as usize;
                    g.rollback(k);
                    trail.truncate(k);
                }
                let candidate = if rng.chance(1, 8) {
                    None
                } else {
                    Some(make(&mut rng))
                };
                let old = g.values.clone();
                let lit = Lit::new(trail.len() as u32, rng.chance(1, 2));
                let cycle = g.extend(lit, candidate, &mut work()).unwrap();
                trail.push((lit, candidate));
                let mut all = fixed.clone();
                all.extend(trail.iter().filter_map(|&(_, e)| e));
                match graph::check(n, &all, &mut work()).unwrap() {
                    ResultOfCheck::Model(m) => {
                        assert!(cycle.is_none());
                        for (i, &v) in g.values.iter().enumerate() {
                            assert_eq!(v - g.values[0], m[i]);
                        }
                    }
                    ResultOfCheck::Conflict(_) => {
                        let mut witness = fixed.clone();
                        for l in cycle.unwrap() {
                            let (assigned, e) = trail[l.var() as usize];
                            assert_eq!(!l, assigned);
                            witness.push(e.unwrap());
                        }
                        assert!(matches!(
                            graph::check(n, &witness, &mut work()).unwrap(),
                            ResultOfCheck::Conflict(_)
                        ));
                        cycles += 1;
                        trail.pop();
                        g.rollback(trail.len());
                        assert_eq!(g.values, old);
                    }
                }
            }
        }
        assert!(cycles > 2000);
    }
}
