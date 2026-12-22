//! For small graphs keep the full shortest-path closure. If the distance
//! v -> u is now below -w, the selector for u -> v with weight w is
//! impossible. Explain that implication by the actual path. This avoids
//! deciding the selector and later discovering the same negative cycle.

use super::{Arc, Edge, Graph, Lit, Unknown, Work};

const MAX_VERTICES: usize = 64;
const MAX_CHANGES: usize = 512 * 1024;
// With at most 64 vertices a simple path and a further edge fit in
// 59 signed bits. Skip this accelerator on larger weights.
const MAX_WEIGHT: i128 = 1 << 52;
const INF: i64 = i64::MAX / 4;

struct Change {
    cell: usize,
    distance: i64,
    first: u32,
}

pub(super) struct Closure {
    n: usize,
    distance: Vec<i64>,
    first: Vec<u32>,
    arcs: Vec<Arc>,
    // For each cell v -> u, the selectors for edges u -> v.
    reverse: Vec<Vec<u32>>,
    by_lit: Vec<Option<u32>>,
    pending: Vec<u32>,
    assigned: Vec<Option<Lit>>,
    undo: Vec<Change>,
    marks: Vec<(usize, usize)>,
}

pub(super) enum Step {
    Continue(Option<Vec<Lit>>),
    Sparse,
}

impl Closure {
    pub(super) fn new(
        graph: &Graph,
        edges: &[Option<Edge>],
        work: &mut Work<'_>,
    ) -> Result<Option<Self>, Unknown> {
        let n = graph.values.len();
        if n > MAX_VERTICES
            || edges.len() > 32768
            || graph.out.iter().map(Vec::len).sum::<usize>() > 32768
        {
            return Ok(None);
        }
        let mut d = Self {
            n,
            distance: vec![INF; n * n],
            first: vec![u32::MAX; n * n],
            arcs: vec![],
            reverse: vec![vec![]; n * n],
            by_lit: vec![None; edges.len()],
            pending: vec![],
            assigned: vec![None; edges.len() / 2],
            undo: vec![],
            marks: vec![],
        };
        for i in 0..n {
            d.distance[i * n + i] = 0;
        }
        for &a in graph.out.iter().flatten() {
            if a.edge.bound.abs() > MAX_WEIGHT {
                return Ok(None);
            }
            let id = d.arcs.len() as u32;
            d.arcs.push(a);
            if !d.add(id, work)? {
                return Ok(None);
            }
            d.undo.clear(); // fixed edges are never retracted
        }
        for (i, &e) in edges.iter().enumerate() {
            let Some(edge) = e else { continue };
            if edge.bound.abs() > MAX_WEIGHT {
                return Ok(None);
            }
            let id = d.arcs.len() as u32;
            d.by_lit[i] = Some(id);
            d.arcs.push(Arc {
                edge,
                guard: Some(Lit(i as u32)),
            });
            let cell = edge.to as usize * n + edge.from as usize;
            d.reverse[cell].push(id);
            if d.distance[cell] + (edge.bound as i64) < 0 {
                d.pending.push(id);
            }
        }
        Ok(Some(d))
    }

    /// The new shortest path i -> j uses a -> b at most once if no
    /// negative cycle was introduced. Distances into a and out of b
    /// are then unchanged, so the matrix can be updated in place.
    fn add(&mut self, id: u32, work: &mut Work<'_>) -> Result<bool, Unknown> {
        let e = self.arcs[id as usize].edge;
        let (a, b, w, n) = (e.from as usize, e.to as usize, e.bound as i64, self.n);
        if self.distance[a * n + b] <= w {
            return Ok(true);
        }
        if self.distance[b * n + a] + w < 0 {
            return Ok(false);
        }
        work.charge(n * 2)?;
        let mut targets = [0; MAX_VERTICES];
        let mut count = 0;
        for j in 0..n {
            if self.distance[b * n + j] != INF
                && w + self.distance[b * n + j] < self.distance[a * n + j]
            {
                targets[count] = j;
                count += 1;
            }
        }
        for i in 0..n {
            let prefix = self.distance[i * n + a];
            if prefix == INF || prefix + w >= self.distance[i * n + b] {
                continue;
            }
            let step = if i == a { id } else { self.first[i * n + a] };
            work.charge(count)?;
            for &j in &targets[..count] {
                let cell = i * n + j;
                let bound = prefix + w + self.distance[b * n + j];
                let old = self.distance[cell];
                if bound >= old {
                    continue;
                }
                self.undo.push(Change {
                    cell,
                    distance: old,
                    first: self.first[cell],
                });
                self.distance[cell] = bound;
                self.first[cell] = step;
                work.charge(self.reverse[cell].len())?;
                for &guard in &self.reverse[cell] {
                    let arc = self.arcs[guard as usize];
                    let cost = arc.edge.bound as i64;
                    if bound + cost < 0
                        && old + cost >= 0
                        && self.assigned[arc.guard.unwrap().var() as usize].is_none()
                    {
                        self.pending.push(guard);
                    }
                }
            }
        }
        Ok(true)
    }

    fn reason(&self, id: u32, work: &mut Work<'_>) -> Result<Vec<Lit>, Unknown> {
        let invalid = || Unknown::Unsupported("invalid difference path".into());
        let a = self.arcs[id as usize];
        let mut c = vec![!a.guard.unwrap()];
        let (mut current, end) = (a.edge.to, a.edge.from);
        let mut sum = a.edge.bound;
        for _ in 0..self.n {
            if current == end && sum < 0 {
                return Ok(c);
            }
            work.step()?;
            let first = self.first[current as usize * self.n + end as usize];
            let step = self.arcs.get(first as usize).ok_or_else(invalid)?;
            if step.edge.from != current {
                return Err(invalid());
            }
            if let Some(lit) = step.guard {
                if self.assigned[lit.var() as usize] != Some(lit) {
                    return Err(invalid());
                }
                c.push(!lit);
            }
            sum += step.edge.bound;
            current = step.edge.to;
        }
        Err(invalid())
    }

    pub(super) fn check(
        &mut self,
        trail: &[Lit],
        keep: usize,
        work: &mut Work<'_>,
    ) -> Result<Step, Unknown> {
        if keep < self.marks.len() {
            // Previously queued implications can always be rediscovered
            // as conflicts. Never use an explanation across a rollback.
            self.pending.clear();
        }
        while self.marks.len() > keep {
            let (before, v) = self.marks.pop().unwrap();
            self.assigned[v] = None;
            while self.undo.len() > before {
                let old = self.undo.pop().unwrap();
                self.distance[old.cell] = old.distance;
                self.first[old.cell] = old.first;
            }
        }
        for &lit in &trail[keep..] {
            work.step()?;
            let v = lit.var() as usize;
            self.assigned[v] = Some(lit);
            self.marks.push((self.undo.len(), v));
            if let Some(id) = self.by_lit[lit.0 as usize]
                && !self.add(id, work)?
            {
                return Ok(Step::Continue(Some(self.reason(id, work)?)));
            }
            if self.undo.len() > MAX_CHANGES {
                return Ok(Step::Sparse);
            }
        }
        while let Some(id) = self.pending.pop() {
            let l = self.arcs[id as usize].guard.unwrap();
            if self.assigned[l.var() as usize].is_none() {
                return Ok(Step::Continue(Some(self.reason(id, work)?)));
            }
        }
        Ok(Step::Continue(None))
    }

    pub(super) fn model(&self, values: &mut [i128]) {
        // Shortest distances from a virtual source with free edges.
        for (j, v) in values.iter_mut().enumerate() {
            *v = i128::from(
                (0..self.n)
                    .map(|i| self.distance[i * self.n + j])
                    .min()
                    .unwrap(),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::graph::{self, ResultOfCheck};
    use super::*;
    use crate::testutil::Rng;

    fn work() -> Work<'static> {
        Work {
            conflicts: 0,
            propagations: 0,
            limit: 10_000_000,
            deadline: None,
        }
    }

    fn distances(n: usize, edges: &[Edge]) -> Option<Vec<i64>> {
        let mut d = vec![INF; n * n];
        for i in 0..n {
            d[i * n + i] = 0;
        }
        for e in edges {
            let at = e.from as usize * n + e.to as usize;
            d[at] = d[at].min(e.bound as i64);
        }
        for k in 0..n {
            for i in 0..n {
                for j in 0..n {
                    if d[i * n + k] != INF && d[k * n + j] != INF {
                        d[i * n + j] = d[i * n + j].min(d[i * n + k] + d[k * n + j]);
                    }
                }
            }
        }
        (0..n).all(|i| d[i * n + i] >= 0).then_some(d)
    }

    #[test]
    fn distances_and_implications_survive_changing_prefixes() {
        let mut rng = Rng(18963);
        let mut implications = 0;
        let mut conflicts = 0;
        for _ in 0..300 {
            let n = 2 + rng.below(7) as usize;
            let make = |rng: &mut Rng| {
                let from = rng.below(n as u64) as u32;
                let to = (from + 1 + rng.below(n as u64 - 1) as u32) % n as u32;
                Edge {
                    from,
                    to,
                    bound: rng.below(21) as i128 - 10,
                }
            };
            let fixed: Vec<_> = (0..n)
                .map(|_| {
                    let e = make(&mut rng);
                    Edge {
                        bound: e.bound.abs(),
                        ..e
                    }
                })
                .collect();
            let guards: Vec<_> = (0..48).map(|_| Some(make(&mut rng))).collect();
            let graph = Graph::new(vec![0; n], &fixed);
            let mut d = Closure::new(&graph, &guards, &mut work()).unwrap().unwrap();
            let mut trail = Vec::new();
            for _ in 0..40 {
                let keep = if trail.len() == 24 || rng.chance(1, 6) {
                    rng.below(trail.len() as u64 + 1) as usize
                } else {
                    trail.len()
                }
                .min(23);
                trail.truncate(keep);
                trail.push(Lit::new(keep as u32, rng.chance(1, 2)));
                let mut all = fixed.clone();
                all.extend(trail.iter().map(|l| guards[l.0 as usize].unwrap()));
                let fresh = distances(n, &all);
                let mut retained = keep;
                loop {
                    let Step::Continue(clause) = d.check(&trail, retained, &mut work()).unwrap()
                    else {
                        panic!()
                    };
                    let Some(c) = clause else {
                        assert_eq!(fresh.as_ref(), Some(&d.distance));
                        break;
                    };
                    assert!(c[1..].iter().all(|l| trail.contains(&!*l)));
                    let mut witness = fixed.clone();
                    witness.extend(c.iter().map(|l| guards[(!*l).0 as usize].unwrap()));
                    assert!(matches!(
                        graph::check(n, &witness, &mut work()).unwrap(),
                        ResultOfCheck::Conflict(_)
                    ));
                    if trail.contains(&!c[0]) {
                        assert!(fresh.is_none());
                        trail.pop();
                        conflicts += 1;
                        break;
                    }
                    assert!(!trail.contains(&c[0]));
                    retained = trail.len();
                    implications += 1;
                }
            }
        }
        assert!(implications > 1000 && conflicts > 1000);
    }
}
