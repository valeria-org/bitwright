//! Extract necessary capacity constraints from disjunctions of differences.
//! A pair i + p <= j or j + q <= i forbids overlap. Another alternative
//! m_i != m_j permits overlap on different machines. A clique of such
//! pairs consumes at most the number of possible machines at any time.
//!
//! The relaxation can omit constraints and shorten durations. A conflict
//! still refutes the input. A schedule is only a candidate, checked against
//! *all* input clauses, including any outside the relaxation.

use super::Rng;
use super::{Edge, IdMap, Problem, ResultOfCheck, Unknown, Work};

#[path = "insert.rs"]
mod insert;
#[path = "jobs.rs"]
mod jobs;
#[path = "slots.rs"]
mod slots;
#[path = "unary.rs"]
mod unary;

#[derive(Clone, Copy)]
struct Pair {
    time: [usize; 2],
    duration: [i128; 2],
    machines: Option<[usize; 2]>,
}

fn reversed(a: Edge, b: Edge) -> bool {
    a.to == b.from && a.from == b.to && a.to != a.from
}

fn sorted(i: usize, j: usize) -> [usize; 2] {
    [i.min(j), i.max(j)]
}

impl Pair {
    fn read(clause: &[Edge]) -> Option<Self> {
        let (mut a, mut b, machines) = match *clause {
            [a, b] => (a, b, None),
            [a, b, c, d] => {
                // In any order, find a complementary pair encoding !=.
                let pairs = [
                    (a, b, c, d),
                    (a, c, b, d),
                    (a, d, b, c),
                    (b, c, a, d),
                    (b, d, a, c),
                    (c, d, a, b),
                ];
                let (x, y, i, j) = pairs.into_iter().find(|&(x, y, i, j)| {
                    x.bound == -1 && y.bound == -1 && reversed(x, y) && reversed(i, j)
                })?;
                (i, j, Some(sorted(x.to as usize, y.to as usize)))
            }
            _ => return None,
        };
        if !reversed(a, b) || a.bound > 0 || b.bound > 0 {
            return None;
        }
        if a.to > a.from {
            std::mem::swap(&mut a, &mut b);
        }
        Some(Self {
            time: [a.to as usize, b.to as usize],
            duration: [-a.bound, -b.bound],
            machines,
        })
    }
}

struct Resource {
    tasks: Vec<usize>,
    /// Machine variables in the same order, empty for an unguarded clique.
    machines: Vec<usize>,
    base: i128,
    capacity: usize,
}

struct Task {
    var: usize,
    duration: i32,
    release: i32,
    latest: i32,
    resources: Vec<usize>,
}

struct Packing {
    tasks: Vec<Task>,
    resources: Vec<Resource>,
    // start[b] >= start[a] + lag
    links: Vec<(usize, usize, i32)>,
    epoch: i128,
    horizon: i32,
}

/// Use a machine capacity only if every edge uses the very same assignment
/// of machine variables to tasks. Pairwise guards alone do not suffice.
fn machines(group: &[usize], pairs: &IdMap<[usize; 2], Pair>) -> Option<Vec<usize>> {
    let get = |i, j| pairs[&sorted(i, j)].machines;
    let Some(initial) = get(group[0], group[1]) else {
        return Some(vec![]);
    };
    'try_first: for first in initial {
        let mut owner = vec![first];
        for &v in &group[1..] {
            let [a, b] = get(group[0], v)?;
            let other = if a == first {
                b
            } else if b == first {
                a
            } else {
                continue 'try_first;
            };
            for (&u, &m) in group.iter().zip(&owner) {
                if get(u, v) != Some(sorted(m, other)) {
                    continue 'try_first;
                }
            }
            owner.push(other);
        }
        return Some(owner);
    }
    None
}

/// A fixed chain that finishes i before j starts already implies their
/// non-overlap on *any* machine. Close these gaps in guarded cliques so
/// the capacity bound applies even if the redundant pairs were omitted.
fn complete(
    ps: &Problem,
    length: &[i128],
    neighbours: &mut [Vec<usize>],
    pairs: &mut IdMap<[usize; 2], Pair>,
    work: &mut Work<'_>,
) -> Result<(), Unknown> {
    let n = length.len();
    let mut next = vec![vec![]; n];
    let mut owner = vec![None; n];
    for (i, adj) in neighbours.iter().enumerate() {
        let mut candidates = adj.iter().filter_map(|&j| pairs[&sorted(i, j)].machines);
        if let Some([a, b]) = candidates.next() {
            owner[i] = [a, b]
                .into_iter()
                .find(|m| candidates.clone().all(|pair| pair.contains(m)));
        }
    }
    for e in &ps.fixed {
        let (i, j) = (e.to as usize, e.from as usize);
        if owner[i].is_some() && owner[j].is_some() && -e.bound >= length[i] {
            next[i].push(j);
        }
    }
    let mut stack = Vec::new();
    let mut visited = vec![n; n];
    for i in 0..n {
        let Some(a) = owner[i] else { continue };
        stack.push(i);
        visited[i] = i;
        while let Some(u) = stack.pop() {
            for &j in &next[u] {
                work.step()?;
                if visited[j] == i {
                    continue;
                }
                visited[j] = i;
                stack.push(j);
                if pairs.contains_key(&sorted(i, j)) || pairs.len() >= 262144 {
                    continue;
                }
                work.charge(neighbours[i].len())?;
                // Avoid combining unrelated resources joined by a precedence.
                if !neighbours[i]
                    .iter()
                    .any(|&v| pairs.contains_key(&sorted(j, v)))
                {
                    continue;
                }
                let time = sorted(i, j);
                pairs.insert(
                    time,
                    Pair {
                        time,
                        duration: time.map(|k| length[k]),
                        machines: Some(sorted(a, owner[j].unwrap())),
                    },
                );
                neighbours[i].push(j);
                neighbours[j].push(i);
            }
        }
    }
    Ok(())
}

impl Packing {
    fn extract(
        ps: &Problem,
        values: &[i128],
        work: &mut Work<'_>,
    ) -> Result<Option<Self>, Unknown> {
        let n = values.len();
        if ps.choices.is_empty() || ps.fixed.is_empty() || n > 4096 || ps.choices.len() > 262144 {
            return Ok(None);
        }
        let mut pairs = IdMap::default();
        let mut neighbours = vec![Vec::new(); n];
        let mut length = vec![i128::MAX; n];
        for clause in &ps.choices {
            work.step()?;
            let Some(p) = Pair::read(clause) else {
                continue;
            };
            let [i, j] = p.time;
            if pairs.insert(p.time, p).is_none() {
                neighbours[i].push(j);
                neighbours[j].push(i);
            }
            length[i] = length[i].min(p.duration[0]);
            length[j] = length[j].min(p.duration[1]);
        }
        if pairs.is_empty() {
            return Ok(None);
        }
        if pairs.values().any(|p| p.machines.is_some()) {
            complete(ps, &length, &mut neighbours, &mut pairs, work)?;
        }
        let bounds = ps.windows(values, work)?;
        let lo = |i: usize| bounds[i].0;
        let hi = |i: usize| bounds[i].1;
        let Some(epoch) = (0..n)
            .filter(|&i| !neighbours[i].is_empty())
            .filter_map(lo)
            .min()
        else {
            return Ok(None);
        };
        let mut indices = vec![None; n];
        let mut tasks = Vec::new();
        let mut horizon = 0;
        for i in 0..n {
            if neighbours[i].is_empty() || length[i] == 0 {
                continue;
            }
            let (Some(a), Some(b)) = (lo(i), hi(i)) else {
                return Ok(None);
            };
            // Keep sums over all durations and profile costs in range.
            if b - epoch + length[i] > 1_000_000 {
                return Ok(None);
            }
            let duration = length[i] as i32;
            let latest = (b - epoch) as i32;
            horizon = horizon.max(latest + duration);
            indices[i] = Some(tasks.len());
            tasks.push(Task {
                var: i,
                duration,
                release: (a - epoch) as i32,
                latest,
                resources: vec![],
            });
        }
        let mut resources = Vec::new();
        for i in 0..n {
            if indices[i].is_none() {
                continue;
            }
            for &j in &neighbours[i] {
                if indices[j].is_none() {
                    continue;
                }
                let Some(seed) = pairs.get(&sorted(i, j)) else {
                    continue;
                };
                let guarded = seed.machines.is_some();
                let mut group = vec![i, j];
                // A clique is sufficient. Maximality is unnecessary.
                for &v in &neighbours[i] {
                    work.charge(group.len())?;
                    if indices[v].is_some()
                        && group.iter().all(|&u| {
                            pairs
                                .get(&sorted(u, v))
                                .is_some_and(|p| p.machines.is_some() == guarded)
                        })
                    {
                        group.push(v);
                    }
                }
                let owners = machines(&group, &pairs);
                for (k, &v) in group.iter().enumerate() {
                    for &u in &group[..k] {
                        pairs.remove(&sorted(u, v));
                    }
                }
                let Some(machines) = owners else { continue };
                let (base, capacity) = if machines.is_empty() {
                    (0, 1)
                } else {
                    let mut a = i128::MAX;
                    let mut b = i128::MIN;
                    for &m in &machines {
                        let (Some(l), Some(h)) = (lo(m), hi(m)) else {
                            return Ok(None);
                        };
                        a = a.min(l);
                        b = b.max(h);
                    }
                    // More machines than tasks impose no further restriction.
                    (a, (b - a + 1).min(group.len() as i128) as usize)
                };
                let mut members = Vec::new();
                for v in group {
                    let id = indices[v].unwrap();
                    tasks[id].resources.push(resources.len());
                    members.push(id);
                }
                resources.push(Resource {
                    tasks: members,
                    machines,
                    base,
                    capacity,
                });
            }
        }
        if resources.is_empty() {
            return Ok(None);
        }
        let mut links = Vec::new();
        for e in &ps.fixed {
            if let (Some(a), Some(b)) = (indices[e.to as usize], indices[e.from as usize])
                && let Ok(lag) = i32::try_from(-e.bound)
                && lag > -horizon
            {
                links.push((a, b, lag));
            }
        }
        Ok(Some(Self {
            tasks,
            resources,
            links,
            epoch,
            horizon,
        }))
    }

    fn candidate(&self, first: &[i128], starts: &[i32]) -> Option<Vec<i128>> {
        let mut m = first.to_vec();
        for (t, &s) in self.tasks.iter().zip(starts) {
            m[t.var] = self.epoch + i128::from(s);
        }
        for r in &self.resources {
            if r.machines.is_empty() {
                continue;
            }
            // Colour the intervals by reusing the earliest free machine.
            let mut ids: Vec<_> = (0..r.tasks.len()).collect();
            ids.sort_unstable_by_key(|&i| starts[r.tasks[i]]);
            let mut end = vec![0; r.capacity];
            for i in ids {
                let v = r.tasks[i];
                let k = end.iter().position(|&e| e <= starts[v])?;
                end[k] = starts[v] + self.tasks[v].duration;
                m[r.machines[i]] = r.base + k as i128;
            }
        }
        Some(m)
    }

    fn finish(
        &self,
        ps: &Problem,
        first: &[i128],
        starts: &[i32],
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<i128>>, Unknown> {
        let Some(m) = self.candidate(first, starts) else {
            return Ok(None);
        };
        work.charge(ps.fixed.len())?;
        if ps.fixed.iter().all(|e| e.holds(&m)) {
            return Ok(ps.checked(m));
        }
        // Unscheduled variables (e.g. a common completion time) still
        // carry their original values. Keep a satisfied alternative per
        // disjunction, then let the graph adjust all times together.
        let mut edges = ps.fixed.clone();
        for clause in &ps.choices {
            work.charge(clause.len())?;
            let Some(&e) = clause.iter().find(|e| e.holds(&m)) else {
                return Ok(None);
            };
            edges.push(e);
        }
        Ok(match super::graph::check(first.len(), &edges, work)? {
            ResultOfCheck::Model(values) => ps.checked(values),
            // These particular choices failed. Others may still work.
            ResultOfCheck::Conflict(_) => None,
        })
    }
}

enum Answer {
    Conflict,
    Starts(Vec<i32>),
    Pass,
}

pub(super) fn trial(
    ps: &Problem,
    first: &[i128],
    work: &mut Work<'_>,
    max_conflicts: u64,
) -> Result<Option<ResultOfCheck>, Unknown> {
    let Some(d) = Packing::extract(ps, first, work)? else {
        return Ok(None);
    };
    // Price the entire occupied span uniformly before trying finer
    // windows. Every task must fit wholly inside that span.
    for r in &d.resources {
        work.charge(r.tasks.len())?;
        let (mut lo, mut hi, mut total) = (d.horizon, 0, 0i64);
        for &v in &r.tasks {
            let t = &d.tasks[v];
            lo = lo.min(t.release);
            hi = hi.max(t.latest + t.duration);
            total += i64::from(t.duration);
        }
        if total > i64::from(hi - lo) * r.capacity as i64 {
            return Ok(Some(ps.all()));
        }
    }
    let answer = match slots::solve(&d, work)? {
        Answer::Pass => match insert::solve(&d, work)? {
            Answer::Pass => unary::solve(&d, work, max_conflicts)?,
            other => other,
        },
        other => other,
    };
    Ok(match answer {
        Answer::Conflict => Some(ps.all()),
        Answer::Starts(s) => d.finish(ps, first, &s, work)?.map(ResultOfCheck::Model),
        Answer::Pass => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng as TestRng;

    fn edge(i: usize, j: usize, k: i128) -> Edge {
        Edge {
            from: j as u32,
            to: i as u32,
            bound: k,
        }
    }

    fn work() -> Work<'static> {
        Work::new(10_000_000, None)
    }

    #[test]
    fn finish_allows_the_completion_time_to_follow_the_chosen_order() {
        let fixed = vec![
            edge(0, 1, 0),
            edge(0, 2, 0),
            edge(1, 3, -2),
            edge(2, 3, -2),
            edge(3, 0, 4),
        ];
        let mut ps = Problem {
            source: (0..fixed.len()).collect(),
            roots: fixed.len() + 1,
            fixed,
            choices: vec![Box::new([edge(1, 2, -2), edge(2, 1, -2)])],
        };
        let d = Packing {
            tasks: (1..=2)
                .map(|var| Task {
                    var,
                    duration: 2,
                    release: 0,
                    latest: 2,
                    resources: vec![0],
                })
                .collect(),
            resources: vec![Resource {
                tasks: vec![0, 1],
                machines: vec![],
                base: 0,
                capacity: 1,
            }],
            links: vec![],
            epoch: 0,
            horizon: 4,
        };
        let original = [0, 0, 0, 2];
        let finish =
            |p: &Problem, starts: &[i32]| d.finish(p, &original, starts, &mut work()).unwrap();
        assert_eq!(finish(&ps, &[0, 2]), Some(vec![0, 0, 2, 4]));
        assert_eq!(finish(&ps, &[1, 2]), None);

        // A conflict under one guessed order must leave the other available.
        ps.source.push(ps.fixed.len());
        ps.roots += 1;
        ps.fixed.push(edge(2, 0, 0));
        assert_eq!(finish(&ps, &[0, 2]), None);
        assert_eq!(finish(&ps, &[2, 0]), Some(vec![0, 2, 0, 4]));
    }

    fn chains() -> Packing {
        let mut d = Packing {
            tasks: vec![],
            resources: (0..6)
                .map(|_| Resource {
                    tasks: vec![],
                    machines: vec![],
                    base: 0,
                    capacity: 1,
                })
                .collect(),
            links: vec![],
            epoch: 0,
            horizon: 6,
        };
        for job in 0..6 {
            for op in 0..6 {
                let v = d.tasks.len();
                let resource = (job + op) % 6;
                d.tasks.push(Task {
                    var: v + 1,
                    duration: 1,
                    release: op as i32,
                    latest: op as i32,
                    resources: vec![resource],
                });
                d.resources[resource].tasks.push(v);
                if op > 0 {
                    d.links.push((v - 1, v, 1));
                }
            }
        }
        d
    }

    #[test]
    fn chains_on_unit_resources_respect_time_windows_and_search_budgets() {
        let mut d = chains();
        let mut w = work();
        let Answer::Starts(s) = jobs::solve(&d, &mut w, jobs::Stage::Both).unwrap() else {
            panic!()
        };
        assert_eq!(s, (0..36).map(|i| i % 6).collect::<Vec<_>>());
        assert!(w.propagations > 0 && w.propagations <= w.limit / 4);

        let mut tiny = Work {
            limit: 500,
            ..work()
        };
        assert!(matches!(
            jobs::solve(&d, &mut tiny, jobs::Stage::Both),
            Ok(Answer::Pass)
        ));
        assert_eq!(tiny.propagations, 0);
        d.links[0].2 += 1;
        assert!(matches!(
            jobs::solve(&d, &mut work(), jobs::Stage::Both),
            Ok(Answer::Pass)
        ));
        d.links[0].2 -= 1;
        d.resources[0].capacity = 2;
        assert!(matches!(
            jobs::solve(&d, &mut work(), jobs::Stage::Both),
            Ok(Answer::Pass)
        ));
    }

    #[test]
    fn a_failed_schedule_is_never_an_infeasibility_proof() {
        let mut d = chains();
        // Force two tasks starting at zero to use the same resource.
        d.tasks[6].resources[0] = 0;
        d.resources[0].tasks.push(6);
        d.resources[1].tasks.retain(|&v| v != 6);
        let mut w = Work {
            limit: 100_000,
            ..work()
        };
        assert!(matches!(
            jobs::solve(&d, &mut w, jobs::Stage::Both),
            Ok(Answer::Pass)
        ));
        assert!(w.propagations > 10000 && w.propagations <= w.limit / 4);
    }

    #[test]
    fn guarded_resources_against_all_starts_and_machines() {
        let mut rng = TestRng(28061997);
        let mut counts = [0; 3];
        for _ in 0..2000 {
            let mut fixed = Vec::new();
            for i in 1..=8 {
                fixed.extend([edge(0, i, 0), edge(i, 0, if i <= 4 { 2 } else { 1 })]);
            }
            if rng.chance(1, 2) {
                fixed.push(edge(1, 2, -1));
            }
            let mut choices = Vec::new();
            let guard = rng.chance(3, 4);
            let malformed = rng.chance(1, 5);
            let duration: Vec<_> = (0..5).map(|_| (1 + rng.below(3)) as i128).collect();
            for i in 1..=4 {
                for j in i + 1..=4 {
                    if malformed && rng.chance(1, 4) {
                        continue;
                    }
                    let mut clause = vec![edge(i, j, -duration[i]), edge(j, i, -duration[j])];
                    if guard {
                        let m = if malformed && rng.chance(1, 3) {
                            5 + rng.below(4) as usize
                        } else {
                            4 + i
                        };
                        clause.extend([edge(m, j + 4, -1), edge(j + 4, m, -1)]);
                    }
                    let n = clause.len();
                    clause.rotate_left(rng.below(n as u64) as usize);
                    choices.push(clause.into_boxed_slice());
                }
            }
            let p = Problem {
                source: (0..fixed.len()).collect(),
                roots: fixed.len() + choices.len(),
                fixed,
                choices,
            };
            let valid = |m: &[i128]| {
                p.fixed.iter().all(|e| e.holds(m))
                    && (0..p.choices.len()).all(|i| !p.violated(m, i))
            };
            let possible = (0..81 * 16).any(|mut code| {
                let mut m = [0; 9];
                for (i, s) in m.iter_mut().enumerate().skip(1) {
                    let size = if i <= 4 { 3 } else { 2 };
                    *s = code % size;
                    code /= size;
                }
                valid(&m)
            });
            let ResultOfCheck::Model(m) =
                super::super::graph::check(9, &p.fixed, &mut work()).unwrap()
            else {
                panic!()
            };
            match trial(&p, &m, &mut work(), 10_000).unwrap() {
                Some(ResultOfCheck::Model(m)) => {
                    assert!(possible && valid(&m));
                    counts[0] += 1;
                }
                Some(ResultOfCheck::Conflict(_)) => {
                    assert!(!possible);
                    counts[1] += 1;
                }
                None => counts[2] += 1,
            }
        }
        assert!(counts.into_iter().all(|n| n > 100), "{counts:?}");
    }
}
