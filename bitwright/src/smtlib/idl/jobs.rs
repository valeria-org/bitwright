//! Candidate schedules for chains of operations on unit-capacity resources.
//! Each task can have one predecessor and successor on its chain and one
//! on its resource. Keep the chain order fixed. The resource orders are
//! heuristic and cannot justify a conflict.
use super::{Answer, Packing, Rng, Unknown, Work};

const MAX_DISPLACEMENT: usize = 24;
const MAX_TASKS: usize = 768;
// Small instances can cheaply rebuild their canonical traversal.
const REPAIR_MIN: usize = 320;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Moves {
    // Stay on the critical block.
    Local,
    // Move a job past the far end of a block.
    Across,
    // Move the first job of a block farther down its resource list.
    First,
}

struct Iteration {
    moves: Moves,
    step: u32,
    diversify: bool,
}

struct Jobs {
    // The task durations, delays, edges and distances have a sentinel at n. Its duration
    // and both distances are zero, so a missing dependency costs nothing.
    duration: Vec<i32>,
    // Each pair is indexed in forward and reverse order. A latest
    // start is equivalent to a minimum delay after the task finishes.
    delay: Vec<[i32; 2]>,
    job: Vec<[usize; 2]>,
    machine: Vec<[usize; 2]>,
    dist: Vec<[i32; 2]>,
    degree: Vec<u8>,
    changing: [usize; 2],
    marked: Vec<u8>,
    endpoints: Vec<usize>,
    rank: Vec<usize>,
    shifted: Vec<usize>,
    order: Vec<usize>,
    // Deprioritize restoring a recently reversed pair until this step,
    // unless the move could improve the best known schedule.
    tabu: Vec<u32>,
}

impl Jobs {
    fn new(d: &Packing) -> Option<Self> {
        let n = d.tasks.len();
        if d.links.is_empty()
            || d.resources.iter().any(|r| r.capacity != 1)
            || d.tasks
                .iter()
                .any(|t| t.resources.len() != 1 || t.duration <= 0)
        {
            return None;
        }
        let mut job = vec![[n; 2]; n + 1];
        for &(a, b, lag) in &d.links {
            if lag != d.tasks[a].duration || job[a][1] != n || job[b][0] != n {
                return None;
            }
            job[a][1] = b;
            job[b][0] = a;
        }
        let mut duration: Vec<_> = d.tasks.iter().map(|t| t.duration).collect();
        duration.push(0);
        let mut delay: Vec<_> = d
            .tasks
            .iter()
            .map(|t| [t.release, d.horizon - t.latest - t.duration])
            .collect();
        delay.push([0; 2]);
        Some(Self {
            machine: vec![[n; 2]; n + 1],
            dist: vec![[0; 2]; n + 1],
            degree: vec![0; n],
            changing: [0, n],
            marked: vec![0; n + 1],
            // A successor that already includes this tail delay
            // dominates its predecessor in the makespan calculation.
            endpoints: (0..n)
                .filter(|&v| {
                    let succ = job[v][1];
                    succ == n || delay[v][1] > delay[succ][1] + duration[succ]
                })
                .collect(),
            rank: vec![n; n + 1],
            duration,
            delay,
            job,
            shifted: Vec::with_capacity(n),
            order: Vec::with_capacity(n),
            tabu: vec![0; n * n],
        })
    }

    /// Repeatedly schedule one available operation on the resource
    /// with the earliest possible completion. Only competing tasks
    /// that can start before that time need to be considered.
    fn seed(
        &mut self,
        d: &Packing,
        mode: usize,
        rng: &mut Rng,
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        let n = d.tasks.len();
        let mut ends = vec![n; d.resources.len()];
        let mut open: Vec<_> = (0..n).filter(|&i| self.job[i][0] == n).collect();
        self.order.clear();
        self.machine.fill([n; 2]);
        work.charge(self.tabu.len())?;
        self.tabu.fill(0);
        for _ in 0..n {
            if open.is_empty() {
                return Ok(false);
            }
            work.charge(open.len() * 2)?;
            let res = |i: usize| d.tasks[i].resources[0];
            let earliest = |i: usize| {
                self.delay[i][0]
                    .max(self.dist[self.job[i][0]][0])
                    .max(self.dist[ends[res(i)]][0])
            };
            let &pivot = open
                .iter()
                .min_by_key(|&&i| earliest(i) + self.duration[i])
                .unwrap();
            let finish = earliest(pivot) + self.duration[pivot];
            let mut best = (i32::MIN, 0);
            let mut select = 0;
            for (j, &i) in open.iter().enumerate() {
                if res(i) != res(pivot) || earliest(i) >= finish {
                    continue;
                }
                let remain = self.duration[i] + self.delay[i][1];
                let key = match mode {
                    0 => remain,
                    1 => self.delay[i][1],
                    2 => -earliest(i),
                    3 => -self.duration[i],
                    4 => remain - earliest(i),
                    5 => remain + self.duration[i],
                    _ => 0,
                };
                let score = (key, rng.next());
                if score > best {
                    best = score;
                    select = j;
                }
            }
            let i = open.swap_remove(select);
            self.dist[i][0] = earliest(i) + self.duration[i];
            let last = std::mem::replace(&mut ends[res(i)], i);
            if last != n {
                self.machine[last][1] = i;
                self.machine[i][0] = last;
            }
            if self.job[i][1] != n {
                open.push(self.job[i][1]);
            }
        }
        Ok(true)
    }

    /// Earliest start (or minimum time after completion) imposed by
    /// the chain and the time window, ignoring the resource order.
    fn cost(&self, i: usize, side: usize) -> i32 {
        self.delay[i][side].max(self.dist[self.job[i][side]][side])
    }

    /// Compute longest paths through the task order in both directions.
    /// No topological ordering means this particular schedule is cyclic.
    fn paths(&mut self) -> Option<i32> {
        let n = self.degree.len();
        // A seed or a restored order needs a full topological sort.
        // Afterwards only one interval of the order can have changed.
        if self.order.is_empty() {
            self.changing = [0, n];
            for v in 0..n {
                self.degree[v] = u8::from(self.job[v][0] != n) + u8::from(self.machine[v][0] != n);
                if self.degree[v] == 0 {
                    self.order.push(v);
                }
            }
            for k in 0..n {
                let &i = self.order.get(k)?;
                self.rank[i] = k;
                self.dist[i][0] =
                    self.cost(i, 0).max(self.dist[self.machine[i][0]][0]) + self.duration[i];
                for v in [self.job[i][1], self.machine[i][1]] {
                    if v != n {
                        self.degree[v] -= 1;
                        if self.degree[v] == 0 {
                            self.order.push(v);
                        }
                    }
                }
            }
        } else {
            // Predecessors before the splice and successors beyond it
            // retain their old longest path in the corresponding direction.
            for &i in &self.order[self.changing[0]..] {
                self.dist[i][0] =
                    self.cost(i, 0).max(self.dist[self.machine[i][0]][0]) + self.duration[i];
            }
        }
        for &i in self.order[..self.changing[1]].iter().rev() {
            self.dist[i][1] =
                self.cost(i, 1).max(self.dist[self.machine[i][1]][1]) + self.duration[i];
        }
        self.endpoints
            .iter()
            .map(|&i| self.dist[i][0] + self.delay[i][1])
            .max()
    }

    /// After moving a past b, only the new dependency b -> a points
    /// backwards in the previous order. Move a and all its descendants
    /// in this interval just after b. Encountering b again means a cycle.
    fn repair(&mut self, a: usize, b: usize) -> bool {
        let first = self.rank[a];
        let last = self.rank[b];
        self.changing = [first, last + 1];
        self.shifted.clear();
        let mut dest = first;
        self.marked[a] = 1;
        for i in first..=last {
            let v = self.order[i];
            if (self.marked[v] | self.marked[self.job[v][0]] | self.marked[self.machine[v][0]]) != 0
            {
                self.marked[v] = 1;
                self.shifted.push(v);
            } else {
                self.order[dest] = v;
                self.rank[v] = dest;
                dest += 1;
            }
        }
        let ok = self.marked[b] == 0;
        for &v in &self.shifted {
            self.marked[v] = 0;
            self.rank[v] = dest;
            self.order[dest] = v;
            dest += 1;
        }
        if !ok {
            self.order.clear();
        }
        ok
    }

    /// Splice the resource list in either traversal direction.
    fn tie(&mut self, a: usize, b: usize, head: usize) {
        let n = self.degree.len();
        if a != n {
            self.machine[a][1 - head] = b;
        }
        if b != n {
            self.machine[b][head] = a;
        }
    }

    /// Move a task across part of a critical block, possibly beyond it.
    /// Estimate the resulting length using distances at the block
    /// boundaries. The next iteration recomputes the exact distances.
    fn move_task(
        &mut self,
        span: i32,
        record: i32,
        iteration: Iteration,
        rng: &mut Rng,
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        let n = self.degree.len();
        let Iteration {
            moves,
            step,
            diversify,
        } = iteration;
        let mut best = (true, i32::MAX, u64::MAX);
        let mut choose = None;
        let mut visits = 0;
        let indexed = n >= REPAIR_MIN && moves == Moves::First;
        for (index, &v) in self.order.iter().enumerate() {
            let u = if indexed { index } else { v };
            if self.dist[u][0] + self.dist[u][1] - self.duration[u] != span {
                continue;
            }
            // Try moving u later, then earlier. In each traversal
            // head measures distance from the side we started at.
            for head in 0..2 {
                let tail = 1 - head;
                let start = self.cost(u, head) + self.dist[u][tail] == span;
                let mut begin = self.dist[self.machine[u][head]][head];
                let mut lower = 0;
                let mut up = u;
                let mut blocked = false;
                let mut inside = true;
                let mut passed = false;
                for offset in 0..MAX_DISPLACEMENT {
                    visits += 1;
                    let v = self.machine[up][tail];
                    if v == n {
                        break;
                    }
                    inside &= self.dist[up][head] + self.dist[v][tail] == span;
                    if !inside {
                        let extend = match moves {
                            Moves::Local => false,
                            Moves::Across => passed,
                            Moves::First => start,
                        };
                        if offset == 0 || !extend {
                            break;
                        }
                    }

                    let successor = self.job[u][tail];
                    if successor == v || self.dist[successor][tail] > self.dist[v][tail] {
                        break;
                    }
                    begin = begin.max(self.cost(v, head)) + self.duration[v];
                    lower = lower.max(begin + self.cost(v, tail));
                    let after = self.machine[v][tail];
                    let left = begin.max(self.cost(u, head)) + self.duration[u];
                    let estimate = lower.max(left + self.cost(u, tail).max(self.dist[after][tail]));
                    let end = self.cost(v, tail) + self.dist[v][head] == span;
                    let mark = if head == 0 { v * n + u } else { u * n + v };
                    blocked |= self.tabu[mark] > step;
                    up = v;
                    // An adjacent swap occurs in both directions. Longer
                    // moves must touch an endpoint of a critical block.
                    if offset == 0 && head == 1 {
                        continue;
                    }
                    passed = end || (passed && moves != Moves::Local);
                    if !start && !passed {
                        continue;
                    }
                    let score = (
                        blocked && estimate >= record,
                        if diversify { 0 } else { estimate },
                        rng.next(),
                    );
                    if score < best {
                        best = score;
                        choose = Some((u, v, head));
                    }
                }
            }
        }
        work.charge(visits)?;
        let Some((u, v, head)) = choose else {
            return Ok(false);
        };
        let tail = 1 - head;
        let mut x = u;
        let until = if moves == Moves::First && n >= REPAIR_MIN {
            step + 19 + rng.pick(9) as u32
        } else if moves == Moves::First {
            step + 12 + rng.pick(8) as u32
        } else {
            step + 7 + rng.pick(9) as u32
        };
        while x != v {
            x = self.machine[x][tail];
            let idx = if head == 0 { u * n + x } else { x * n + u };
            self.tabu[idx] = until;
        }
        let pred = self.machine[u][head];
        let next = self.machine[u][tail];
        let after = self.machine[v][tail];
        self.tie(pred, next, head);
        self.tie(v, u, head);
        self.tie(u, after, head);
        if n < REPAIR_MIN {
            self.order.clear();
            return Ok(true);
        }
        let (a, b) = if head == 0 { (u, v) } else { (v, u) };
        work.charge(self.rank[b] - self.rank[a] + 1)?;
        Ok(self.repair(a, b))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Stage {
    Initial,
    Retry,
    Both,
}

pub(super) fn solve(d: &Packing, work: &mut Work<'_>, stage: Stage) -> Result<Answer, Unknown> {
    let n = d.tasks.len();
    // Reserve most of a finite budget for exact search. Seeding clears
    // n² tabu entries then scans at most n open tasks twice per task.
    // A move examines at most MAX_DISPLACEMENT tasks in both directions.
    if d.links.is_empty() || !(32..=MAX_TASKS).contains(&n) {
        return Ok(Answer::Pass);
    }
    let seed_cost = (3 * n * n) as u64;
    let step_cost = ((7 + 2 * MAX_DISPLACEMENT) * n) as u64;
    let allowance = work.limit.saturating_sub(work.propagations) / 4;
    if allowance < seed_cost + step_cost {
        return Ok(Answer::Pass);
    }
    let stop = work.propagations + allowance;
    let Some(mut jobs) = Jobs::new(d) else {
        return Ok(Answer::Pass);
    };
    // Pause before the expensive retries if exact search is available.
    // Otherwise retry near misses (within an eighth of the horizon).
    // Bound the extra moves by the number of tasks visited per iteration.
    let large = n >= REPAIR_MIN;
    // Updating only the affected paths leaves room to try more
    // displacements from the incumbent on large schedules.
    let extra = (if large { 120_000_000 } else { 72_000_000 }) / n;
    let mut closest = i32::MAX;
    let mut saved = Vec::new();
    for (moves, steps) in [
        (Moves::Local, 42_000),
        (Moves::Across, extra.min(100_000)),
        (
            Moves::First,
            extra
                .saturating_sub(100_000)
                .min(if large { 140_000 } else { 120_000 }),
        ),
    ] {
        if stage == Stage::Retry && moves == Moves::Local {
            continue;
        }
        if moves != Moves::Local
            && (stage == Stage::Initial
                || (stage == Stage::Both && closest > d.horizon + d.horizon / 8))
        {
            break;
        }
        let mut rng = Rng(3789);
        let mut remaining = 0;
        let mut record = i32::MAX;
        let mut best = i32::MAX;
        let mut runs = 0;
        let mut attempts = 0;
        let mut perturb_until = 0;
        let patience = match (large, moves) {
            (true, Moves::First) => 4000,
            (_, Moves::First) => 4200,
            _ => 5200,
        };
        // The limit on n also bounds sums of two paths and a 24-task
        // displacement in i32 (each duration is at most 1,000,000).
        for step in 0..steps as u32 {
            if stop.saturating_sub(work.propagations) < step_cost {
                return Ok(Answer::Pass);
            }
            if remaining == 0 {
                if runs == 32 || stop.saturating_sub(work.propagations) < seed_cost + step_cost {
                    break;
                }
                if moves == Moves::First && best < i32::MAX && attempts < if large { 15 } else { 3 }
                {
                    // Resume at the incumbent with a few random legal moves
                    // before switching back to cost minimization.
                    work.charge(jobs.machine.len() + jobs.tabu.len())?;
                    jobs.order.clear();
                    jobs.machine.clone_from(&saved);
                    jobs.tabu.fill(0);
                    record = best;
                    attempts += 1;
                    perturb_until = step + 18;
                } else {
                    let how = if runs < 6 { runs } else { rng.pick(8) };
                    runs += 1;
                    if !jobs.seed(d, how, &mut rng, work)? {
                        return Ok(Answer::Pass);
                    }
                    record = i32::MAX;
                    attempts = 0;
                }
                remaining = patience;
            }
            work.charge(4 * n)?;
            let Some(span) = jobs.paths() else {
                remaining = 0;
                continue;
            };
            if span <= d.horizon {
                return Ok(Answer::Starts(
                    (0..n).map(|v| jobs.dist[v][0] - jobs.duration[v]).collect(),
                ));
            }
            if span < best {
                best = span;
                closest = closest.min(span);
                if moves == Moves::First {
                    work.charge(jobs.machine.len())?;
                    saved.clone_from(&jobs.machine);
                    attempts = 0;
                }
            }
            if span < record {
                record = span;
                remaining = patience;
            }
            remaining -= 1;
            let odds = if step < perturb_until {
                100
            } else if large && moves == Moves::First {
                1
            } else if moves == Moves::Local {
                7
            } else {
                4
            };
            let iteration = Iteration {
                moves,
                step,
                diversify: rng.pick(100) < odds,
            };
            if !jobs.move_task(span, record, iteration, &mut rng, work)? {
                remaining = 0;
            }
        }
    }
    Ok(Answer::Pass)
}

#[cfg(test)]
mod tests {
    use super::super::{Resource, Task};
    use super::*;

    #[test]
    fn longer_moves_preserve_chains_and_resource_orders() {
        for chains in [10, 44] {
            exercise(chains);
        }
    }

    fn exercise(chains: usize) {
        let mut rng = Rng(44081);
        let mut d = Packing {
            tasks: Vec::new(),
            links: Vec::new(),
            epoch: 0,
            horizon: 2000,
            resources: (0..8)
                .map(|_| Resource {
                    tasks: Vec::new(),
                    machines: Vec::new(),
                    base: 0,
                    capacity: 1,
                })
                .collect(),
        };
        for _ in 0..chains {
            let mut machines: Vec<_> = (0..8).collect();
            for op in 0..8 {
                let m = machines.swap_remove(rng.pick(machines.len()));
                let i = d.tasks.len();
                let duration = 1 + rng.pick(20) as i32;
                d.tasks.push(Task {
                    var: i,
                    duration,
                    release: 0,
                    latest: d.horizon - duration,
                    resources: vec![m],
                });
                d.resources[m].tasks.push(i);
                if op > 0 {
                    d.links.push((i - 1, i, d.tasks[i - 1].duration));
                }
            }
        }
        let mut jobs = Jobs::new(&d).unwrap();
        let mut work = Work::new(u64::MAX, None);
        for moves in [Moves::Local, Moves::Across, Moves::First] {
            assert!(jobs.seed(&d, 0, &mut rng, &mut work).unwrap());
            let mut best = i32::MAX;
            for step in 0..200 {
                let span = jobs.paths().expect("acyclic order");
                best = best.min(span);
                if chains > 10 {
                    // Compare the repaired order with a fresh full sort.
                    let mut full = Jobs::new(&d).unwrap();
                    full.machine.clone_from(&jobs.machine);
                    assert_eq!(full.paths(), Some(span));
                    assert_eq!(full.dist, jobs.dist);
                    for i in 0..d.tasks.len() {
                        assert_eq!(jobs.order[jobs.rank[i]], i);
                        assert!(jobs.rank[i] < jobs.rank[jobs.job[i][1]]);
                        assert!(jobs.rank[i] < jobs.rank[jobs.machine[i][1]]);
                    }
                }
                let start = |i: usize| jobs.dist[i][0] - jobs.duration[i];
                for &(a, b, delay) in &d.links {
                    assert!(start(a) + delay <= start(b));
                }
                for resource in &d.resources {
                    let mut ordered = resource.tasks.clone();
                    ordered.sort_unstable_by_key(|&i| start(i));
                    for pair in ordered.windows(2) {
                        let (a, b) = (pair[0], pair[1]);
                        assert!(jobs.dist[a][0] <= start(b));
                        assert_eq!(jobs.machine[a][1], b);
                        assert_eq!(jobs.machine[b][0], a);
                    }
                }
                let iter = Iteration {
                    moves,
                    step,
                    diversify: step % 9 == 0,
                };
                if !jobs
                    .move_task(span, best, iter, &mut rng, &mut work)
                    .unwrap()
                {
                    assert!(jobs.seed(&d, rng.pick(8), &mut rng, &mut work).unwrap());
                }
            }
        }
    }
}
