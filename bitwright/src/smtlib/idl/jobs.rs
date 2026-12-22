//! Candidate schedules for chains of operations on unit-capacity resources.
//! Each task can have one predecessor and successor on its chain and one
//! on its resource. Keep the chain order fixed. The resource orders are
//! heuristic and cannot justify a conflict.
use super::{Answer, Packing, Rng, Unknown, Work};

const MAX_DISPLACEMENT: usize = 24;
const MAX_TASKS: usize = 768;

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
            duration,
            delay,
            job,
            machine: vec![[n; 2]; n + 1],
            dist: vec![[0; 2]; n + 1],
            degree: vec![0; n],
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
        self.order.clear();
        for v in 0..n {
            self.degree[v] = u8::from(self.job[v][0] != n) + u8::from(self.machine[v][0] != n);
            if self.degree[v] == 0 {
                self.order.push(v);
            }
        }
        for k in 0..n {
            let &i = self.order.get(k)?;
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
        let mut span = 0;
        for &i in self.order.iter().rev() {
            self.dist[i][1] =
                self.cost(i, 1).max(self.dist[self.machine[i][1]][1]) + self.duration[i];
            span = span.max(self.dist[i][0] + self.delay[i][1]);
        }
        Some(span)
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

    /// Move a task across a contiguous block on a longest path.
    /// Estimate the resulting length using distances at the block
    /// boundaries. The next iteration recomputes the exact distances.
    fn move_task(
        &mut self,
        span: i32,
        record: i32,
        step: u32,
        rng: &mut Rng,
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        let n = self.degree.len();
        let diversify = rng.pick(100) < 7;
        let mut best = (true, i32::MAX, u64::MAX);
        let mut choose = None;
        let mut visits = 0;
        for &u in &self.order {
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
                for offset in 0..MAX_DISPLACEMENT {
                    visits += 1;
                    let v = self.machine[up][tail];
                    if v == n || self.dist[up][head] + self.dist[v][tail] != span {
                        break;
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
                    if !start && !end {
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
        let until = step + 7 + rng.pick(9) as u32;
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
        Ok(true)
    }
}

pub(super) fn solve(d: &Packing, work: &mut Work<'_>) -> Result<Answer, Unknown> {
    let n = d.tasks.len();
    // Reserve most of a finite budget for exact search. Seeding clears
    // n² tabu entries then scans at most n open tasks twice per task.
    // A move examines at most MAX_DISPLACEMENT tasks in both directions.
    if !(32..=MAX_TASKS).contains(&n) {
        return Ok(Answer::Pass);
    }
    let seed_cost = (3 * n * n) as u64;
    let step_cost = ((4 + 2 * MAX_DISPLACEMENT) * n) as u64;
    let allowance = work.limit.saturating_sub(work.propagations) / 4;
    if allowance < seed_cost + step_cost {
        return Ok(Answer::Pass);
    }
    let stop = work.propagations + allowance;
    let Some(mut jobs) = Jobs::new(d) else {
        return Ok(Answer::Pass);
    };
    let mut rng = Rng(3789);
    let mut remaining = 0;
    let mut record = i32::MAX;
    let mut runs = 0;
    // The limit on n also bounds sums of two paths and a 24-task
    // displacement in i32 (each duration is at most 1,000,000).
    for step in 0..42_000 {
        if stop.saturating_sub(work.propagations) < step_cost {
            break;
        }
        if remaining == 0 {
            // A chain with no legal move may request a restart at every step.
            if runs == 32 || stop.saturating_sub(work.propagations) < seed_cost + step_cost {
                break;
            }
            let how = if runs < 6 { runs } else { rng.pick(8) };
            runs += 1;
            if !jobs.seed(d, how, &mut rng, work)? {
                break;
            }
            record = i32::MAX;
            remaining = 5200;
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
        if span < record {
            record = span;
            remaining = 5200;
        }
        remaining -= 1;
        if !jobs.move_task(span, record, step, &mut rng, work)? {
            remaining = 0;
        }
    }
    Ok(Answer::Pass)
}
