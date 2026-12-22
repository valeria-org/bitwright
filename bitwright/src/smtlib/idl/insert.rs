//! Construct short schedules for jobs using one or two resources at a
//! time. Start greedily, then move one critical job at a time. This is
//! purely a model finder: every candidate still has to pass full replay.

use super::{Answer, Packing, Rng, Unknown, Work};

fn greedy(
    d: &Packing,
    mode: usize,
    rng: &mut Rng,
    starts: &mut [i32],
    work: &mut Work<'_>,
) -> Result<i32, Unknown> {
    let mut left: Vec<i32> = d
        .resources
        .iter()
        .map(|r| r.tasks.iter().map(|&i| d.tasks[i].duration).sum())
        .collect();
    let mut free = vec![0; left.len()];
    let mut todo: Vec<_> = (0..d.tasks.len()).collect();
    let mut span = 0;
    while !todo.is_empty() {
        work.charge(todo.len())?;
        let mut pick = 0;
        let mut best = (i32::MAX, i32::MAX, 0);
        for (k, &i) in todo.iter().enumerate() {
            let t = &d.tasks[i];
            let r = &t.resources;
            let (a, b) = (r[0], r[r.len() - 1]);
            let time = free[a].max(free[b]);
            if time > best.0 {
                continue;
            }
            let (x, y) = (left[a], left[b]);
            let priority = match mode {
                0 => x + y,
                1 => x.max(y),
                2 => x.min(y),
                3 => x + y + t.duration,
                4 => x + y - t.duration,
                5 => t.duration,
                6 => 3 * x.max(y) + x.min(y),
                _ => 0,
            };
            let score = (time, -priority, rng.next());
            if score < best {
                best = score;
                pick = k;
            }
        }
        let i = todo.swap_remove(pick);
        let t = &d.tasks[i];
        starts[i] = best.0;
        let end = best.0 + t.duration;
        for &r in &t.resources {
            left[r] -= t.duration;
            free[r] = end;
        }
        span = span.max(end);
    }
    Ok(span)
}

/// For each resource keep a linked list of jobs. An entry 2*i+k denotes
/// job i at its k-th resource. 2*n is the sentinel, with zero path length.
struct Plan {
    prev: Vec<usize>,
    next: Vec<usize>,
    degree: Vec<u8>,
    order: Vec<usize>,
    // Longest paths to and from each job, including its own duration.
    head: Vec<i32>,
    tail: Vec<i32>,
    scratch_head: Vec<i32>,
    scratch_tail: Vec<i32>,
    recent: Vec<usize>,
    critical: Vec<usize>,
}

impl Plan {
    fn new(n: usize) -> Self {
        Self {
            prev: vec![2 * n; 2 * n],
            next: vec![2 * n; 2 * n],
            degree: vec![0; n],
            order: Vec::with_capacity(n),
            head: vec![0; n + 1],
            tail: vec![0; n + 1],
            scratch_head: vec![0; n + 1],
            scratch_tail: vec![0; n + 1],
            recent: vec![0; n],
            critical: Vec::with_capacity(n),
        }
    }

    fn link(&mut self, from: usize, to: usize) {
        if from < self.next.len() {
            self.next[from] = to;
        }
        if to < self.prev.len() {
            self.prev[to] = from;
        }
    }

    fn reset(&mut self, d: &Packing, starts: &[i32]) {
        self.recent.fill(0);
        let nil = self.prev.len();
        self.prev.fill(nil);
        self.next.fill(nil);
        for (r, resource) in d.resources.iter().enumerate() {
            self.order.clear();
            self.order.extend_from_slice(&resource.tasks);
            self.order.sort_unstable_by_key(|&i| starts[i]);
            let mut last = nil;
            for k in 0..self.order.len() {
                let i = self.order[k];
                let pos = 2 * i + usize::from(d.tasks[i].resources[0] != r);
                self.link(last, pos);
                last = pos;
            }
        }
    }

    fn paths(&mut self, d: &Packing) -> i32 {
        self.order.clear();
        let nil = self.prev.len();
        for (i, p) in self.prev.as_chunks::<2>().0.iter().enumerate() {
            self.degree[i] = u8::from(p[0] != nil) + u8::from(p[1] != nil);
            if self.degree[i] == 0 {
                self.order.push(i);
            }
        }
        let mut span = 0;
        for k in 0..d.tasks.len() {
            let i = self.order[k];
            self.head[i] = through(&self.prev, &self.head, i, d);
            span = span.max(self.head[i]);
            for &j in &self.next[2 * i..2 * i + 2] {
                if j != nil {
                    self.degree[j / 2] -= 1;
                    if self.degree[j / 2] == 0 {
                        self.order.push(j / 2);
                    }
                }
            }
        }
        self.critical.clear();
        for &i in self.order.iter().rev() {
            self.tail[i] = through(&self.next, &self.tail, i, d);
            if self.head[i] + self.tail[i] - d.tasks[i].duration == span {
                self.critical.push(i);
            }
        }
        span
    }

    fn remove(&mut self, q: usize) {
        for j in 2 * q..2 * q + 2 {
            self.link(self.prev[j], self.next[j]);
        }
    }

    fn place(&mut self, q: usize, prev: [usize; 2], next: [usize; 2]) {
        for k in 0..2 {
            self.link(prev[k], 2 * q + k);
            self.link(2 * q + k, next[k]);
        }
    }

    fn improve(
        &mut self,
        d: &Packing,
        rng: &mut Rng,
        step: usize,
        record: i32,
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        let nil = self.prev.len();
        let mut best = None;
        let count = self.critical.len();
        // Long critical paths benefit from a wider sample. The search
        // trades iterations for candidates at a fixed worst-case cost.
        let sample = if d.tasks.len() <= 80 { 8 } else { 16 };
        for k in 0..count.min(sample) {
            work.charge(d.tasks.len() * 2)?;
            self.critical.swap(k, k + rng.pick(count - k));
            let q = self.critical[k];
            let old = [self.prev[2 * q], self.prev[2 * q + 1]];
            let after = [self.next[2 * q], self.next[2 * q + 1]];
            self.remove(q);
            // Deleting one job preserves a topological order for the rest.
            let mut other = 0;
            for &i in &self.order {
                if i != q {
                    self.scratch_head[i] = through(&self.prev, &self.scratch_head, i, d);
                    other = other.max(self.scratch_head[i]);
                }
            }
            for &i in self.order.iter().rev() {
                if i != q {
                    self.scratch_tail[i] = through(&self.next, &self.scratch_tail, i, d);
                }
            }
            let mut prev = [nil; 2];
            let mut next = after;
            for j in 0..2 {
                let mut a = old[j];
                while a != nil {
                    next[j] = a;
                    a = self.prev[a];
                }
            }
            // Consider the cuts just after each completion time on either
            // resource. Every predecessor finishes no later than the cut,
            // every successor later, so reinsertion cannot form a cycle.
            let mut time = 0;
            loop {
                if prev != old {
                    let tail = self.scratch_tail[next[0] / 2].max(self.scratch_tail[next[1] / 2]);
                    let path = time + d.tasks[q].duration + tail;
                    let span = other.max(path);
                    let avoid = self.recent[q] > step && span >= record;
                    let rank = (avoid, span, path, rng.next(), q, prev, next);
                    if best.is_none_or(|b| rank < b) {
                        best = Some(rank);
                    }
                }
                let Some(t) = next
                    .iter()
                    .filter(|&&j| j != nil)
                    .map(|j| self.scratch_head[j / 2])
                    .min()
                else {
                    break;
                };
                time = t;
                for j in 0..2 {
                    if next[j] != nil && self.scratch_head[next[j] / 2] == time {
                        prev[j] = next[j];
                        next[j] = self.next[next[j]];
                    }
                }
            }
            self.place(q, old, after);
        }
        let Some((_, _, _, _, q, prev, next)) = best else {
            return Ok(false);
        };
        self.remove(q);
        self.place(q, prev, next);
        self.recent[q] = step + 6 + rng.pick(7);
        Ok(true)
    }
}

fn through(links: &[usize], dist: &[i32], i: usize, d: &Packing) -> i32 {
    dist[links[2 * i] / 2].max(dist[links[2 * i + 1] / 2]) + d.tasks[i].duration
}

pub(super) fn solve(d: &Packing, work: &mut Work<'_>) -> Result<Answer, Unknown> {
    let n = d.tasks.len();
    if !(8..=1024).contains(&n)
        || !d.links.is_empty()
        || d.resources.iter().any(|r| r.capacity != 1)
        || d.tasks.iter().any(|t| {
            !(1..=2).contains(&t.resources.len())
                || t.release != 0
                || t.latest + t.duration != d.horizon
        })
    {
        return Ok(Answer::Pass);
    }
    let mut rng = Rng(90123);
    let mut starts = vec![0; n];
    let mut best = vec![0; n];
    let mut plan = Plan::new(n);
    let mut record = 0;
    let mut life = 0;
    let limit = if n <= 80 {
        1200
    } else {
        20_000.min(6_000_000 / n)
    };
    for step in 0..limit {
        if life == 0 {
            record = i32::MAX;
            let tries = if step == 0 { 16 } else { 2 };
            for k in 0..tries {
                let mode = if step == 0 { k % 8 } else { rng.pick(8) };
                let span = greedy(d, mode, &mut rng, &mut starts, work)?;
                if span <= d.horizon {
                    return Ok(Answer::Starts(starts));
                }
                if span < record {
                    record = span;
                    best.copy_from_slice(&starts);
                }
            }
            plan.reset(d, &best);
            life = 350;
        }
        work.charge(n * 2)?;
        let span = plan.paths(d);
        if span <= d.horizon {
            for (i, t) in d.tasks.iter().enumerate() {
                starts[i] = plan.head[i] - t.duration;
            }
            return Ok(Answer::Starts(starts));
        }
        if span < record {
            record = span;
            life = 350;
        }
        life -= 1;
        if !plan.improve(d, &mut rng, step, record, work)? {
            life = 0;
        }
    }
    Ok(Answer::Pass)
}
