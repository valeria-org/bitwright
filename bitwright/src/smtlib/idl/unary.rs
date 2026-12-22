//! Search for disjunctive resources (at most one task at a time).
//! Branch on a pair's order, propagating earliest starts and latest
//! finishes in both directions. All pruning is on the relaxation. A
//! refutation requires exhausting both subtrees of every split.

use super::{Answer, Packing, Unknown, Work, jobs};

#[path = "loads.rs"]
mod loads;
use loads::Loads;

const TASKS: usize = 128;
const WIDTH: usize = 32;

struct Search<'a> {
    d: &'a Packing,
    // The resources to revisit on changing a bound.
    affected: Vec<u64>,
    loads: Vec<Option<Loads>>,
}

#[derive(Clone)]
struct State {
    // Earliest start and, symmetrically, distance from latest finish
    // to the horizon. Reversing time just exchanges the two rows.
    start: [[i32; TASKS]; 2],
    // Transitive predecessors and successors of each task.
    before: [[u128; TASKS]; 2],
    dirty: u64,
}

#[derive(Clone, Copy)]
enum Priority {
    Duration,
    Product,
    Freedom,
}

impl State {
    fn new(d: &Packing) -> Self {
        let mut start = [[0; TASKS]; 2];
        for (i, t) in d.tasks.iter().enumerate() {
            start[0][i] = t.release;
            start[1][i] = d.horizon - t.latest - t.duration;
        }
        // In a time-symmetric relaxation one of a schedule and its
        // reversal starts the longest task in the first half of its range.
        if d.links.is_empty() && start[0] == start[1] {
            let (i, t) = d
                .tasks
                .iter()
                .enumerate()
                .max_by_key(|(_, t)| t.duration)
                .unwrap();
            start[1][i] = (d.horizon - t.duration + 1) / 2;
        }
        Self {
            start,
            before: [[0; TASKS]; 2],
            dirty: u64::MAX >> (64 - d.resources.len()),
        }
    }

    fn precede(&mut self, a: usize, b: usize, affected: &[u64]) {
        let prev = self.before[0][a] | 1 << a;
        let next = self.before[1][b] | 1 << b;
        debug_assert_eq!(prev & next, 0);
        for (side, mut vertices, other) in [(0, next, prev), (1, prev, next)] {
            while vertices != 0 {
                let v = vertices.trailing_zeros() as usize;
                vertices &= vertices - 1;
                if self.before[side][v] & other != other {
                    self.before[side][v] |= other;
                    self.dirty |= affected[v];
                }
            }
        }
    }

    fn raise(&mut self, s: &Search<'_>, v: usize, side: usize, time: i32) -> bool {
        if self.start[side][v] < time {
            if time + s.d.tasks[v].duration + self.start[1 - side][v] > s.d.horizon {
                return false;
            }
            self.start[side][v] = time;
            self.dirty |= s.affected[v];
        }
        true
    }

    fn filter(&mut self, s: &Search<'_>, r: usize, side: usize) -> bool {
        let tasks = &s.d.resources[r].tasks;
        let loads = s.loads[r].as_ref();
        let n = tasks.len();
        let mut buffer = [0; WIDTH];
        let ids = &mut buffer[..n];
        ids.copy_from_slice(tasks);
        ids.sort_unstable_by_key(|&i| self.start[side][i]);
        let mut release = [0; WIDTH];
        let mut due = [0; WIDTH];
        let mut p = [0; WIDTH];
        for (i, &v) in ids.iter().enumerate() {
            release[i] = self.start[side][v];
            due[i] = s.d.horizon - self.start[1 - side][v];
            p[i] = s.d.tasks[v].duration;
        }
        // A task j precedes i if chosen so, or if i then j cannot
        // meet j's deadline. Packing these predecessors in order of
        // release minimizes their last completion without deadlines.
        let mut lower = release;
        let mut required = [0; WIDTH];
        let mut optional = [0; WIDTH];
        for i in 0..n {
            let prev = self.before[side][ids[i]];
            let mut end = 0;
            for j in 0..n {
                if i == j {
                    continue;
                }
                if prev >> ids[j] & 1 != 0 || release[i] + p[i] + p[j] > due[j] {
                    end = end.max(release[j]) + p[j];
                    required[i] += p[j];
                } else if let Some(table) = loads
                    && self.before[1 - side][ids[i]] >> ids[j] & 1 == 0
                    && release[j] + p[j] + p[i] <= due[i]
                {
                    optional[i] |= table.bit(ids[j]);
                }
            }
            lower[i] = lower[i].max(end);
            if lower[i] + p[i] > due[i] {
                return false;
            }
        }

        for b in 0..n {
            let deadline = due[b];
            if due[..b].contains(&deadline) {
                continue;
            }
            // S consists of tasks completing by this deadline. Keep
            // the two earliest individual finishes to exclude i itself.
            let (mut first, mut second) = (i32::MAX, i32::MAX);
            let mut total = 0;
            for j in 0..n {
                if due[j] <= deadline {
                    total += p[j];
                    let finish = release[j] + p[j];
                    if finish < first {
                        second = first;
                        first = finish;
                    } else {
                        second = second.min(finish);
                    }
                }
            }
            if total > deadline {
                return false;
            }
            let mut remaining = total;
            let mut end = 0;
            let mut later = 0u32;
            for i in 0..n {
                let finish = release[i] + p[i];
                let inside = due[i] <= deadline;
                // If starting i first leaves too little room for S,
                // some other member must be finished before i starts.
                if release[i] + total + if inside { 0 } else { p[i] } > deadline {
                    let earliest = if inside && finish == first {
                        second
                    } else {
                        first
                    };
                    lower[i] = lower[i].max(earliest);
                }
                let adding = end.max(release[i]) + p[i];
                if inside {
                    end = adding;
                    remaining -= p[i];
                } else if adding + remaining > deadline {
                    // Even allowing every later release to move earlier,
                    // S plus i cannot finish by the deadline. If i came
                    // before *any* member it would also have to finish by
                    // then. It therefore follows the entire set.
                    later |= 1 << i;
                }
            }
            if end > deadline {
                return false;
            }
            while later != 0 {
                let i = later.trailing_zeros() as usize;
                later &= later - 1;
                lower[i] = lower[i].max(end);
            }
        }
        for (i, &v) in ids.iter().enumerate() {
            let time = if let Some(table) = loads {
                let Some(t) = table.earliest(lower[i], required[i], optional[i]) else {
                    return false;
                };
                t
            } else {
                lower[i]
            };
            if !self.raise(s, v, side, time) {
                return false;
            }
        }
        true
    }

    fn propagate(&mut self, s: &Search<'_>, work: &mut Work<'_>) -> Result<bool, Unknown> {
        while self.dirty != 0 {
            // Process all currently dirty resources before revisiting
            // any of them. A low-index resource otherwise gets scanned
            // again after almost every individual change of a bound.
            let mut batch = self.dirty;
            while batch != 0 {
                let r = batch.trailing_zeros() as usize;
                batch &= batch - 1;
                self.dirty &= !(1u64 << r);
                let ids = &s.d.resources[r].tasks;
                work.charge(ids.len() * ids.len())?;
                if !self.filter(s, r, 0) || !self.filter(s, r, 1) {
                    return Ok(false);
                }
            }
            if self.dirty == 0 {
                for &(i, j, lag) in &s.d.links {
                    work.step()?;
                    let back = lag + s.d.tasks[j].duration - s.d.tasks[i].duration;
                    if !self.raise(s, j, 0, self.start[0][i] + lag)
                        || !self.raise(s, i, 1, self.start[1][j] + back)
                    {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn choose(
        &self,
        d: &Packing,
        priority: Priority,
        work: &mut Work<'_>,
    ) -> Result<Option<(usize, usize)>, Unknown> {
        let mut best = None;
        let mut rank = (i64::MAX, i32::MAX);
        for r in &d.resources {
            work.charge(r.tasks.len() * r.tasks.len())?;
            for (at, &i) in r.tasks.iter().enumerate() {
                let known = self.before[0][i] | self.before[1][i];
                for &j in &r.tasks[..at] {
                    if known >> j & 1 != 0 {
                        continue;
                    }
                    // Both orders must still be possible.
                    let p = d.tasks[i].duration + d.tasks[j].duration;
                    let a = d.horizon - self.start[0][i] - self.start[1][j] - p;
                    let b = d.horizon - self.start[0][j] - self.start[1][i] - p;
                    if a < 0 || b < 0 {
                        continue;
                    } // order already forced
                    // Break ties in favor of pairs already overlapping at
                    // their earliest starts.
                    let short = d.tasks[i].duration.min(d.tasks[j].duration);
                    let delta = self.start[0][i] - self.start[0][j];
                    let overlap = (d.tasks[i].duration + delta).min(d.tasks[j].duration - delta);
                    let pi = d.tasks[i].duration;
                    let pj = d.tasks[j].duration;
                    // a and b are the remaining slack in each direction.
                    // Packing::extract bounds times and positive durations
                    // by 1,000,000. Only the products need a wider type.
                    let (cost, forward) = match priority {
                        Priority::Duration => (i64::from((a + b) * 100 / (p + short)), a > b),
                        Priority::Product => {
                            // A tight alternative deserves attention even
                            // if the opposite order has a lot of slack.
                            let score = i64::from(a + 1) * i64::from(b + 1) * 100_000
                                / (i64::from(pi) * i64::from(pj));
                            (score, a > b)
                        }
                        Priority::Freedom => {
                            // Scale by the wider of the two start windows.
                            // Prefer the direction with the larger gap
                            // from earliest start to latest opposing start.
                            let width = |v: usize| {
                                d.horizon
                                    - self.start[0][v]
                                    - self.start[1][v]
                                    - d.tasks[v].duration
                            };
                            let score = (a + b + 1) * 1000 / (1 + width(i).max(width(j)));
                            (i64::from(score), a + pi > b + pj)
                        }
                    };
                    let score = (cost, -overlap);
                    if score < rank {
                        rank = score;
                        best = Some(if forward { (i, j) } else { (j, i) });
                    }
                }
            }
        }
        Ok(best)
    }
}

fn available(d: &Packing) -> bool {
    (1..=TASKS).contains(&d.tasks.len())
        && (1..=64).contains(&d.resources.len())
        && d.resources
            .iter()
            .all(|r| r.capacity == 1 && r.tasks.len() <= WIDTH)
        && d.tasks.iter().all(|t| !t.resources.is_empty())
}

impl<'a> Search<'a> {
    fn new(d: &'a Packing, work: &mut Work<'_>) -> Result<Self, Unknown> {
        let affected = d
            .tasks
            .iter()
            .map(|t| t.resources.iter().fold(0, |mask, r| mask | 1 << r))
            .collect();
        let loads = d
            .resources
            .iter()
            .map(|r| Loads::build(d, &r.tasks, work))
            .collect::<Result<_, _>>()?;
        Ok(Self { d, affected, loads })
    }

    fn visit(
        &self,
        stack: &mut Vec<State>,
        priority: Priority,
        steps: usize,
        limit: usize,
        work: &mut Work<'_>,
        max_conflicts: u64,
    ) -> Result<Answer, Unknown> {
        let d = self.d;
        for _ in 0..steps {
            // Check before popping. A later pass may resume this
            // exact stack, so no unsearched state can be discarded.
            if stack.len() >= limit {
                return Ok(Answer::Pass);
            }
            let Some(mut current) = stack.pop() else {
                return Ok(Answer::Conflict);
            };
            if !current.propagate(self, work)? {
                if work.conflicts >= max_conflicts {
                    return Err(work.budget());
                }
                work.conflicts += 1;
                continue;
            }
            let Some((a, b)) = current.choose(d, priority, work)? else {
                return Ok(Answer::Starts(current.start[0][..d.tasks.len()].to_vec()));
            };
            let mut other = current.clone();
            other.precede(b, a, &self.affected);
            current.precede(a, b, &self.affected);
            stack.push(other);
            stack.push(current);
        }
        Ok(if stack.is_empty() {
            Answer::Conflict
        } else {
            Answer::Pass
        })
    }
}

pub(super) fn solve(
    d: &Packing,
    work: &mut Work<'_>,
    max_conflicts: u64,
) -> Result<Answer, Unknown> {
    if !available(d) {
        return jobs::solve(d, work, jobs::Stage::Both);
    }
    let s = Search::new(d, work)?;
    let mut stack = vec![State::new(d)];
    // Preserve the main search frontier while trying another order.
    // Exhausting the node allowance can only return Pass. Refutation
    // requires an empty stack after exploring both sides of each split.
    let linked = !d.links.is_empty();
    let first = if linked {
        // A short propagation search often settles tight chains before
        // constructing or improving a single candidate schedule.
        match s.visit(
            &mut stack,
            Priority::Duration,
            128,
            1024,
            work,
            max_conflicts,
        )? {
            Answer::Pass => {}
            other => return Ok(other),
        }
        match jobs::solve(d, work, jobs::Stage::Initial)? {
            Answer::Pass => {}
            other => return Ok(other),
        }
        8192
    } else {
        4096
    };
    match s.visit(
        &mut stack,
        Priority::Duration,
        first,
        1024,
        work,
        max_conflicts,
    )? {
        Answer::Pass => {}
        other => return Ok(other),
    }
    let mut remaining = 65_536 - first - if linked { 128 } else { 0 };
    let attempt = if linked {
        jobs::solve(d, work, jobs::Stage::Retry)?
    } else {
        // Equal loads on every resource can leave many near ties on
        // duration alone. Try normalizing by window width for a while.
        let load = |r: &super::Resource| r.tasks.iter().map(|&v| d.tasks[v].duration).sum::<i32>();
        let target = load(&d.resources[0]);
        let balanced = d.resources.iter().all(|r| load(r) == target);
        let (priority, steps) = if balanced {
            (Priority::Freedom, 16_384)
        } else {
            (Priority::Product, 4096)
        };
        remaining -= steps;
        s.visit(
            &mut vec![State::new(d)],
            priority,
            steps,
            1024,
            work,
            max_conflicts,
        )?
    };
    match attempt {
        Answer::Pass => s.visit(
            &mut stack,
            Priority::Duration,
            remaining,
            1024,
            work,
            max_conflicts,
        ),
        other => Ok(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Resource, Task};
    use super::*;
    use crate::testutil::Rng;

    fn valid(d: &Packing, times: &[i32]) -> bool {
        d.tasks
            .iter()
            .zip(times)
            .all(|(t, &s)| (t.release..=t.latest).contains(&s))
            && d.links.iter().all(|&(i, j, g)| times[i] + g <= times[j])
            && d.resources.iter().all(|r| {
                r.tasks.iter().enumerate().all(|(k, &i)| {
                    r.tasks[..k].iter().all(|&j| {
                        times[i] + d.tasks[i].duration <= times[j]
                            || times[j] + d.tasks[j].duration <= times[i]
                    })
                })
            })
    }

    fn enumerate(d: &Packing, times: &mut Vec<i32>) -> bool {
        let Some(t) = d.tasks.get(times.len()) else {
            return valid(d, times);
        };
        for s in t.release..=t.latest {
            times.push(s);
            if enumerate(d, times) {
                return true;
            }
            times.pop();
        }
        false
    }

    #[test]
    fn a_paused_search_preserves_both_branches() {
        let d = Packing {
            tasks: (0..4)
                .map(|var| Task {
                    var,
                    duration: 1,
                    release: 0,
                    latest: 7,
                    resources: vec![0],
                })
                .collect(),
            resources: vec![Resource {
                tasks: vec![0, 1, 2, 3],
                capacity: 1,
                base: 0,
                machines: Vec::new(),
            }],
            epoch: 0,
            horizon: 8,
            links: vec![],
        };
        let mut work = Work::new(u64::MAX, None);
        let s = Search::new(&d, &mut work).unwrap();
        let mut stack = vec![State::new(&d)];
        assert!(matches!(
            s.visit(&mut stack, Priority::Duration, 1, 8, &mut work, 100)
                .unwrap(),
            Answer::Pass
        ));
        assert_eq!(stack.len(), 2);
        for priority in [Priority::Freedom, Priority::Product] {
            assert!(matches!(
                s.visit(&mut stack, priority, 100, 2, &mut work, 100)
                    .unwrap(),
                Answer::Pass
            ));
            assert_eq!(stack.len(), 2);
            let mut probe = vec![State::new(&d)];
            let Answer::Starts(t) = s
                .visit(&mut probe, priority, 100, 8, &mut work, 100)
                .unwrap()
            else {
                panic!()
            };
            assert!(valid(&d, &t));
        }
        let Answer::Starts(t) = s
            .visit(&mut stack, Priority::Duration, 100, 8, &mut work, 100)
            .unwrap()
        else {
            panic!()
        };
        assert!(valid(&d, &t));
    }

    #[test]
    fn search_agrees_with_enumeration_on_overlapping_cliques_and_links() {
        let mut rng = Rng(1890765);
        let mut counts = [0; 2];
        for _ in 0..3500 {
            let horizon = 3 + rng.below(4) as i32;
            let n = 2 + rng.below(4) as usize;
            let k = 1 + rng.below(3) as usize;
            let symmetric = rng.chance(1, 3);
            let mut d = Packing {
                tasks: vec![],
                resources: (0..k)
                    .map(|_| Resource {
                        tasks: vec![],
                        machines: vec![],
                        base: 0,
                        capacity: 1,
                    })
                    .collect(),
                epoch: 0,
                horizon,
                links: vec![],
            };
            for i in 0..n {
                let duration = 1 + rng.below(3) as i32;
                let mut release = 0;
                let mut latest = horizon - duration;
                if !symmetric && rng.chance(1, 2) {
                    release = rng.below(latest as u64 + 1) as i32;
                    latest -= rng.below((latest - release) as u64 + 1) as i32;
                }
                let mut resources = Vec::new();
                let primary = rng.below(k as u64) as usize;
                for (r, resource) in d.resources.iter_mut().enumerate() {
                    if r == primary || rng.chance(1, 3) {
                        resource.tasks.push(i);
                        resources.push(r);
                    }
                }
                d.tasks.push(Task {
                    var: i,
                    duration,
                    release,
                    latest,
                    resources,
                });
            }
            if !symmetric {
                for _ in 0..rng.below(4) {
                    let i = rng.below(n as u64) as usize;
                    let j = rng.below(n as u64) as usize;
                    if i != j {
                        d.links.push((i, j, rng.below(5) as i32 - 2));
                    }
                }
            }
            let possible = enumerate(&d, &mut Vec::new());
            let mut work = Work::new(10_000_000, None);
            match solve(&d, &mut work, 10000).unwrap() {
                Answer::Conflict => assert!(!possible),
                Answer::Starts(s) => assert!(possible && valid(&d, &s)),
                Answer::Pass => panic!("small problem should be decided"),
            }
            let search = Search::new(&d, &mut work).unwrap();
            for priority in [Priority::Product, Priority::Freedom] {
                let mut stack = vec![State::new(&d)];
                match search
                    .visit(&mut stack, priority, 10_000, 256, &mut work, 10000)
                    .unwrap()
                {
                    Answer::Conflict => assert!(!possible),
                    Answer::Starts(s) => assert!(possible && valid(&d, &s)),
                    Answer::Pass => panic!("small problem should be decided"),
                }
            }
            counts[possible as usize] += 1;
        }
        assert!(counts.into_iter().all(|n| n > 700));
    }
}
