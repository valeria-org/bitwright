//! Finite scheduling with multiple resources and fixed offsets.
//! Relax all releases to the earliest and omit unrelated constraints.
//! An exhausted search is a refutation. Check a schedule by solving
//! the original Boolean problem with every difference fixed.
use super::super::boolean;
use super::{
    Context, Edge, Expr, IdMap, IdSet, Limits, OpCode, Outcome, ResultOfCheck, Unknown, Work, sat,
};
use std::collections::HashMap;
#[path = "selectors.rs"]
mod selectors;
use selectors::Input;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct Key {
    remaining: u32,
    // At bit t of layer k, at least k+1 jobs already occupy this
    // resource t ticks from the current time. No interval exceeds
    // the 32 ticks represented here.
    load: [u32; 8],
}
#[derive(Clone, PartialEq, Eq, Default)]
struct Task {
    mask: [u32; 3],
    length: [i32; 3],
    latest: i32,
}
struct Resource {
    first: usize,
    capacity: usize,
    last: i32,
}
struct Schedule {
    tasks: Vec<Task>,
    resources: Vec<Resource>,
    prior: Vec<u32>,
    path: Vec<i32>,
    seen: HashMap<Key, i32>,
    // With simultaneous starts, no unforced waiting is necessary.
    simultaneous: bool,
    cap: usize,
    steps: usize,
    conflicts: u64,
}

impl Schedule {
    fn new(input: &Input, order: &[usize], cap: usize, conflicts: u64) -> Self {
        let mut tasks: Vec<_> = order
            .iter()
            .map(|&i| Task {
                latest: input.latest[i],
                ..Task::default()
            })
            .collect();
        let mut resources = Vec::new();
        let mut first = 0;
        for (k, res) in input.resources.iter().enumerate() {
            let mut last = 0;
            for (t, &i) in tasks.iter_mut().zip(order) {
                let (begin, end) = res.intervals[i];
                let length = end - begin;
                t.mask[k] = (u32::MAX >> (32 - length)) << begin;
                t.length[k] = length as i32;
                last = last.max(t.latest + end as i32);
            }
            resources.push(Resource {
                first,
                capacity: res.capacity,
                last,
            });
            first += res.capacity;
        }
        // Identical jobs in the relaxation can be permuted freely.
        let mut prior = Vec::new();
        for (v, t) in tasks.iter().enumerate() {
            let mut mask = 0;
            for (j, other) in tasks[..v].iter().enumerate() {
                if t == other {
                    mask |= 1 << j;
                }
            }
            prior.push(mask);
        }
        Self {
            simultaneous: input
                .resources
                .iter()
                .all(|r| r.intervals.iter().all(|&(a, _)| a == 0)),
            tasks,
            resources,
            prior,
            path: vec![0; order.len()],
            seen: HashMap::new(),
            cap: cap.min(200_000),
            steps: 3_000_000,
            conflicts,
        }
    }

    fn solve(&mut self, work: &mut Work<'_>) -> Result<Option<bool>, Unknown> {
        let mut need = [0; 3];
        let mut key = Key::default();
        for (v, t) in self.tasks.iter().enumerate() {
            key.remaining |= 1 << v;
            for (size, &length) in need.iter_mut().zip(&t.length) {
                *size += length;
            }
        }
        self.visit(key, 0, need, work)
    }

    /// The remaining jobs and future loads determine every possible
    /// continuation. An earlier state with the same key has at least as
    /// much slack until every deadline. All jobs have a common release.
    /// Recursion places one job and is bounded by the number of tasks.
    fn visit(
        &mut self,
        mut key: Key,
        mut time: i32,
        need: [i32; 3],
        work: &mut Work<'_>,
    ) -> Result<Option<bool>, Unknown> {
        if key.remaining == 0 {
            return Ok(Some(true));
        }
        if self.seen.len() >= self.cap {
            return Ok(None);
        }
        // For each order of starts, move the next job as far left as
        // possible. Its extra ticks then precede every later job. No
        // previous job starts in the future, so the load on each pool
        // only falls. This argument requires a common start on all pools.
        if self.simultaneous {
            let wait = self
                .resources
                .iter()
                .map(|r| key.load[r.first + r.capacity - 1].trailing_ones())
                .max()
                .unwrap_or(0);
            time += wait as i32;
            for b in &mut key.load {
                *b = b.checked_shr(wait).unwrap_or(0);
            }
        }
        let entry = self.seen.entry(key).or_insert(i32::MAX);
        if *entry <= time {
            return Ok(Some(false));
        }
        *entry = time;
        loop {
            if self.steps == 0 {
                return Ok(None);
            }
            self.steps -= 1;
            work.charge(1 + self.tasks.len() + self.resources.len() * 4)?;
            for (k, r) in self.resources.iter().enumerate() {
                let used = key.load[r.first..r.first + r.capacity]
                    .iter()
                    .map(|b| b.count_ones() as i32)
                    .sum::<i32>();
                if need[k] + used > (r.last - time) * r.capacity as i32 {
                    return self.reject(work);
                }
            }
            let mut remaining = key.remaining;
            while remaining != 0 {
                let v = remaining.trailing_zeros() as usize;
                remaining &= remaining - 1;
                if self.prior[v] & key.remaining != 0 {
                    continue;
                }
                let t = &self.tasks[v];
                if t.latest < time {
                    return self.reject(work);
                }
                if self
                    .resources
                    .iter()
                    .enumerate()
                    .any(|(i, r)| key.load[r.first + r.capacity - 1] & t.mask[i] != 0)
                {
                    continue;
                }
                let mut branch = key;
                branch.remaining ^= 1 << v;
                let mut rest = need;
                for (i, r) in self.resources.iter().enumerate() {
                    let mask = t.mask[i];
                    rest[i] -= t.length[i];
                    for j in (r.first + 1..r.first + r.capacity).rev() {
                        branch.load[j] |= branch.load[j - 1] & mask;
                    }
                    branch.load[r.first] |= mask;
                }
                match self.visit(branch, time, rest, work)? {
                    Some(true) => {
                        self.path[v] = time;
                        return Ok(Some(true));
                    }
                    Some(false) => {}
                    None => return Ok(None),
                }
            }
            // Waiting can only help if some previous placement still
            // occupies a future time slot. Otherwise start immediately.
            if self.simultaneous || key.load.iter().all(|&b| b == 0) {
                return self.reject(work);
            }
            for b in &mut key.load {
                *b >>= 1;
            }
            time += 1;
        }
    }

    fn reject(&self, work: &mut Work<'_>) -> Result<Option<bool>, Unknown> {
        if work.conflicts >= self.conflicts {
            return Err(work.budget());
        }
        work.conflicts += 1;
        Ok(Some(false))
    }
}

impl Input {
    /// Reflect time separately on each pool if all its intervals have
    /// the same latest end D. A placement at t becomes an interval
    /// starting at D - (t + end[i]) = latest[i] - t on every pool.
    /// This bijection on relaxed schedules can expose simultaneous starts.
    fn reflect(&mut self) -> bool {
        for r in &self.resources {
            let deadline = self.latest[0] + r.intervals[0].1 as i32;
            if self
                .latest
                .iter()
                .zip(&r.intervals)
                .any(|(&t, &(_, end))| t + end as i32 != deadline)
            {
                return false;
            }
        }
        for r in &mut self.resources {
            for (begin, end) in &mut r.intervals {
                *end -= *begin;
                *begin = 0;
            }
        }
        true
    }
}

pub(super) fn trial(
    cx: &mut Context,
    ps: &[Expr],
    active: &[(Edge, Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
    max_conflicts: u64,
) -> Result<Option<Outcome>, Unknown> {
    let Some(mut input) = selectors::extract(cx, ps, active, n - 1, work, cap)? else {
        return Ok(None);
    };
    let mut order: Vec<_> = (0..input.latest.len()).collect();
    let reverse = input.reflect();
    // Try the closest deadlines first. Break ties in the original time direction.
    if reverse {
        order.reverse();
    }
    order.sort_by_key(|&v| input.latest[v]);
    let mut search = Schedule::new(&input, &order, cap, max_conflicts);
    match search.solve(work)? {
        None => return Ok(None),
        Some(false) => {
            return Ok(Some((
                ResultOfCheck::Conflict((0..ps.len()).collect()),
                Vec::new(),
            )));
        }
        Some(true) => {}
    }
    let mut values = vec![0; n];
    for (&i, &t) in order.iter().zip(&search.path) {
        let t = if reverse { input.latest[i] - t } else { t };
        values[i + 1] = input.origin + i128::from(t);
    }
    // The projected schedule may violate omitted assertions or be
    // impossible to color. Only accept it if the full circuit agrees.
    let Some(boolean::Encoding {
        mut sat,
        bounds,
        symbols,
    }) = boolean::encode(cx, ps, active, work, cap, boolean::Mode::Check)?
    else {
        return Ok(None);
    };
    for (i, bound) in bounds.iter().enumerate() {
        if let Some((j, neg)) = *bound
            && active[j].0.holds(&values) == neg
            && !sat.add_clause(&[!sat::Lit(i as u32)])
        {
            return Ok(None);
        }
    }
    let limits = Limits {
        conflicts: max_conflicts.saturating_sub(work.conflicts).min(10_000),
        propagations: work.limit.saturating_sub(work.propagations).min(1_000_000),
    };
    let result = sat.solve_within(limits);
    work.conflicts += sat.conflicts;
    work.charge(sat.propagations as usize)?;
    Ok(match result {
        sat::Answer::Sat(bits) => Some((
            ResultOfCheck::Model(values),
            boolean::model(&symbols, &bits),
        )),
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    // Check occupancy at the start of every interval, where it can increase.
    fn valid(input: &Input, path: &[i32]) -> bool {
        if path
            .iter()
            .zip(&input.latest)
            .any(|(&t, &h)| !(0..=h).contains(&t))
        {
            return false;
        }
        for r in &input.resources {
            for (&t, &(a, _)) in path.iter().zip(&r.intervals) {
                let v = t + a as i32;
                let slots = path
                    .iter()
                    .zip(&r.intervals)
                    .filter(|&(&s, &(x, y))| (s + x as i32..s + y as i32).contains(&v))
                    .count();
                if slots > r.capacity {
                    return false;
                }
            }
        }
        true
    }

    fn enumerate(input: &Input, path: &mut Vec<i32>) -> bool {
        let j = path.len();
        if j == input.latest.len() {
            return true;
        }
        for t in 0..=input.latest[j] {
            path.push(t);
            if valid(input, path) && enumerate(input, path) {
                return true;
            }
            path.pop();
        }
        false
    }

    #[test]
    fn shifted_intervals_match_exhaustive_occupancy() {
        let mut rng = Rng(28038);
        let mut counts = [0usize; 4];
        for i in 0..1800 {
            let n = 3 + rng.below(3) as usize;
            let latest: Vec<_> = (0..n).map(|_| rng.below(5) as i32).collect();
            let resources = (0..1 + rng.below(2))
                .map(|_| {
                    let capacity = 1 + rng.below(3) as usize;
                    let intervals = latest
                        .iter()
                        .map(|&h| {
                            let end = match i % 4 {
                                0 => 7 - h as u32,
                                1 => 32,
                                _ => 1 + rng.below(6) as u32,
                            };
                            let start = if i % 4 == 2 {
                                0
                            } else {
                                rng.below(u64::from(end)) as u32
                            };
                            (start, end)
                        })
                        .collect();
                    selectors::Resource {
                        capacity,
                        intervals,
                    }
                })
                .collect();
            let original = Input {
                origin: -9,
                latest,
                resources,
            };
            let expected = enumerate(&original, &mut Vec::new());
            let mut input = original.clone();
            let reverse = input.reflect();
            counts[2 * reverse as usize + expected as usize] += 1;
            let order: Vec<_> = (0..n).rev().collect();
            let mut schedule = Schedule::new(&input, &order, 200_000, u64::MAX);
            assert_eq!(
                schedule.solve(&mut Work::new(u64::MAX, None)).unwrap(),
                Some(expected),
                "schedule {i}"
            );
            if expected {
                let mut path = vec![0; n];
                for (&v, &t) in order.iter().zip(&schedule.path) {
                    path[v] = if reverse { input.latest[v] - t } else { t };
                }
                assert!(valid(&original, &path), "schedule {i}: {path:?}");
            }
        }
        assert!(counts.iter().all(|&n| n > 40), "{counts:?}");
    }

    #[test]
    fn a_full_word_can_expire_and_budget_exhaustion_is_inconclusive() {
        let input = Input {
            origin: 0,
            latest: vec![64; 3],
            resources: vec![selectors::Resource {
                capacity: 1,
                intervals: vec![(0, 32); 3],
            }],
        };
        let mut work = Work::new(u64::MAX, None);
        let mut schedule = Schedule::new(&input, &[0, 1, 2], 0, u64::MAX);
        assert!(schedule.solve(&mut work).unwrap().is_none());
        let mut schedule = Schedule::new(&input, &[0, 1, 2], 100, u64::MAX);
        assert!(matches!(
            schedule.solve(&mut Work::new(0, None)),
            Err(Unknown::Budget { .. })
        ));
        let mut schedule = Schedule::new(&input, &[0, 1, 2], 100, u64::MAX);
        assert_eq!(schedule.solve(&mut work).unwrap(), Some(true));
        assert_eq!(schedule.path, [0, 32, 64]);
    }
}
