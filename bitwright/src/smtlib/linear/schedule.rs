//! Candidate models for repeated capacity constraints. A run that
//! translates with its chain's first true position suggests an activity
//! with a duration and one demand per resource. Neither the schedule nor
//! the implied precedence graph is used to prove an inconsistency.
//! Every candidate must satisfy every original arithmetic atom.
use super::{Atom, Number, Unknown, Work};

type Score = (usize, usize, usize);
const POOL: usize = 16;
const INITIAL: usize = 48;
const LANES: usize = 8;
#[derive(Clone, Copy, Debug)]
struct Activity {
    duration: usize,
    amount: [u8; LANES],
    lo: [usize; 2],
    hi: [usize; 2],
}
struct Schedule {
    jobs: Vec<Activity>,
    capacity: [u8; LANES],
    horizon: usize,
    max_time: usize,
    succ: Vec<Vec<usize>>,
    pred: Vec<Vec<usize>>,
}
// Every capacity and demand fits in seven bits. The extra high bit
// prevents borrows between bytes, and remains set in a byte exactly
// when that resource has room. A successful test permits ordinary
// subtraction on the original packed word, again without borrows.
fn fits(room: u64, needed: u64) -> bool {
    const HIGH: u64 = 0x8080_8080_8080_8080;
    ((room | HIGH) - needed) & HIGH == HIGH
}
impl Schedule {
    // Serially place activities in precedence order into the earliest
    // slot with enough capacity. A reversed pass uses the reflected
    // release times, due dates and precedence relation.

    fn generate(
        &self,
        order: &[usize],
        reverse: usize,
        load: &mut [u64],
        start: &mut [usize],
        work: &mut Work<'_>,
    ) -> Result<Score, Unknown> {
        work.charge(load.len() + self.max_time + self.jobs.len() * 3)?;

        for (s, a) in start.iter_mut().zip(&self.jobs) {
            *s = a.lo[reverse];
        }
        load.fill(u64::from_le_bytes(self.capacity));
        let mut late = 0usize;
        let mut delay = 0usize;
        let mut total = 0usize;
        let next = if reverse == 0 { &self.succ } else { &self.pred };
        for k in 0..order.len() {
            let i = order[if reverse == 0 { k } else { order.len() - k - 1 }];
            let j = &self.jobs[i];
            work.charge(next[i].len())?;
            let mut s = start[i];
            let needed = u64::from_le_bytes(j.amount);
            'find: loop {
                for t in (s..s + j.duration).rev() {
                    work.step()?;
                    if !fits(load[t], needed) {
                        s = t + 1;
                        continue 'find;
                    }
                }
                break;
            }
            for row in &mut load[s..s + j.duration] {
                *row -= needed;
            }
            let diff = s.saturating_sub(j.hi[reverse]);
            late = late.max(diff);
            delay += diff;
            total += s;
            start[i] = s;
            for &v in &next[i] {
                start[v] = start[v].max(s + j.duration);
            }
        }
        if reverse == 1 {
            for (s, j) in start.iter_mut().zip(&self.jobs) {
                *s = (self.horizon + late).saturating_sub(*s + j.duration);
            }
        }
        Ok((late, delay, total))
    }
    // Reinsertion between the last predecessor and the first successor
    // preserves topological order, as does prefix crossover below.
    fn mutate(&self, order: &mut [usize], count: usize, seed: &mut u64, positions: &mut [usize]) {
        for _ in 0..count {
            let from = draw(seed, order.len());
            let i = order[from];
            for (p, &x) in order.iter().enumerate() {
                positions[x] = p;
            }
            let left = self.pred[i]
                .iter()
                .map(|&x| positions[x] + 1)
                .max()
                .unwrap_or(0);
            let right = self.succ[i]
                .iter()
                .map(|&x| positions[x])
                .min()
                .unwrap_or(order.len());
            let at = left + draw(seed, right - left);
            if at < from {
                order[at..=from].rotate_right(1);
            } else if at > from {
                order[from..=at].rotate_left(1);
            }
        }
    }
    fn init(&self, mode: usize, rev: usize, seed: &mut u64) -> Vec<usize> {
        let mut order = Vec::new();
        let (after, before) = if rev == 0 {
            (&self.succ, &self.pred)
        } else {
            (&self.pred, &self.succ)
        };
        let mut pending: Vec<_> = before.iter().map(|v| v.len()).collect();
        let mut ready: Vec<_> = (0..self.jobs.len()).filter(|&i| pending[i] == 0).collect();
        while !ready.is_empty() {
            let mut best = (i64::MAX, 0);
            for (idx, &i) in ready.iter().enumerate() {
                let j = &self.jobs[i];
                let lo = j.lo[rev] as i64;
                let hi = j.hi[rev] as i64;
                let weight = j.amount.iter().copied().map(i64::from).sum::<i64>();
                let nr = after[i].len() as i64;
                let score = match mode % 6 {
                    0 => hi,
                    1 => hi - lo,
                    2 => hi - nr * 5,
                    3 => hi - lo - weight / 3,
                    4 => hi + lo,
                    _ => lo - nr * 5,
                };
                let noise = (mode / 6).min(20) as i64;
                best = best.min((score * 32 + noise * (draw(seed, 512) as i64), idx));
            }
            let i = ready.swap_remove(best.1);
            order.push(i);
            for &v in &after[i] {
                pending[v] -= 1;
                if pending[v] == 0 {
                    ready.push(v);
                }
            }
        }
        if rev == 1 {
            order.reverse();
        }
        order
    }
}
// Fixed local sequence for reproducible tie breaking.
fn draw(seed: &mut u64, n: usize) -> usize {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 32) as usize % n
}
pub(super) struct Layout {
    horizon: usize,
    lanes: usize,
    capacity: [u8; LANES],
    jobs: Vec<Option<Activity>>,
}
impl Layout {
    pub(super) fn new(chains: usize, groups: usize) -> Option<Self> {
        if !(2..=256).contains(&chains) || groups > LANES {
            return None;
        }
        Some(Self {
            horizon: 0,
            lanes: 0,
            capacity: [0; LANES],
            jobs: vec![None; chains],
        })
    }
    pub(super) fn record(
        &mut self,
        chains: &[(usize, usize)],
        blocks: &[super::Block],
        capacity: i32,
        horizon: usize,
    ) -> Option<()> {
        if horizon > 256 || self.lanes >= LANES || (self.lanes > 0 && self.horizon != horizon) {
            return None;
        }
        self.horizon = horizon;
        if !(1..=127).contains(&capacity) {
            return None;
        }
        self.capacity[self.lanes] = capacity as u8;
        for (i, &(lo, hi)) in chains.iter().enumerate() {
            let b = blocks[lo];
            if b.width == 0 {
                continue;
            }
            if b.weight > capacity as i64 {
                return None;
            }
            // A conjunction is visited in stack order. Try the
            // opposite row order as the increasing time axis.
            let earliest = horizon - b.first - b.width;
            let latest = earliest + hi - lo;
            if latest + b.width > horizon {
                return None;
            }
            if !blocks[lo..=hi]
                .iter()
                .enumerate()
                .all(|(k, r)| r.width == b.width && r.weight == b.weight && r.first + k == b.first)
            {
                return None;
            }
            let job = self.jobs[i].get_or_insert(Activity {
                duration: b.width,
                amount: [0; LANES],
                lo: [earliest, horizon - latest - b.width],
                hi: [latest, horizon - earliest - b.width],
            });
            if job.duration != b.width || job.lo[0] != earliest {
                return None;
            }
            job.amount[self.lanes] = u8::try_from(b.weight).ok()?;
        }
        self.lanes += 1;
        Some(())
    }
    pub(super) fn finish(
        self,
        chains: &[(usize, usize)],
        span: &[Option<(usize, usize)>],
        mut gate: Vec<Option<(usize, usize)>>,
        forced: Vec<bool>,
        follows: &[Vec<usize>],
    ) -> Option<Candidate> {
        let mut jobs = Vec::new();
        let mut ids = vec![None; span.len()];
        let mut indices = Vec::new();
        for (i, &c) in self.jobs.iter().enumerate() {
            if let Some(j) = c {
                let (lo, hi) = chains[i];
                ids[lo..=hi].fill(Some(jobs.len()));
                indices.push((lo, hi));
                jobs.push(j);
            }
        }
        let count = jobs.len();
        if !(2..=256).contains(&count) {
            return None;
        }
        let mut links = vec![false; count * count];
        for (v, &id) in ids.iter().enumerate() {
            let Some(i) = id else {
                continue;
            };
            for &l in &follows[2 * v + 1] {
                if l & 1 == 0 {
                    continue;
                }
                let Some(j) = ids[l / 2] else {
                    continue;
                };
                if i != j {
                    links[j * count + i] = true;
                }
            }
        }
        let mut succ = vec![vec![]; count];
        let mut pred = succ.clone();
        for i in 0..count {
            for j in 0..count {
                if links[i * count + j] {
                    succ[i].push(j);
                    pred[j].push(i);
                }
            }
        }
        let s = Schedule {
            succ,
            pred,
            capacity: self.capacity,
            max_time: self.horizon + jobs.iter().map(|j| j.duration).sum::<usize>(),
            jobs,
            horizon: self.horizon,
        };
        // Even placing every task after all earlier tasks fits in this
        // scratch space. A cycle prevents using this proposal only.
        let mut seed = 0;
        if s.max_time > 4096 || s.init(0, 0, &mut seed).len() != count {
            return None;
        }
        for (z, g) in gate.iter_mut().enumerate() {
            if span[z].is_some() || forced[2 * z] {
                *g = None;
            }
        }
        Some(Candidate {
            s,
            indices,
            gate,
            forced,
        })
    }
}

pub(in super::super) struct Candidate {
    s: Schedule,
    indices: Vec<(usize, usize)>,
    gate: Vec<Option<(usize, usize)>>,
    forced: Vec<bool>,
}
impl Candidate {
    pub(in super::super) fn search(
        &self,
        rows: &[Atom],
        work: &mut Work<'_>,
        retry: bool,
    ) -> Result<Option<Vec<Number>>, Unknown> {
        // Only a single bounded retry is allowed. Leave room both for
        // exact replay and for fallback to ordinary propagation.
        let mut limit = if retry { 96_000_000 } else { 2_000_000 };
        let begin = work.propagations;
        if work.limit.saturating_sub(begin) < limit * 2 + 4_000_000 {
            return Ok(None);
        }
        let s = &self.s;
        let mut seed = 1;
        let attempts = if retry { 8192 } else { INITIAL };
        let mut load = vec![u64::from_le_bytes(s.capacity); s.max_time + 1];
        let mut start = vec![0; s.jobs.len()];
        let mut pos = start.clone();
        let mut pool = Vec::<(Score, usize, Vec<usize>)>::new();

        let mut order = Vec::new();
        let mut keys = vec![0; s.jobs.len()];
        for iter in 0..attempts {
            // Try varied due-date, slack and successor priorities first.
            // Only refine schedules that were already close to fitting.
            if work.propagations - begin >= limit {
                return Ok(None);
            }
            if iter == INITIAL {
                let ((lateness, _, _), _, _) = &pool[0];
                if lateness * 8 > s.horizon {
                    return Ok(None);
                }
                // A borderline fit can still yield a cheap witness.
                // Keep one quarter of the retry budget for those cases.
                if lateness * 12 > s.horizon {
                    limit /= 4;
                }
            }
            let count = s.jobs.len();
            let mut rev = if iter < INITIAL || iter % 64 == 0 {
                work.charge(count * count * 2)?;
                let rev = iter % 2;
                order = s.init(iter / 2, rev, &mut seed);
                rev
            } else {
                work.charge(count * 32)?;
                let choose = draw(&mut seed, 2);
                let a = draw(&mut seed, pool.len());
                let b = draw(&mut seed, pool.len());
                let who = if choose == 0 { a.min(b) } else { a };
                order.clone_from(&pool[who].2);
                if draw(&mut seed, 5) == 0 {
                    let cut = draw(&mut seed, order.len());
                    pos.fill(0);
                    for &v in &order[..cut] {
                        pos[v] = 1;
                    }
                    let mut k = cut;
                    for &v in &pool[b].2 {
                        if pos[v] == 0 {
                            order[k] = v;
                            k += 1;
                        }
                    }
                }
                let n = 1 + draw(&mut seed, 6);
                s.mutate(&mut order, n, &mut seed, &mut pos);
                if draw(&mut seed, 6) == 0 {
                    1 - pool[who].1
                } else {
                    pool[who].1
                }
            };
            let mut score = s.generate(&order, rev, &mut load, &mut start, work)?;
            // Reorder by finish time before a reverse pass or by start
            // time before a forward pass. Stable sorting preserves ties.
            for _ in 0..2 {
                work.charge(count * 10)?;
                if score.0 == 0 {
                    break;
                }
                for (i, t) in start.iter().enumerate() {
                    keys[i] = *t + if rev == 0 { s.jobs[i].duration } else { 0 };
                }
                order.sort_by_key(|&i| keys[i]);
                rev = 1 - rev;
                score = s.generate(&order, rev, &mut load, &mut start, work)?;
            }
            if score.0 == 0 {
                return self.check(&start, rows, work);
            }
            let index = pool.partition_point(|(q, _, _)| *q < score);
            if index < POOL {
                if index < pool.len() && pool[index].0 == score {
                    if draw(&mut seed, 3) == 0 {
                        pool[index] = (score, rev, order.clone());
                    }
                } else {
                    pool.insert(index, (score, rev, order.clone()));
                    if pool.len() > POOL {
                        pool.pop();
                    }
                }
            }
        }
        Ok(None)
    }
    fn check(
        &self,
        start: &[usize],
        rows: &[Atom],
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Number>>, Unknown> {
        let n = self.gate.len();
        work.charge(3 * n)?;
        let mut values = vec![Number::ZERO; n];
        for (i, &v) in start.iter().enumerate() {
            let (lo, hi) = self.indices[i];
            if !(self.s.jobs[i].lo[0]..=self.s.jobs[i].hi[0]).contains(&v) {
                return Ok(None);
            }
            let d = lo + v - self.s.jobs[i].lo[0];
            values[d..=hi].fill(Number::ONE);
        }
        for (v, value) in values.iter_mut().enumerate() {
            if self.forced[2 * v + 1] {
                *value = Number::ONE;
            }
        }
        for (z, &g) in self.gate.iter().enumerate() {
            if let Some((a, b)) = g
                && values[a] == Number::ONE
                && values[b] == Number::ZERO
            {
                values[z] = Number::ONE;
            }
        }
        let begin = work.propagations;
        for row in rows {
            if row.row.len() > 65536 || work.propagations - begin > 4_000_000 {
                return Ok(None);
            }
            work.charge(row.row.len() + 1)?;
            if !row.holds(&values).unwrap_or(false) {
                return Ok(None);
            }
        }
        if work.expired() {
            return Err(Unknown::Deadline);
        }
        Ok(Some(values))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn capacity_checks_are_independent_across_bytes() {
        for lane in 0..LANES {
            for free in 0..=127 {
                for request in 0..=127 {
                    let mut room = [127, 0, 7, 126, 0, 127, 1, 0];
                    let mut used = [127, 0, 6, 126, 0, 125, 1, 0];
                    room[lane] = free;
                    used[lane] = request;
                    let a = u64::from_le_bytes(room);
                    let b = u64::from_le_bytes(used);
                    assert_eq!(fits(a, b), free >= request);
                    if free >= request {
                        let rest = (a - b).to_le_bytes();
                        for i in 0..LANES {
                            assert_eq!(rest[i], room[i] - used[i]);
                        }
                    }
                }
            }
        }
    }
}
