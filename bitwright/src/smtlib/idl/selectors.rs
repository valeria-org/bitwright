//! A disjunction of Boolean selectors says that each task uses at least
//! one of several machines. For each machine, guarded difference clauses
//! can require two intervals to be disjoint whenever both select it.
//! Matching the selectors across tasks gives a necessary capacity bound.
//! Clause order, additional guards and the names of the variables do not
//! participate in the proof. Only direct conjuncts are used.

use super::{Context, Edge, Expr, IdMap, IdSet, OpCode, Unknown, Work};

const MAX_COLORS: usize = 4;
const MAX_SPAN: i128 = 256;

#[derive(Clone)]
pub(super) struct Resource {
    pub(super) capacity: usize,
    // Occupied interval relative to the starting time of each task.
    pub(super) intervals: Vec<(u32, u32)>,
}
#[derive(Clone)]
pub(super) struct Input {
    pub(super) origin: i128,
    pub(super) latest: Vec<i32>,
    pub(super) resources: Vec<Resource>,
}

type Selectors = Vec<u32>;
type Gap = [i32; 2];

struct Clauses {
    allowed: Vec<Selectors>,
    possible: IdMap<u32, u32>,
    // Key (selector on i, selector on j, i, j). The alternatives are
    // start[i] + gap[0] <= start[j] or start[j] + gap[1] <= start[i].
    gaps: IdMap<[u32; 4], Gap>,
    lo: Vec<i128>,
    hi: Vec<i128>,
}

impl Clauses {
    fn clause(&mut self, literals: &[(u32, bool)], atoms: &IdMap<u32, Edge>) {
        let mut guards = Vec::new();
        let mut bounds = Vec::new();
        for &(id, neg) in literals {
            if let Some(&e) = atoms.get(&id) {
                bounds.push(if neg { e.opposite() } else { e });
            } else {
                guards.push((id, neg));
            }
        }
        match (&bounds[..], &guards[..]) {
            ([], g) if !g.is_empty() && g.iter().all(|x| !x.1) => {
                let mut row: Vec<_> = g.iter().map(|x| x.0).collect();
                row.sort_unstable();
                row.dedup();
                self.allowed.push(row);
            }
            ([e], []) if e.from == 0 && e.to != 0 => {
                let h = &mut self.hi[e.to as usize - 1];
                *h = (*h).min(e.bound);
            }
            ([e], []) if e.to == 0 && e.from != 0 => {
                let l = &mut self.lo[e.from as usize - 1];
                *l = (*l).max(-e.bound);
            }
            ([a, b], [(x, true), (y, true)])
                if a.from == b.to
                    && a.to == b.from
                    && a.to != a.from
                    && a.to != 0
                    && a.from != 0
                    && x != y
                    && a.bound.unsigned_abs() <= 64
                    && b.bound.unsigned_abs() <= 64 =>
            {
                let (i, j) = (a.to - 1, a.from - 1);
                // A guard's owner is inferred only to find alignments.
                // The exact clause for every aligned pair is required below.
                let mask = (1u32 << i) | (1u32 << j);
                for k in [x, y] {
                    *self.possible.entry(*k).or_insert(mask) &= mask;
                }
                let (p, q) = (-a.bound as i32, -b.bound as i32);
                for (u, v) in [(*x, *y), (*y, *x)] {
                    for (lhs, rhs, pair) in [(i, j, [p, q]), (j, i, [q, p])] {
                        let prior = self.gaps.entry([u, v, lhs, rhs]).or_insert(pair);
                        if pair[0] + pair[1] > prior[0] + prior[1] {
                            *prior = pair;
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn align(&self, first: &[u32], other: &[u32], j: u32) -> Option<Selectors> {
        if first.len() != other.len() {
            return None;
        }
        let mut result = Vec::new();
        for &x in first {
            let (_, y) = other
                .iter()
                .copied()
                .filter(|y| !result.contains(y))
                .filter_map(|y| self.gaps.get(&[x, y, 0, j]).map(|g| (g[0] + g[1], y)))
                .max()?;
            result.push(y);
        }
        Some(result)
    }

    fn resource(&self, labels: &[Selectors]) -> Option<Resource> {
        let n = labels.len();
        let mut gap = vec![vec![i32::MAX; n]; n];
        for i in 0..n {
            for j in 0..i {
                for (&x, &y) in labels[i].iter().zip(&labels[j]) {
                    let &[a, b] = self.gaps.get(&[x, y, i as u32, j as u32])?;
                    gap[i][j] = gap[i][j].min(a);
                    gap[j][i] = gap[j][i].min(b);
                }
            }
        }
        // Try factoring gap[i][j] as end[i] - begin[j], relative
        // to begin[0] = 0. Check the implication on every pair.
        let mut begin = vec![0; n];
        let mut end: Vec<_> = gap.iter().map(|g| g[0]).collect();
        for (j, b) in begin.iter_mut().enumerate().skip(1) {
            let i = if j == 1 { 2 } else { 1 };
            *b = end[i] - gap[i][j];
        }
        end[0] = gap[0][1] + begin[1];
        let origin = *begin.iter().min()?;
        let mut intervals = Vec::new();
        for i in 0..n {
            if end[i] <= begin[i] || end[i] - origin > 32 {
                return None;
            }
            for (j, &b) in begin.iter().enumerate() {
                if i != j && end[i] - b > gap[i][j] {
                    return None;
                }
            }
            intervals.push(((begin[i] - origin) as u32, (end[i] - origin) as u32));
        }
        Some(Resource {
            capacity: labels[0].len(),
            intervals,
        })
    }

    fn finish(&self, work: &mut Work<'_>) -> Result<Option<Input>, Unknown> {
        let n = self.lo.len();
        let origin = *self.lo.iter().min().expect("tasks");
        if origin == i128::MIN || self.hi.iter().any(|&h| h < origin || h > origin + MAX_SPAN) {
            return Ok(None);
        }
        let mut groups = vec![Vec::new(); n];
        for row in &self.allowed {
            let Some(&mask) = self.possible.get(&row[0]) else {
                continue;
            };
            if mask.is_power_of_two() && row.iter().all(|k| self.possible.get(k) == Some(&mask)) {
                groups[mask.trailing_zeros() as usize].push(row);
            }
        }
        if groups.iter().any(|g| g.is_empty() || g.len() > 16) {
            return Ok(None);
        }
        let mut resources = Vec::new();
        let mut lanes = 0;
        'candidate: for &anchor in &groups[0] {
            if anchor.len() + lanes > 8 {
                continue;
            }
            let mut labels = vec![anchor.clone()];
            for (j, g) in groups.iter().enumerate().skip(1) {
                work.charge(g.len() * anchor.len() * anchor.len())?;
                let Some(row) = g.iter().find_map(|r| self.align(anchor, r, j as u32)) else {
                    continue 'candidate;
                };
                labels.push(row);
            }
            work.charge(n * n * anchor.len())?;
            if let Some(r) = self.resource(&labels) {
                lanes += r.capacity;
                resources.push(r);
                if resources.len() == 3 {
                    break;
                }
            }
        }
        if resources.is_empty() {
            return Ok(None);
        }
        let latest = self.hi.iter().map(|h| (h - origin) as i32).collect();
        Ok(Some(Input {
            origin,
            latest,
            resources,
        }))
    }
}

pub(super) fn extract(
    cx: &Context,
    ps: &[Expr],
    active: &[(Edge, Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
) -> Result<Option<Input>, Unknown> {
    if !(3..=32).contains(&n) || active.len() < n * (n - 1) || active.len() > 16_384 {
        return Ok(None);
    }
    let atoms: IdMap<_, _> = active.iter().map(|&(e, v)| (v.index(), e)).collect();
    let mut clauses = Clauses {
        lo: vec![i128::MIN; n],
        hi: vec![i128::MAX; n],
        possible: IdMap::default(),
        allowed: Vec::new(),
        gaps: IdMap::default(),
    };
    let mut stack: Vec<_> = ps.iter().map(|p| (p.index(), false)).collect();
    let mut seen = IdSet::default();
    let mut pending = Vec::new();
    let mut literals = Vec::new();
    let mut left = cap.min(120_000);
    'outer: while let Some((id, neg)) = stack.pop() {
        if left == 0 {
            return Ok(None);
        }
        left -= 1;
        work.step()?;
        if !seen.insert((id, neg)) {
            continue;
        }
        let node = cx.node(id);
        match (node.op, neg) {
            (OpCode::Not, _) => {
                stack.push((node.a, !neg));
                continue;
            }
            (OpCode::And, false) | (OpCode::Or, true) => {
                stack.extend([(node.a, neg), (node.b, neg)]);
                continue;
            }
            _ => {}
        }
        pending.clear();
        literals.clear();
        pending.push((id, neg));
        while let Some((v, s)) = pending.pop() {
            if left == 0 {
                return Ok(None);
            }
            left -= 1;
            work.step()?;
            let sub = cx.node(v);
            match (sub.op, s) {
                (OpCode::Not, _) => pending.push((sub.a, !s)),
                (OpCode::Or, false) | (OpCode::And, true) => {
                    pending.extend([(sub.a, s), (sub.b, s)])
                }
                (OpCode::Sym, _) if literals.len() < MAX_COLORS => literals.push((v, s)),
                _ => continue 'outer,
            }
        }
        clauses.clause(&literals, &atoms);
    }
    clauses.finish(work)
}
