//! Refute disjunctions of guarded shifts by propagating order alone.
//! Forgetting distances weakens the constraints. Only UNSAT of this
//! relaxation can settle a query. Its private clauses never become
//! part of the numeric solver or another check.
use super::{Atom, Context, Expr, HashMap, Limits, Number, Unknown, Work, boolean, flatten, sat};
use sat::Lit;

type Vertex = usize;
const MAX_DEGREE: usize = 16;
const MAX_TRIANGLES: usize = 20_000;

#[derive(Clone, Copy)]
struct Shift {
    target: Vertex,
    base: Vertex,
    offset: Vertex,
    upper: bool,
    guard: Lit,
}

fn difference(atom: &Atom) -> Option<(Vertex, Vertex)> {
    if atom.bound != Number::ZERO {
        return None;
    }
    match *atom.row {
        [(x, Number::ONE)] => Some((x as usize, 0)),
        [(x, Number::ONE), (y, Number::MINUS_ONE)] => Some((x as usize, y as usize)),
        _ => None,
    }
}

fn shift(atom: &Atom, neg: bool, guard: Lit) -> Option<Shift> {
    use Number as N;
    if atom.bound != N::ZERO {
        return None;
    }
    let lower = atom.lower ^ neg;
    let (target, base, offset, upper) = match *atom.row {
        [(x, N::ONE), (y, N::ONE), (z, N::MINUS_ONE)] => (z, x, y, lower),
        [(x, N::ONE), (y, N::MINUS_ONE), (z, N::ONE)] => (y, x, z, lower),
        [(x, N::ONE), (y, N::MINUS_ONE), (z, N::MINUS_ONE)] => (x, y, z, !lower),
        _ => return None,
    };
    Some(Shift {
        target: target as usize,
        base: base as usize,
        offset: offset as usize,
        upper,
        guard,
    })
}

struct Order {
    sat: sat::Solver,
    le: HashMap<(Vertex, Vertex), Lit>,
    adjacent: Vec<Vec<Vertex>>,
}

impl Order {
    fn new(sat: sat::Solver, n: usize) -> Self {
        Self {
            sat,
            le: HashMap::default(),
            adjacent: vec![Vec::new(); n],
        }
    }

    /// The two directions may both hold (equal values). A strict
    /// comparison x < y is exactly the negation of y <= x.
    fn order(&mut self, x: Vertex, y: Vertex) -> Lit {
        debug_assert_ne!(x, y);
        if let Some(&v) = self.le.get(&(x, y)) {
            return v;
        }
        let v = Lit::pos(self.sat.new_var());
        let w = Lit::pos(self.sat.new_var());
        self.le.insert((x, y), v);
        self.le.insert((y, x), w);
        self.adjacent[x].push(y);
        self.adjacent[y].push(x);
        self.sat.add_clause(&[v, w]);
        v
    }

    fn link(&mut self, atom: &Atom, neg: bool, guard: Lit) {
        let Some((mut x, mut y)) = difference(atom) else {
            return;
        };
        if atom.lower ^ neg {
            std::mem::swap(&mut x, &mut y);
        }
        let cmp = if atom.strict ^ neg {
            !self.order(y, x)
        } else {
            self.order(x, y)
        };
        self.sat.add_clause(&[!guard, cmp]);
    }

    /// Prefer the more frequently shared addend as the offset.
    /// This only chooses which consequences to try.
    fn connect(&mut self, mut shifts: Vec<Shift>, work: &mut Work<'_>) -> Result<bool, Unknown> {
        let n = self.adjacent.len();
        work.charge(n + shifts.len() * 3)?;
        let mut count = vec![0usize; n];
        for s in &shifts {
            count[s.base] += 1;
            count[s.offset] += 1;
        }
        let mut lowers = Vec::new();
        let mut uppers = Vec::new();
        for s in &mut shifts {
            if count[s.base] > count[s.offset] {
                std::mem::swap(&mut s.base, &mut s.offset);
            }
            if s.upper {
                uppers.push(*s);
            } else {
                lowers.push(*s);
            }
        }
        if uppers.is_empty() || lowers.is_empty() {
            return Ok(false);
        }
        // Restrict pairs to nearby bases in the original comparison
        // graph. Skipping remote or high-degree vertices costs strength
        // only. Reuse the marks across traversals.
        let mut pairs = Vec::new();
        let mut near = vec![0; n];
        let mut queue = Vec::new();
        for (i, u) in uppers.into_iter().enumerate() {
            queue.clear();
            queue.push(u.base);
            near[u.base] = i + 1;
            let mut first = 0;
            for _ in 0..3 {
                let last = queue.len();
                for j in first..last {
                    let x = queue[j];
                    let next = &self.adjacent[x];
                    if x == 0 || next.len() > 8 {
                        continue;
                    }
                    work.charge(next.len() + 1)?;
                    for &y in next {
                        if near[y] != i + 1 {
                            near[y] = i + 1;
                            queue.push(y);
                        }
                    }
                }
                first = last;
            }
            work.charge(lowers.len())?;
            for &l in &lowers {
                if u.target == l.target || near[l.base] != i + 1 {
                    continue;
                }
                if let Some(&rev) = self.le.get(&(l.offset, u.offset)) {
                    // u.offset < l.offset is !rev.
                    pairs.push((u, l, rev));
                    if pairs.len() > 4096 {
                        return Ok(false);
                    }
                }
            }
        }
        if pairs.len() < 4 {
            return Ok(false);
        }
        for s in lowers {
            work.step()?;
            if let Some(&positive) = self.le.get(&(0, s.offset)) {
                let bound = self.order(s.base, s.target);
                self.sat.add_clause(&[!s.guard, !positive, bound]);
                let rev = self.order(s.offset, 0);
                let back = self.order(s.target, s.base);
                self.sat.add_clause(&[!s.guard, rev, !back]);
            }
        }
        for (u, l, rev) in pairs {
            // x <= a+d, b+e <= y, a <= b, d < e imply x < y.
            work.step()?;
            let back = self.order(l.target, u.target);
            if u.base == l.base {
                self.sat.add_clause(&[!u.guard, !l.guard, rev, !back]);
            } else {
                let prior = self.order(u.base, l.base);
                self.sat
                    .add_clause(&[!u.guard, !l.guard, rev, !prior, !back]);
            }
        }
        Ok(true)
    }

    /// Eliminate a low-degree vertex and complete its neighborhood.
    /// All six transitive implications on each triangle are valid even
    /// when other comparisons and whole components were omitted.
    fn complete(&mut self, cap: usize, work: &mut Work<'_>) -> Result<bool, Unknown> {
        let mut triangles = 0;
        loop {
            work.charge(self.adjacent.len())?;
            let Some((x, xs)) = self
                .adjacent
                .iter()
                .enumerate()
                .filter(|(_, xs)| !xs.is_empty())
                .min_by_key(|(_, xs)| xs.len())
            else {
                return Ok(true);
            };
            let degree = xs.len();
            triangles += degree * (degree - 1) / 2;
            if degree > MAX_DEGREE
                || triangles > MAX_TRIANGLES
                || self.sat.num_vars() as usize + degree * degree > cap
            {
                return Ok(false);
            }
            work.charge(degree * (MAX_DEGREE + 1) + degree * degree * 4)?;
            let xs = std::mem::take(&mut self.adjacent[x]);
            for (i, &y) in xs.iter().enumerate() {
                work.charge(self.adjacent[y].len())?;
                self.adjacent[y].retain(|&v| v != x);
                for &z in &xs[..i] {
                    self.order(y, z);
                    for (a, b, c) in [
                        (x, y, z),
                        (y, z, x),
                        (z, x, y),
                        (x, z, y),
                        (z, y, x),
                        (y, x, z),
                    ] {
                        self.sat.add_clause(&[
                            !self.le[&(a, b)],
                            !self.le[&(b, c)],
                            self.le[&(a, c)],
                        ]);
                    }
                }
            }
        }
    }
}

/// Prefer the inactive polarity of gates that imply a shift. In a
/// topologically built circuit, considering newer gates first tends to
/// select the enclosing alternatives before their individual tests.
/// These are ordinary SAT decisions and introduce no clauses.
fn preferences(
    encoding: &boolean::Encoding,
    shifts: &[Shift],
    work: &mut Work<'_>,
) -> Result<Vec<Lit>, Unknown> {
    let n = encoding.sat.num_vars() as usize;
    work.charge(n * 2)?;
    let mut count = vec![[0u32; 2]; n];
    for s in shifts {
        // If p implies guard, !guard implies !p through the same
        // binary clause. Count !p as a suggested decision.
        for l in encoding.sat.binary_implications(!s.guard) {
            work.step()?;
            count[l.var() as usize][usize::from(l.is_neg())] += 1;
        }
    }
    let mut out = Vec::new();
    for (i, [pos, neg]) in count.into_iter().enumerate().rev() {
        if pos + neg != 0
            && encoding.bounds[2 * i..2 * i + 2]
                .iter()
                .all(Option::is_none)
        {
            out.push(Lit::new(i as u32, pos > neg));
            if out.len() == 512 {
                break;
            }
        }
    }
    Ok(out)
}

pub(super) fn attempt(
    encoding: &boolean::Encoding,
    active: &[(&Atom, Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
    max_conflicts: u64,
) -> Result<bool, Unknown> {
    let old = &encoding.sat;
    let size = old.num_vars() as usize;
    if size > 32_768
        || encoding.bounds.len() != size * 2
        || old.num_clauses() > 131_072
        || size + encoding.bounds.len() + 18_432 > cap
    {
        return Ok(false);
    }
    work.charge(3 * size + old.num_clauses() + n)?;
    let mut order = Order::new(old.clone(), n);
    let mut shifts = Vec::new();
    for (index, bound) in encoding.bounds.iter().enumerate() {
        let Some((i, neg)) = *bound else {
            continue;
        };
        work.step()?;
        let guard = Lit(index as u32);
        let atom = active[i].0;
        if let Some(s) = shift(atom, neg, guard) {
            shifts.push(s);
        } else {
            order.link(atom, neg, guard);
        }
    }
    if !(8..=512).contains(&shifts.len()) {
        return Ok(false);
    }
    let preferred = preferences(encoding, &shifts, work)?;
    let ready = order.connect(shifts, work)? && order.complete(cap, work)?;
    let sat = &mut order.sat;
    work.charge((sat.propagations - old.propagations) as usize)?;
    if !ready {
        return Ok(false);
    }
    let fixed_len = if preferred.is_empty() {
        0
    } else {
        sat.num_vars() as usize
    };
    work.charge(fixed_len)?;
    let mut limits = Limits {
        conflicts: (max_conflicts.saturating_sub(work.conflicts) / 8).min(65_536),
        propagations: (work.limit.saturating_sub(work.propagations) / 8).min(32_000_000),
    };
    let (c, p) = (sat.conflicts, sat.propagations);
    let mut path = Vec::new();
    let mut fixed = vec![false; fixed_len];
    // Give hints a bounded share of the private trial's propagation
    // allowance. Fall back to the solver's default order when spent.
    let mut remaining = if preferred.is_empty() {
        0
    } else {
        limits.propagations / 4
    };
    limits.propagations -= remaining;
    let answer = sat.solve_guided(limits, |trail, keep, _, _, hint| {
        if work.expired() {
            return Err(Unknown::Deadline);
        }
        if remaining != 0 {
            let cost = (path.len() - keep) + (trail.len() - keep) + preferred.len();
            if cost as u64 > remaining {
                remaining = 0;
                return Ok(None);
            }
            work.charge(cost)?;
            remaining -= cost as u64;
            for x in path.drain(keep..) {
                fixed[x] = false;
            }
            for l in &trail[keep..] {
                let x = l.var() as usize;
                fixed[x] = true;
                path.push(x);
            }
            *hint = preferred.iter().copied().find(|l| !fixed[l.var() as usize]);
        }
        Ok(None)
    });
    work.conflicts += sat.conflicts - c;
    work.charge((sat.propagations - p) as usize)?;
    Ok(matches!(answer?, sat::Answer::Unsat))
}

pub(super) fn candidate(
    cx: &Context,
    ps: &[Expr],
    active: &[(&Atom, Expr)],
    n: usize,
    work: &mut Work<'_>,
    max_conflicts: u64,
) -> bool {
    if !(32..=768).contains(&n)
        || !(96..=4096).contains(&active.len())
        || ps.len() > 4096
        || work.limit.saturating_sub(work.propagations) < 8_000_000
        || max_conflicts.saturating_sub(work.conflicts) < 4096
        || work.charge(active.len()).is_err()
        || active
            .iter()
            .filter(|(a, _)| a.row.len() == 3)
            .take(16)
            .count()
            < 16
    {
        return false;
    }
    let mut left = 16384;
    let Some(leaves) = flatten(
        cx,
        ps.iter().map(|p| (p.index(), true)).collect(),
        true,
        &mut left,
        work,
    ) else {
        return false;
    };
    leaves
        .into_iter()
        .any(|leaf| flatten(cx, vec![leaf], false, &mut left, work).is_some_and(|xs| xs.len() >= 8))
}

#[cfg(test)]
#[path = "order_tests.rs"]
mod tests;
