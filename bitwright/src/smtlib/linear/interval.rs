//! Propagate integer bounds through sparse inequalities before pivoting.
//! A bound is justified by one active inequality and the earlier bounds
//! on its other terms. Expanding that DAG gives a clause over SAT literals.
//! An incomplete or expensive propagation run falls back to the tableau.
use super::{Atom, Expr, Number, Unknown, Work, sat::Lit};
use std::collections::VecDeque;

struct Row {
    /// Each coefficient is positive. 2*x denotes x and 2*x+1 denotes -x.
    terms: Vec<(usize, i64)>,
    rhs: i64,
}

struct Update {
    at: usize,
    side: usize,
    value: i64,
    old: Option<usize>,
    literal: Lit,
    start: usize,
}

pub(super) struct Domains {
    rows: Vec<Option<Row>>,
    watches: Vec<Vec<usize>>,
    trail: Vec<Lit>,
    assigned: Vec<bool>,
    lower: Vec<Option<usize>>,
    updates: Vec<Update>,
    links: Vec<usize>,
    queue: VecDeque<usize>,
    queued: Vec<bool>,
    remaining: usize,
}

pub(super) enum Progress {
    Stable,
    Lemma(Vec<Lit>),
    Fallback,
}

impl Domains {
    pub(super) fn compile(
        atoms: &[Option<(usize, bool)>],
        active: &[(&Atom, Expr)],
        n: usize,
        work: &mut Work<'_>,
    ) -> Result<Option<Self>, Unknown> {
        if n < 8 || atoms.len() < 64 {
            return Ok(None);
        }
        let mut rows = Vec::with_capacity(atoms.len());
        let mut watches = vec![Vec::new(); 2 * n];
        let mut choices = 0;
        for (i, entry) in atoms.iter().enumerate() {
            let Some(&(j, negative)) = entry.as_ref() else {
                rows.push(None);
                continue;
            };
            let atom = active[j].0;
            let opposite;
            let atom = if negative {
                let Ok(neg) = atom.opposite(false) else {
                    return Ok(None);
                };
                opposite = neg;
                &opposite
            } else {
                atom
            };
            work.charge(atom.row.len() + 1)?;
            if atom.strict || atom.bound.den != 1 || atom.row.len() > 64 {
                return Ok(None);
            }
            let Ok(rhs) = i64::try_from(atom.bound.num) else {
                return Ok(None);
            };
            let Some(rhs) = (if atom.lower {
                rhs.checked_neg()
            } else {
                Some(rhs)
            }) else {
                return Ok(None);
            };
            let mut terms = Vec::with_capacity(atom.row.len());
            for &(v, c) in atom.row.iter() {
                if c.den != 1 || c.num == 0 {
                    return Ok(None);
                }
                let Ok(mag) = i64::try_from(c.num.unsigned_abs()) else {
                    return Ok(None);
                };
                let side = v as usize * 2 + usize::from((c.num < 0) != atom.lower);
                watches[side].push(i);
                terms.push((side, mag));
            }
            choices += usize::from(terms.len() == 1);
            rows.push(Some(Row { terms, rhs }));
        }
        if choices < n / 2 {
            return Ok(None);
        }
        Ok(Some(Self {
            rows,
            watches,
            trail: vec![],
            assigned: vec![false; atoms.len()],
            lower: vec![None; 2 * n],
            updates: vec![],
            links: vec![],
            queue: VecDeque::new(),
            queued: vec![false; atoms.len()],
            remaining: 2_000_000,
        }))
    }

    fn enqueue(&mut self, i: usize) {
        if !self.queued[i] && !self.assigned[i ^ 1] && self.rows[i].is_some() {
            self.queued[i] = true;
            self.queue.push_back(i);
        }
    }

    fn sync(&mut self, trail: &[Lit], keep: usize) {
        if self.trail.len() > keep {
            for i in self.queue.drain(..) {
                self.queued[i] = false;
            }
            for lit in self.trail.drain(keep..) {
                self.assigned[lit.0 as usize] = false;
            }
            while self.updates.last().is_some_and(|u| u.at > keep) {
                let u = self.updates.pop().unwrap();
                self.lower[u.side] = u.old;
                self.links.truncate(u.start);
            }
        }
        for &l in &trail[self.trail.len()..] {
            let i = l.0 as usize;
            self.assigned[i] = true;
            self.trail.push(l);
            self.enqueue(i);
        }
    }

    fn bound(&self, side: usize) -> Option<i64> {
        self.lower[side].map(|i| self.updates[i].value)
    }

    /// The inequality is impossible under the cited bounds. If the
    /// guard is still unassigned this propagates its negation.
    fn explain(&self, i: usize, row: &Row) -> Vec<Lit> {
        let mut lemma = vec![!Lit(i as u32)];
        let mut pending: Vec<_> = row
            .terms
            .iter()
            .map(|&(s, _)| self.lower[s].unwrap())
            .collect();
        let mut seen = vec![false; self.updates.len()];
        while let Some(k) = pending.pop() {
            if std::mem::replace(&mut seen[k], true) {
                continue;
            }
            let update = &self.updates[k];
            lemma.push(!update.literal);
            let stop = self
                .updates
                .get(k + 1)
                .map_or(self.links.len(), |u| u.start);
            pending.extend_from_slice(&self.links[update.start..stop]);
        }
        lemma.sort_unstable_by_key(|l| l.0);
        lemma.dedup();
        let first = lemma.iter().position(|l| l.0 as usize == i ^ 1).unwrap();
        lemma.swap(0, first);
        lemma
    }

    /// For sum(a*x) <= b subtract every known minimum. If exactly one
    /// term is unbounded, only that term can receive an upper bound.
    fn propagate(&mut self, i: usize) -> Option<Progress> {
        let row = self.rows[i].as_ref()?;
        let mut residual = row.rhs;
        let mut missing = None;
        for &(s, c) in &row.terms {
            if let Some(min) = self.bound(s) {
                residual = residual.checked_sub(min.checked_mul(c)?)?;
            } else if missing.replace(s).is_some() {
                return Some(Progress::Stable);
            }
        }
        if missing.is_none() && residual < 0 {
            return Some(Progress::Lemma(self.explain(i, row)));
        }
        if !self.assigned[i] {
            return Some(Progress::Stable);
        }
        for &(s, c) in &row.terms {
            if missing.is_some_and(|u| u != s) {
                continue;
            }
            let upper = residual
                .div_euclid(c)
                .checked_add(self.bound(s).unwrap_or(0))?;
            let side = s ^ 1;
            let value = upper.checked_neg()?;
            if self.bound(side).is_some_and(|old| old >= value) {
                continue;
            }
            let start = self.links.len();
            for &(other, _) in &row.terms {
                if other != s {
                    self.links.push(self.lower[other]?);
                }
            }
            let old = self.lower[side].replace(self.updates.len());
            self.updates.push(Update {
                at: self.trail.len(),
                side,
                value,
                old,
                literal: Lit(i as u32),
                start,
            });
            for &j in &self.watches[side] {
                if !self.queued[j] && !self.assigned[j ^ 1] {
                    self.queued[j] = true;
                    self.queue.push_back(j);
                }
            }
        }
        Some(Progress::Stable)
    }

    pub(super) fn check(
        &mut self,
        trail: &[Lit],
        keep: usize,
        work: &mut Work<'_>,
    ) -> Result<Progress, Unknown> {
        work.charge(trail.len() - keep.min(self.trail.len()))?;
        self.sync(trail, keep);
        while let Some(i) = self.queue.pop_front() {
            self.queued[i] = false;
            if self.assigned[i ^ 1] {
                continue;
            }
            let cost = self.rows[i].as_ref().unwrap().terms.len() + 1;
            if self.remaining < cost || self.links.len() > 200_000 || self.updates.len() > 100_000 {
                return Ok(Progress::Fallback);
            }
            self.remaining -= cost;
            work.charge(cost)?;
            match self.propagate(i) {
                Some(Progress::Stable) => {}
                result => return Ok(result.unwrap_or(Progress::Fallback)),
            }
        }
        Ok(Progress::Stable)
    }

    pub(super) fn point(&self, work: &mut Work<'_>) -> Result<Option<Vec<Number>>, Unknown> {
        let values: Vec<_> = (0..self.lower.len())
            .step_by(2)
            .map(|s| {
                let x = self
                    .bound(s)
                    .map_or_else(|| -i128::from(self.bound(s + 1).unwrap_or(0)), i128::from);
                Number::integer(x)
            })
            .collect();
        for l in &self.trail {
            let Some(row) = &self.rows[l.0 as usize] else {
                continue;
            };
            work.charge(row.terms.len())?;
            let mut sum = 0i128;
            for &(s, c) in &row.terms {
                let v = values[s / 2].num;
                let Some(next) = sum.checked_add(i128::from(c) * if s & 1 == 0 { v } else { -v })
                else {
                    return Ok(None);
                };
                sum = next;
            }
            if sum > i128::from(row.rhs) {
                return Ok(None);
            }
        }
        Ok(Some(values))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Context, Width, testutil::Rng};

    #[test]
    fn integer_propagation_and_explanations_survive_backjumps() {
        let mut r = Rng(17491);
        let mut work = Work {
            conflicts: 0,
            propagations: 0,
            limit: u64::MAX,
            deadline: None,
        };
        let expr = Context::new().one(Width::W1).unwrap();
        let mut implications = 0;
        let mut conflicts = 0;
        for _ in 0..128 {
            let mut rows = Vec::new();
            for j in 0..32 {
                let mut terms = Vec::new();
                for i in 1..=3 {
                    if j < 9 && i != 1 + j % 3 {
                        continue;
                    }
                    let c = r.below(7) as i128 - 3;
                    if c != 0 {
                        terms.push((i, Number::integer(c)));
                    }
                }
                if terms.is_empty() {
                    terms.push((1, Number::ONE));
                }
                rows.push(Atom {
                    row: terms.into(),
                    lower: r.below(2) != 0,
                    strict: false,
                    bound: Number::integer(r.below(11) as i128 - 5),
                });
            }
            let active: Vec<_> = rows.iter().map(|a| (a, expr)).collect();
            let atoms: Vec<_> = (0..64).map(|i| Some((i / 2, i % 2 == 1))).collect();
            let mut domains = Domains::compile(&atoms, &active, 8, &mut work)
                .unwrap()
                .unwrap();
            // The truth table encodes every assignment in [-2,2]^3.
            let all = (1u128 << 125) - 1;
            let mut models = [0u128; 64];
            for index in 0..125 {
                let mut values = [Number::ZERO; 4];
                let mut code = index;
                for x in &mut values[1..] {
                    *x = Number::integer((code % 5) as i128 - 2);
                    code /= 5;
                }
                for (i, a) in rows.iter().enumerate() {
                    models[2 * i + usize::from(!a.holds(&values).unwrap())] |= 1u128 << index;
                }
            }
            let mut trail = Vec::new();
            for _ in 0..64 {
                let keep = r.below(trail.len() as u64 + 1) as usize;
                trail.truncate(keep);
                for _ in 0..r.below(6) + 1 {
                    let lit = Lit(r.below(64) as u32);
                    if !trail.contains(&lit) && !trail.contains(&!lit) {
                        trail.push(lit);
                    }
                }
                let progress = domains.check(&trail, keep, &mut work).unwrap();
                if let Progress::Lemma(lemma) = progress {
                    assert!(lemma[1..].iter().all(|l| trail.contains(&!*l)));
                    assert!(!trail.contains(&lemma[0]));
                    assert_eq!(
                        lemma.iter().fold(0, |mask, l| mask | models[l.0 as usize]),
                        all
                    );
                    if trail.contains(&!lemma[0]) {
                        conflicts += 1;
                    } else {
                        implications += 1;
                    }
                }
                // Check the actual bounds too, independent of whether SAT
                // has yet consumed all pending implications.
                let mut allowed = trail
                    .iter()
                    .fold(all, |mask, l| mask & models[l.0 as usize]);
                while allowed != 0 {
                    let mut code = allowed.trailing_zeros();
                    allowed &= allowed - 1;
                    for v in 1..=3 {
                        let x = i64::from(code % 5) - 2;
                        code /= 5;
                        assert!(domains.bound(2 * v).is_none_or(|b| b <= x));
                        assert!(domains.bound(2 * v + 1).is_none_or(|b| b <= -x));
                    }
                }
            }
        }
        assert!(implications > 1000 && conflicts > 100);
    }
}
