//! Refute small polynomial inequalities over nonnegative coordinates.
//! If x >= m, write x = m + s, where s >= 0. Derive such an order
//! directly or from x^k >= m^k for positive k. Every substitution
//! uses a fresh slack, so it remains valid even when orders overlap.

use super::super::sqrt;
use super::{Atom, Factors, Number, Range, Unknown, Work};
use std::collections::BTreeMap;

const COLUMNS: usize = 32;
const CAP: usize = 8192;
// Reserve the last two indices for fresh slacks.
use super::super::sparse::{Key, Sparse};
type Polynomial = Sparse<20, 8>;

struct Order {
    variable: u8,
    factor: Number,
    product: Key,
    strict: bool,
}

impl Polynomial {
    fn orders(&self, strict: bool, out: &mut Vec<Order>) -> Option<()> {
        let mut pos = self.0.iter().filter(|(_, c)| c.num > 0);
        let (term, &a) = pos.next()?;
        if pos.next().is_some() {
            return None;
        }
        let &x = term.first()?;
        if term.last() != Some(&x) {
            return None;
        }
        // Every other term is nonpositive. Dropping some of them
        // preserves the (possibly strict) lower bound.
        for (u, &b) in &self.0 {
            if b.num >= 0 || u.contains(&x) || out.len() >= 12 {
                continue;
            }
            let degree = term.len();
            if !u.len().is_multiple_of(degree)
                || u.chunks_exact(degree).any(|p| p.first() != p.last())
            {
                continue;
            }
            let mut factor = b.negate().ok()?.divide(a).ok()?;
            if degree > 1 && factor != Number::ONE {
                if !degree.is_power_of_two() {
                    continue;
                }
                let Some(root) = (0..degree.trailing_zeros()).try_fold(factor, |c, _| sqrt(c))
                else {
                    continue;
                };
                factor = root;
            }
            let product = u.iter().step_by(degree).copied().collect();
            out.push(Order {
                variable: x,
                factor,
                product,
                strict,
            });
        }
        Some(())
    }

    // Replace at most one occurrence per monomial. Any remaining
    // occurrence denotes the original, still nonnegative coordinate.
    fn apply(&self, rule: &Order, slack: u8, room: &mut usize) -> Option<Self> {
        *room = room.checked_sub(self.0.len())?;
        if !self.0.keys().any(|t| t.contains(&rule.variable)) {
            return None;
        }
        let mut p = Self::default();
        for (t, &c) in &self.0 {
            let mut u = t.clone();
            if let Some(i) = u.iter().position(|&x| x == rule.variable) {
                u[i] = slack;
                p.add(u.clone(), c, room)?;
                u.swap_remove(i);
                u.extend_from_slice(&rule.product);
                p.add(u, c.times(rule.factor).ok()?, room)?;
            } else {
                p.add(u, c, room)?;
            }
        }
        Some(p)
    }

    fn impossible(&self, strict: bool, positive: &[bool]) -> bool {
        self.0.values().all(|c| c.num < 0)
            && (strict
                || self
                    .0
                    .keys()
                    .any(|t| t.iter().all(|&i| positive[i as usize])))
    }
}

pub(super) fn refutes(
    facts: &[Atom],
    bounds: &[Range],
    rows: &[(usize, &Factors)],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if rows.len() < 2
        || bounds.len() > COLUMNS
        || facts.len() > 24
        || work.limit.saturating_sub(work.propagations) < (CAP + 128) as u64
    {
        return Ok(false);
    }
    work.charge(bounds.len() + facts.len() + rows.len())?;
    let mut positive = [false; COLUMNS + 2];
    let mut columns = Vec::with_capacity(bounds.len());
    let mut products = rows.iter().copied().peekable();
    let mut room = CAP;
    for (i, r) in bounds.iter().enumerate() {
        let before = room;
        let mut p = products
            .next_if(|&(v, _)| v == i)
            .and_then(|(_, pair)| Polynomial::multiply(pair, &columns, &mut room));
        // A variable with a known sign can be written as +/- a
        // nonnegative coordinate. This also covers unexpanded products.
        if p.is_none()
            && let Some(s) =
                r.lo.filter(|c| c.num >= 0)
                    .map(|_| Number::ONE)
                    .or_else(|| r.hi.filter(|c| c.num <= 0).map(|_| Number::MINUS_ONE))
        {
            positive[i] = r.lo.is_some_and(|c| c.num > 0) || r.hi.is_some_and(|c| c.num < 0);
            p = Some(Sparse(BTreeMap::from([(vec![i as u8], s)])));
        }
        columns.push(p);
        work.charge(before - room)?;
    }
    let mut orders = Vec::new();
    let mut tests = Vec::new();
    for a in facts {
        if a.strict
            && a.bound.num == 0
            && let &[(i, _)] = &*a.row
        {
            positive[i as usize] = true;
        }
        let before = room;
        if let Some(p) = Polynomial::asserted(a, &columns, &mut room) {
            p.orders(a.strict, &mut orders);
            tests.push((a.strict, p));
        }
        work.charge(before - room)?;
    }
    for (strict, p) in tests {
        if p.impossible(strict, &positive) {
            return Ok(true);
        }
        for r in &orders {
            if room == 0 {
                return Ok(false);
            }
            let before = room;
            let q = p.apply(r, COLUMNS as u8, &mut room);
            work.charge(before - room)?;
            let Some(q) = q else { continue };
            positive[COLUMNS] = r.strict;
            if q.impossible(strict, &positive) {
                return Ok(true);
            }
            for s in &orders {
                if room == 0 {
                    return Ok(false);
                }
                let before = room;
                let v = q.apply(s, COLUMNS as u8 + 1, &mut room);
                work.charge(before - room)?;
                positive[COLUMNS + 1] = s.strict;
                if v.is_some_and(|v| v.impossible(strict, &positive)) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}
