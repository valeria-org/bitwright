//! Refute small polynomial inequalities over nonnegative coordinates.
//! If x >= m, write x = m + s, where s >= 0. Derive such an order
//! directly or from x^k >= m^k for positive k. Every substitution
//! uses a fresh slack, so it remains valid even when orders overlap.

use super::super::sqrt;
use super::{Atom, Factors, Number, Range, Unknown, Work};
use std::collections::BTreeMap;

const COLUMNS: usize = 32;
const TERMS: usize = 20;
const CAP: usize = 8192;
// A key contains a sorted list of column indices, with repetition
// denoting powers. The last two indices are reserved for fresh slacks.
type Key = Vec<u8>;

#[derive(Default)]
struct Polynomial(BTreeMap<Key, Number>);

struct Order {
    variable: u8,
    factor: Number,
    product: Key,
    strict: bool,
}

impl Polynomial {
    fn add(&mut self, mut term: Key, a: Number, room: &mut usize) -> Option<()> {
        if term.len() > 8 {
            return None;
        }
        *room = room.checked_sub(1 + term.len())?;
        if a.num == 0 {
            return Some(());
        }
        term.sort_unstable();
        let c = self
            .0
            .get(&term)
            .copied()
            .unwrap_or_default()
            .plus(a)
            .ok()?;
        if c.num == 0 {
            self.0.remove(&term);
        } else {
            self.0.insert(term, c);
        }
        (self.0.len() <= TERMS).then_some(())
    }

    fn affine(
        row: &[(u32, Number)],
        offset: Number,
        columns: &[Option<Self>],
        room: &mut usize,
    ) -> Option<Self> {
        if row.len() > TERMS {
            return None;
        }
        *room = room.checked_sub(row.len())?;
        let mut p = Self::default();
        p.add(Vec::new(), offset, room)?;
        for &(i, k) in row {
            for (term, &c) in &columns.get(i as usize)?.as_ref()?.0 {
                p.add(term.clone(), k.times(c).ok()?, room)?;
            }
        }
        Some(p)
    }

    fn multiply((x, y): &Factors, columns: &[Option<Self>], room: &mut usize) -> Option<Self> {
        let x = Self::affine(&x.row, x.offset, columns, room)?;
        let y = Self::affine(&y.row, y.offset, columns, room)?;
        let mut p = Self::default();
        for (t, &a) in &x.0 {
            for (u, &b) in &y.0 {
                p.add([&t[..], &u[..]].concat(), a.times(b).ok()?, room)?;
            }
        }
        Some(p)
    }

    // Normalize the asserted side to p >= 0 or p > 0.
    fn asserted(a: &Atom, columns: &[Option<Self>], room: &mut usize) -> Option<Self> {
        let mut p = Self::affine(&a.row, a.bound.negate().ok()?, columns, room)?;
        if !a.lower {
            for c in p.0.values_mut() {
                *c = c.negate().ok()?;
            }
        }
        Some(p)
    }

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
            p = Some(Polynomial(BTreeMap::from([(vec![i as u8], s)])));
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
