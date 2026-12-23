//! A polynomial contradiction can follow from a linear combination of
//! products of the hypotheses. Give each distinct monomial a free real
//! column, so an infeasible relaxation rules out the original system.
//! A feasible relaxation has no bearing on the original problem.

use super::{ANY, Key, NEG, Number, POS, Polynomial, Row, Work, ZERO, product};
use crate::smtlib::import::arithmetic::{Atom, Deadline, linear};
use std::collections::{BTreeMap, HashSet};

const MAX_COLUMNS: usize = 1024;
const MAX_ATOMS: usize = 2048;
const MAX_AXES: usize = 8;
const MAX_DEGREE: usize = 12;

#[derive(Default)]
struct System {
    columns: BTreeMap<Key, u32>,
    atoms: Vec<Atom>,
    seen: HashSet<Atom>,
    closed: bool,
}

impl System {
    fn push(&mut self, atom: Atom) -> Option<()> {
        if !self.seen.insert(atom.clone()) {
            return Some(());
        }
        if self.atoms.len() >= MAX_ATOMS {
            return None;
        }
        self.atoms.push(atom);
        Some(())
    }

    fn include(
        &mut self,
        p: &Polynomial,
        lower: bool,
        strict: bool,
        equal: bool,
        room: &mut usize,
    ) -> Option<()> {
        *room = room.checked_sub(p.cost() + 1)?;
        // In the first round, add only consequences over monomials
        // already in the input. This avoids most pivot work on new columns.
        if self.closed
            && p.0
                .keys()
                .any(|k| !k.is_empty() && !self.columns.contains_key(k))
        {
            return Some(());
        }
        let mut row = Vec::new();
        let mut bound = Number::ZERO;
        for (m, &c) in &p.0 {
            if m.is_empty() {
                bound = c.negate().ok()?;
            } else {
                let next = self.columns.len() as u32;
                let column = if let Some(&v) = self.columns.get(m) {
                    v
                } else {
                    if self.columns.len() >= MAX_COLUMNS {
                        return None;
                    }
                    self.columns.insert(m.clone(), next);
                    next
                };
                row.push((column, c));
            }
        }
        row.sort_unstable_by_key(|&(j, _)| j);
        let a = Atom {
            row: row.into(),
            bound,
            lower,
            strict,
        };
        if equal {
            self.push(Atom {
                lower: !lower,
                ..a.clone()
            })?;
        }
        self.push(a)
    }

    // Every existing triple (m*x², m*x*y, m*y²) gives a pair of
    // inequalities ±2mxy <= m(x²+y²) when m is nonnegative. Reverse
    // the comparison when m is nonpositive. This needs no new columns.
    fn squares(&mut self, signs: &[u8], room: &mut usize) -> Option<()> {
        for (k, &i) in &self.columns {
            if k.len() < 2 {
                continue;
            }
            for a in 0..k.len() - 1 {
                if a > 0 && k[a - 1] == k[a] {
                    continue;
                }
                for b in a + 1..k.len() {
                    *room = room.checked_sub(k.len() + 1)?;
                    if k[b - 1] == k[b] {
                        continue;
                    }
                    let mut m = k.clone();
                    m.remove(b);
                    m.remove(a);
                    let sign = product(&m, signs);
                    if sign & POS != 0 && sign & NEG != 0 {
                        continue;
                    }
                    let diag = |x: u8| {
                        let mut key = m.clone();
                        key.extend([x, x]);
                        key.sort_unstable();
                        self.columns.get(&key).copied()
                    };
                    let (Some(left), Some(right)) = (diag(k[a]), diag(k[b])) else {
                        continue;
                    };
                    for c in [-2, 2] {
                        let mut row = [
                            (i, Number::integer(c)),
                            (left, Number::ONE),
                            (right, Number::ONE),
                        ];
                        row.sort_unstable_by_key(|&(j, _)| j);
                        if self.atoms.len() >= MAX_ATOMS {
                            return Some(());
                        }
                        self.atoms.push(Atom {
                            row: row.into(),
                            bound: Number::ZERO,
                            lower: sign & NEG == 0,
                            strict: false,
                        });
                    }
                }
            }
        }
        Some(())
    }

    fn excludes(
        mut self,
        signs: &[u8],
        room: &mut usize,
        deadline: Option<Deadline<'_>>,
    ) -> Option<bool> {
        for (k, &i) in &self.columns {
            *room = room.checked_sub(k.len() + 1)?;
            let s = product(k, signs);
            if s & POS != 0 && s & NEG != 0 {
                continue;
            }
            let atom = Atom {
                row: [(i, Number::ONE)].into(),
                bound: Number::ZERO,
                lower: s & NEG == 0,
                strict: s & ZERO == 0,
            };
            if self.atoms.len() + 1 + usize::from(s == ZERO) > MAX_ATOMS {
                return None;
            }
            if s == ZERO {
                self.atoms.push(Atom {
                    lower: false,
                    ..atom.clone()
                });
            }
            self.atoms.push(atom);
        }
        self.squares(signs, room)?;
        let mut work = Work::new(*room as u64, deadline);
        let result = linear::inconsistent(self.columns.len(), &self.atoms, &mut work);
        *room = room.saturating_sub(work.propagations as usize);
        result
    }
}

fn degree(p: &Polynomial) -> usize {
    p.0.keys().map(Vec::len).max().unwrap_or(0)
}

fn multiply(a: &Polynomial, b: &Polynomial, room: &mut usize) -> Option<Polynomial> {
    let mut h = Polynomial::default();
    for (x, &k) in &a.0 {
        for (y, &v) in &b.0 {
            h.add([&x[..], &y[..]].concat(), k.times(v).ok()?, room)?;
        }
    }
    Some(h)
}

fn products(
    rows: &[Row],
    signs: &[u8],
    active: &[u8],
    d: usize,
    closed: bool,
    room: &mut usize,
    deadline: Option<Deadline<'_>>,
) -> Option<bool> {
    let mut s = System::default();
    for r in rows {
        s.include(&r.p, true, r.strict, r.equal, room)?;
    }
    s.closed = closed;
    // Enumerate ordered products so each monomial occurs once.
    // These include factors of either sign and factors containing zero.
    let mut factors = vec![Vec::<u8>::new()];
    let mut start = 0;
    for _ in 0..(d - 1).min(3) {
        let n = factors.len();
        for j in start..n {
            for &x in active {
                if factors[j].last().is_some_and(|&prev| x < prev) {
                    continue;
                }
                *room = room.checked_sub(1 + factors[j].len())?;
                let mut k = factors[j].clone();
                k.push(x);
                factors.push(k);
            }
        }
        start = n;
    }
    // When many coordinates are live, omit some products
    // of isolated sign bounds. All premises are still in the system.
    let sparse = |p: &Polynomial| active.len() > 4 && p.0.len() == 1 && degree(p) == 1;
    for (i, r) in rows.iter().enumerate() {
        if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
            return None;
        }
        let a = degree(&r.p);
        if a == 0 || a >= d || sparse(&r.p) {
            continue;
        }
        // An equality can be multiplied by anything. For an inequality
        // the sign of the multiplier must be known, and a multiplier
        // that could be zero cannot preserve strictness.
        for k in &factors[1..] {
            *room = room.checked_sub(k.len() + 1)?;
            if a + k.len() > d {
                continue;
            }
            let sign = product(k, signs);
            if !r.equal && sign & POS != 0 && sign & NEG != 0 {
                continue;
            }
            let mut value = Polynomial::default();
            for (m, &c) in &r.p.0 {
                value.add([&m[..], &k[..]].concat(), c, room)?;
            }
            s.include(
                &value,
                sign & NEG == 0,
                r.strict && sign & ZERO == 0,
                r.equal,
                room,
            )?;
        }
        if r.equal {
            continue;
        }
        // For nonnegative hypotheses every product is nonnegative,
        // and it is positive when all factors are strictly positive.
        for (j, t) in rows[..=i].iter().enumerate() {
            if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                return None;
            }
            *room = room.checked_sub(t.p.0.len() + 1)?;
            let b = degree(&t.p);
            if t.equal || b == 0 || a + b > d || sparse(&t.p) {
                continue;
            }
            let Some(p) = multiply(&r.p, &t.p, room) else {
                continue;
            };
            s.include(&p, true, r.strict && t.strict, false, room)?;
            if closed || a + b >= d {
                continue;
            }
            for u in &rows[..=j] {
                if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                    return None;
                }
                *room = room.checked_sub(u.p.0.len() + 1)?;
                let c = degree(&u.p);
                if u.equal || c == 0 || a + b + c > d || sparse(&u.p) {
                    continue;
                }
                let Some(v) = multiply(&p, &u.p, room) else {
                    continue;
                };
                s.include(&v, true, r.strict && t.strict && u.strict, false, room)?;
            }
        }
    }
    s.excludes(signs, room, deadline)
}

pub(super) fn refute(
    rows: &[Row],
    n: usize,
    room: &mut usize,
    deadline: Option<Deadline<'_>>,
) -> Option<bool> {
    if rows.len() > 40 || n > 48 {
        return None;
    }
    // If zero satisfies these retained rows then no product
    // consequence of them can prove a contradiction.
    if rows.iter().all(|r| {
        let n = r.p.0.get(&[][..]).copied().unwrap_or_default().num;
        if r.equal {
            n == 0
        } else if r.strict {
            n > 0
        } else {
            n >= 0
        }
    }) {
        return Some(false);
    }
    let mut active = 0u64;
    for r in rows {
        *room = room.checked_sub(r.p.cost())?;
        for &x in r.p.0.keys().flatten() {
            active |= 1u64 << x;
        }
    }
    if active.count_ones() as usize > MAX_AXES {
        return None;
    }
    let active: Vec<_> = (0..n as u8).filter(|x| (active >> x) & 1 == 1).collect();
    let mut signs = vec![ANY; n];
    for _ in 0..3 {
        let old = signs.clone();
        for r in rows {
            *room = room.checked_sub(r.p.cost())?;
            if r.clone().propagate(&mut signs, room)? {
                return Some(true);
            }
        }
        if old == signs {
            break;
        }
    }
    let d = rows.iter().map(|r| degree(&r.p)).max()?;
    if !(2..=10).contains(&d) {
        return None;
    }
    // First keep to the original support. If that fails, introduce
    // more monomials at increasing degree. Infeasibility is conclusive
    // at any level. Neither a feasible tableau nor a failed expansion
    // implies anything about satisfiability.
    for (closed, extra) in [(true, 0), (false, 0), (false, 1), (false, 2), (false, 3)] {
        let cap = (*room).min(1_000_000);
        let mut left = cap;
        if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
            return None;
        }
        let result = products(
            rows,
            &signs,
            &active,
            (d + extra).min(MAX_DEGREE),
            closed,
            &mut left,
            deadline,
        );
        *room -= cap - left;
        if result == Some(true) {
            return Some(true);
        }
        if d + extra >= MAX_DEGREE {
            break;
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(terms: &[(&[u8], i128)], strict: bool) -> Row {
        let mut p = Polynomial::default();
        for &(key, c) in terms {
            p.add(key.to_vec(), Number::integer(c), &mut 2048).unwrap();
        }
        Row {
            p,
            strict,
            equal: false,
        }
    }

    fn excludes(rows: &[Row]) -> Option<bool> {
        refute(rows, 3, &mut 1_000_000, None)
    }

    #[test]
    fn product_of_strict_bounds_needs_both_factors_positive() {
        // x > 2, y > 3 and (x - 2)(y - 3) <= 0.
        let mut rows = [
            row(&[(&[0], 1), (&[], -2)], true),
            row(&[(&[1], 1), (&[], -3)], true),
            row(&[(&[0, 1], -1), (&[0], 3), (&[1], 2), (&[], -6)], false),
        ];
        assert_eq!(excludes(&rows), Some(true));
        for j in 0..2 {
            rows[j].strict = false;
            assert_eq!(excludes(&rows), Some(false));
            rows[j].strict = true;
        }
    }

    #[test]
    fn negative_factors_reverse_the_order_and_zero_removes_strictness() {
        // z <= 0, x > 1, z(x - 1) > 0.
        let mut rows = [
            row(&[(&[2], -1)], false),
            row(&[(&[0], 1), (&[], -1)], true),
            row(&[(&[0, 2], 1), (&[2], -1)], true),
        ];
        assert_eq!(excludes(&rows), Some(true));
        rows[2].strict = false;
        assert_eq!(excludes(&rows), Some(false));
        rows[0].strict = true;
        assert_eq!(excludes(&rows), Some(true));
    }

    #[test]
    fn square_terms_use_the_sign_of_the_common_monomial() {
        for c in [-2, 2] {
            for sign in [-1, 1] {
                // -sign*z*(x +/- y)^2 > 0 contradicts sign*z >= 0.
                let mut rows = [
                    row(&[(&[2], sign)], false),
                    row(
                        &[(&[2, 0, 0], -sign), (&[2, 0, 1], c), (&[2, 1, 1], -sign)],
                        true,
                    ),
                ];
                assert_eq!(excludes(&rows), Some(true));
                rows[0] = row(&[(&[2], -sign)], true);
                assert_eq!(excludes(&rows), Some(false));
                assert_eq!(excludes(&rows[1..]), Some(false));
            }
        }
    }

    #[test]
    fn products_of_equalities_are_valid_for_sign_indefinite_factors() {
        // x = y, x*z > y*z with z unconstrained.
        let mut identical = row(&[(&[0], 1), (&[1], -1)], false);
        identical.equal = true;
        let diff = row(&[(&[0, 2], 1), (&[1, 2], -1)], true);
        let mut rows = [identical, diff];
        assert_eq!(excludes(&rows), Some(true));
        rows[0].equal = false;
        assert_eq!(excludes(&rows), Some(false));
    }

    #[test]
    fn lift_limits_and_overflow_never_prove_a_partial_product() {
        let p = row(&[(&[0], i128::MAX)], false);
        let q = row(&[(&[1], 2)], false);
        assert!(multiply(&p.p, &q.p, &mut 4096).is_none());
        let premises = [p, q, row(&[(&[0, 1], 1)], true)];
        for cap in [0, 1, 4, 8, 64, 256, 1024, 65_536] {
            let mut left = cap;
            assert_ne!(refute(&premises, 2, &mut left, None), Some(true));
            assert!(left <= cap);
        }
        assert!(refute(&premises, 49, &mut 8192, None).is_none());
        assert!(excludes(&vec![premises[2].clone(); 41]).is_none());
    }
}
