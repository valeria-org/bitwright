//! Eliminate a real coordinate shared by two inequalities. Coefficients
//! can themselves be polynomials, provided their signs are known on the
//! entire branch. All calculations here are exact.

use super::{ANY, Key, NEG, Number, POS, Polynomial, Row, ZERO, flip, quotient};

fn lead(p: &Polynomial) -> Option<(&Key, Number)> {
    // Graded lexicographic order on sorted monomials is preserved by
    // multiplication. Every successful cancellation drops the leading key.
    p.0.iter()
        .max_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(b.0)))
        .map(|(k, &v)| (k, v))
}

fn divide(p: &Polynomial, d: &Polynomial, room: &mut usize) -> Option<Polynomial> {
    *room = room.checked_sub(d.cost() + p.cost())?;
    let (m, c) = lead(d)?;
    if m.is_empty() || lead(p)?.0.len() <= m.len() {
        return None;
    }
    let mut rest = p.clone();
    let mut q = Polynomial::default();
    for _ in 0..24 {
        *room = room.checked_sub(rest.cost() + d.cost())?;
        let (k, v) = lead(&rest)?;
        let key = quotient(k, m)?;
        let a = v.divide(c).ok()?;
        q.add(key.clone(), a, room)?;
        let sub = a.negate().ok()?;
        for (t, &b) in &d.0 {
            rest.add([&key[..], &t[..]].concat(), sub.times(b).ok()?, room)?;
        }
        if rest.0.is_empty() {
            return Some(q);
        }
    }
    None
}

fn scale(p: &Polynomial, q: &Polynomial) -> Option<Number> {
    if p.0.len() != q.0.len() {
        return None;
    }
    let (k, &a) = p.0.first_key_value()?;
    let c = a.divide(*q.0.get(k)?).ok()?;
    for (m, &v) in &p.0 {
        if q.0.get(m)?.times(c).ok()? != v {
            return None;
        }
    }
    Some(c)
}

fn direct(p: &Polynomial, signs: &[u8], rows: &[Row], room: &mut usize) -> Option<u8> {
    *room = room.checked_sub(p.cost() + rows.len())?;
    let mut mask = p.signs(signs);
    for r in rows {
        if mask.is_power_of_two() {
            break;
        }
        if r.p.0.len() != p.0.len() {
            continue;
        }
        *room = room.checked_sub(p.cost())?;
        if let Some(c) = scale(p, &r.p) {
            let allowed = if r.equal {
                ZERO
            } else if r.strict {
                POS
            } else {
                POS | ZERO
            };
            mask &= flip(allowed, c.num < 0);
        }
    }
    Some(mask)
}

fn negate(p: &mut Polynomial) -> Option<()> {
    for v in p.0.values_mut() {
        *v = v.negate().ok()?;
    }
    Some(())
}

// A factor is nonnegative on the branch. A strict inequality
// containing it excludes zero even without an independent lower bound.
struct Factor {
    p: Polynomial,
    strict: bool,
}

fn reduce(p: &mut Polynomial, strict: bool, factors: &[Factor], room: &mut usize) -> Option<bool> {
    let mut changed = false;
    for f in factors {
        if !strict && !f.strict {
            continue;
        }
        while let Some(q) = divide(p, &f.p, room) {
            *p = q;
            changed = true;
            if p.0.len() < 2 {
                return Some(true);
            }
        }
    }
    Some(changed)
}

fn linear(p: &Polynomial, x: u8, room: &mut usize) -> Option<(Polynomial, Polynomial)> {
    let (mut a, mut b) = (Polynomial::default(), Polynomial::default());
    for (m, &c) in &p.0 {
        if let Ok(i) = m.binary_search(&x) {
            let mut k = m.clone();
            k.remove(i);
            if k.contains(&x) {
                return None;
            }
            a.add(k, c, room)?;
        } else {
            b.add(m.clone(), c, room)?;
        }
    }
    (!a.0.is_empty()).then_some((a, b))
}

fn cross(
    a: &Polynomial,
    b: &Polynomial,
    c: &Polynomial,
    d: &Polynomial,
    room: &mut usize,
) -> Option<Polynomial> {
    let mut p = Polynomial::default();
    for (x, y, minus) in [(a, d, false), (c, b, true)] {
        for (s, &u) in &x.0 {
            let k = if minus { u.negate().ok()? } else { u };
            for (t, &v) in &y.0 {
                p.add([&s[..], &t[..]].concat(), k.times(v).ok()?, room)?;
            }
        }
    }
    Some(p)
}

fn weighted(
    b: &Polynomial,
    d: &Polynomial,
    f: &Polynomial,
    room: &mut usize,
) -> Option<Polynomial> {
    *room = room.checked_sub(d.cost())?;
    let mut p = d.clone();
    for (s, &u) in &f.0 {
        for (t, &v) in &b.0 {
            p.add([&s[..], &t[..]].concat(), u.times(v).ok()?, room)?;
        }
    }
    Some(p)
}

fn coefficient(
    a: &Polynomial,
    signs: &[u8],
    rows: &[Row],
    factors: &[Factor],
    room: &mut usize,
) -> Option<u8> {
    let mut sign = direct(a, signs, rows, room)?;
    if sign & (POS | NEG) == (POS | NEG) && a.0.len() > 1 {
        let mut part = a.clone();
        if reduce(&mut part, false, factors, room)? {
            sign &= direct(&part, signs, rows, room)?;
        }
    }
    Some(sign)
}

pub(super) fn project(
    input: &[Row],
    n: usize,
    columns: &[Option<Polynomial>],
    products: &[(usize, &super::Factors)],
    room: &mut usize,
    expired: &impl Fn() -> bool,
) -> Option<Vec<Row>> {
    if input.len() > 32 || n > 12 {
        return None;
    }
    *room = room.checked_sub(input.iter().map(|r| r.p.cost()).sum())?;
    let mut rows = input.to_vec();
    let mut signs = vec![ANY; n];
    for _ in 0..3 {
        if expired() {
            return None;
        }
        let old = signs.clone();
        for r in &mut rows {
            if r.propagate(&mut signs, room)? {
                return Some(vec![Row {
                    p: Polynomial::default(),
                    strict: true,
                    equal: false,
                }]);
            }
        }
        if signs == old {
            break;
        }
    }
    let mut candidates = Vec::new();
    for &(_, (a, b)) in products {
        for f in [a, b] {
            if f.row.len() <= 6
                && let Some(p) = Polynomial::affine(&f.row, f.offset, columns, room)
                && (2..=6).contains(&p.0.len())
            {
                candidates.push(p)
            }
        }
        if candidates.len() >= 64 {
            break;
        }
    }
    let mut factors: Vec<Factor> = Vec::new();
    for p in candidates.iter().chain(input.iter().map(|r| &r.p)) {
        if factors.len() == 24 {
            break;
        }
        if !(2..=6).contains(&p.0.len()) {
            continue;
        }
        *room = room.checked_sub(p.cost() * (1 + factors.len()))?;
        if factors.iter().any(|f| scale(p, &f.p).is_some()) {
            continue;
        }
        let mask = direct(p, &signs, input, room)?;
        if mask & (POS | NEG) != POS && mask & (POS | NEG) != NEG {
            continue;
        }
        let mut p = p.clone();
        if mask & NEG != 0 {
            negate(&mut p)?;
        }
        factors.push(Factor {
            p,
            strict: mask & ZERO == 0,
        });
    }
    let mut changed = false;
    for r in &mut rows {
        if expired() {
            return None;
        }
        if r.p.0.len() >= 2 {
            changed |= reduce(&mut r.p, r.strict, &factors, room)?;
        }
    }
    // a*x+b >= 0 and c*x+d >= 0, with a >= 0 and c <= 0, entail
    // a*d - c*b >= 0. Only a strictly positive multiplier can carry a
    // strict inequality into the conclusion. No division by a or c.
    let mut extra = Vec::new();
    for x in 0..n as u8 {
        if expired() {
            return None;
        }
        let mut bounds = Vec::new();
        for r in &rows {
            let Some((a, b)) = linear(&r.p, x, room) else {
                continue;
            };
            let sign = coefficient(&a, &signs, input, &factors, room)?;
            bounds.push((a, b, r.strict, sign));
        }
        for (i, (a, b, lower, s)) in bounds.iter().enumerate() {
            if expired() {
                return None;
            }
            for (j, (c, d, upper, t)) in bounds.iter().enumerate() {
                if i == j
                    || (a.0.contains_key(&[][..])
                        && c.0.contains_key(&[][..])
                        && a.0.len() == 1
                        && c.0.len() == 1)
                {
                    continue;
                }
                let (mut p, strict) = if let Some(mut f) = divide(c, a, room) {
                    // For c = -f*a it suffices to show f >= 0. No sign
                    // information is needed for either a or c separately.
                    negate(&mut f)?;
                    let sign = coefficient(&f, &signs, input, &factors, room)?;
                    if sign & NEG != 0 {
                        continue;
                    }
                    let Some(p) = weighted(b, d, &f, room) else {
                        continue;
                    };
                    (p, *upper || (*lower && sign == POS))
                } else if s & (POS | NEG) == POS && t & (POS | NEG) == NEG {
                    let Some(p) = cross(a, b, c, d, room) else {
                        continue;
                    };
                    (p, (*lower && t & ZERO == 0) || (*upper && s & ZERO == 0))
                } else {
                    continue;
                };
                if p.0.is_empty() && !strict {
                    continue;
                }
                if p.0.len() >= 2 {
                    reduce(&mut p, strict, &factors, room)?;
                }
                extra.push(Row {
                    p,
                    strict,
                    equal: false,
                });
                if extra.len() == 12 {
                    break;
                }
            }
            if extra.len() == 12 {
                break;
            }
        }
        if extra.len() == 12 {
            break;
        }
    }
    if !changed && extra.is_empty() {
        return None;
    }
    rows.extend(extra);
    Some(rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn poly(terms: &[(i128, &[u8])]) -> Polynomial {
        let mut p = Polynomial::default();
        for &(c, k) in terms {
            p.add(k.to_vec(), Number::integer(c), &mut 20_000).unwrap();
        }
        p
    }

    fn accepts(row: &Row, point: [i128; 3]) -> bool {
        let mut v = Number::ZERO;
        for (m, &c) in &row.p.0 {
            let term = m.iter().fold(c, |a, &x| {
                a.times(Number::integer(point[usize::from(x)])).unwrap()
            });
            v = v.plus(term).unwrap();
        }
        if row.equal {
            v.num == 0
        } else if row.strict {
            v.num > 0
        } else {
            v.num >= 0
        }
    }

    #[test]
    fn exact_polynomial_quotient_requires_zero_remainder() {
        let f = poly(&[(2, &[0]), (-1, &[1])]);
        let mut p = poly(&[(4, &[0, 0]), (-1, &[1, 1])]);
        let q = divide(&p, &f, &mut 10_000).unwrap();
        assert_eq!(q.0, poly(&[(2, &[0]), (1, &[1])]).0);
        p.add(Vec::new(), Number::ONE, &mut 4).unwrap();
        assert!(divide(&p, &f, &mut 10_000).is_none());
        assert!(divide(&p, &f, &mut 0).is_none());
    }

    #[test]
    fn zero_multipliers_and_variable_coefficients_preserve_every_solution() {
        // With X unrestricted the coefficient of Z may change sign.
        // f = a+Y is allowed to vanish, including on strict boundaries.
        let mut accepted = 0;
        let mut appended = 0;
        for a in -1..=1 {
            let f = poly(&[(a, &[]), (1, &[1])]);
            for offset in -1..=1 {
                for b in -1..=1 {
                    for d in -1..=1 {
                        for mode in 0..16 {
                            let mut rows = vec![
                                Row {
                                    p: f.clone(),
                                    strict: mode & 1 != 0,
                                    equal: false,
                                },
                                Row {
                                    p: poly(&[(1, &[0, 2]), (offset, &[2]), (b, &[])]),
                                    strict: mode & 2 != 0,
                                    equal: false,
                                },
                                Row {
                                    p: poly(&[
                                        (-1, &[0, 1, 2]),
                                        (-a, &[0, 2]),
                                        (-offset, &[1, 2]),
                                        (-a * offset, &[2]),
                                        (d, &[]),
                                    ]),
                                    strict: mode & 4 != 0,
                                    equal: false,
                                },
                            ];
                            if mode & 8 != 0 {
                                rows.swap(1, 2);
                            }
                            let Some(out) = project(&rows, 3, &[], &[], &mut 100_000, &|| false)
                            else {
                                continue;
                            };
                            if out.len() > 3 {
                                appended += 1;
                            }
                            for x in -2..=2 {
                                for y in -2..=2 {
                                    for z in -2..=2 {
                                        let point = [x, y, z];
                                        if rows.iter().all(|r| accepts(r, point)) {
                                            accepted += 1;
                                            assert!(
                                                out.iter().all(|r| accepts(r, point)),
                                                "{a} {offset} {b} {d} {mode} at {point:?}"
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(appended > 100 && accepted > 500);
    }

    #[test]
    fn a_weak_inequality_allows_a_vanishing_factor() {
        let factor = Factor {
            p: poly(&[(1, &[]), (-1, &[0])]),
            strict: false,
        };
        let p = poly(&[(1, &[1]), (-1, &[0, 1])]);
        let mut weak = p.clone();
        let factors = [factor];
        assert!(!reduce(&mut weak, false, &factors, &mut 500).unwrap());
        assert_eq!(weak.0, p.0);
        assert!(reduce(&mut weak, true, &factors, &mut 500).unwrap());
        assert_eq!(weak.0, poly(&[(1, &[1])]).0);
    }
}
