//! Pair an independent quadratic with a cubic or quintic. Each
//! proposed assignment still needs the ordinary full model replay.
use super::super::{Field, Poly, Scalar, active};
use super::{Number, Open, Outcome, Root, Sat, Search, Source, Trials, Unknown, Value, Work};

fn quadratic(q: &[Number]) -> Option<(Number, Number)> {
    let &[c, b, a] = q else { return None };
    let center = b.negate().ok()?.divide(a.plus(a).ok()?).ok()?;
    let d = center
        .times(center)
        .ok()?
        .plus(c.negate().ok()?.divide(a).ok()?)
        .ok()?;
    (d.num > 0).then_some((center, d))
}

/// Retain a bounded set of univariate proposals already produced by
/// the root search. Guarded equations and factors can suggest points
/// but never constrain a different Boolean branch.
#[derive(Default)]
pub(super) struct Proposals {
    squares: Vec<(usize, Number, Number)>,
    odd: Vec<(usize, Vec<Number>)>,
}

impl Proposals {
    pub(super) fn record(&mut self, x: usize, p: &[Number]) {
        if self.squares.len() < 8
            && let Some((h, d)) = quadratic(p)
            && !self.squares.contains(&(x, h, d))
        {
            self.squares.push((x, h, d));
        } else if self.odd.len() < 8
            && matches!(p.len(), 4 | 6)
            && !self.odd.iter().any(|(y, q)| *y == x && q == p)
        {
            self.odd.push((x, p.to_vec()));
        }
    }
}

// If an odd-degree source is a pure power and the other source
// is a square, some mandatory equations have fully rational values
// before constructing the extension. A nonzero residual discards
// only this proposed pair. Overflow or another coordinate defers to
// the ordinary search and exact model replay.
fn incompatible(
    row: &super::Sparse<32, 20>,
    odd: (usize, &[Number]),
    square: (usize, Number),
    room: &mut usize,
) -> Option<bool> {
    let (x, p) = odd;
    let (y, d) = square;
    let degree = p.len() - 1;
    *room = room.checked_sub(1 + p.len())?;
    if p[1..degree].iter().any(|c| c.num != 0) {
        return None;
    }
    let b = p[0].negate().ok()?.divide(p[degree]).ok()?;
    let mut total = Number::ZERO;
    for (m, &c) in &row.0 {
        *room = room.checked_sub(1 + m.len())?;
        let mut v = c;
        for vars in m.chunk_by(|x, y| x == y) {
            let j = usize::from(vars[0]);
            let (n, factor) = if j == x {
                (degree, b)
            } else if j == y {
                (2, d)
            } else {
                return None;
            };
            if !vars.len().is_multiple_of(n) {
                return None;
            }
            for _ in 0..vars.len() / n {
                v = v.times(factor).ok()?;
            }
        }
        total = total.plus(v).ok()?;
    }
    Some(total.num != 0)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Basis {
    Product,
    Balanced,
    Separate,
}

impl Search<'_> {
    pub(super) fn mixed_points(
        &mut self,
        proposals: Proposals,
        rows: &[Source],
        base: &[Option<Value>],
        budget: &mut Trials,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        let Proposals { mut squares, odd } = proposals;
        if odd.is_empty() || budget.remaining == 0 {
            return Ok(Open);
        }
        // A cubic can have a rational root beside an irreducible
        // quadratic. Only seek that quadratic for a distinct companion.
        for (x, q) in &odd {
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            if q.len() == 4 && squares.len() < 8 && odd.iter().any(|(y, _)| y != x) {
                for f in Root::factors(q, &mut budget.room) {
                    if let Some((h, d)) = quadratic(&f)
                        && !squares.contains(&(*x, h, d))
                    {
                        squares.push((*x, h, d));
                    }
                }
            }
        }
        // Allow a product of two coordinates raised to the full degree
        // of a quintic paired with a quadratic. Leave the regular search
        // and its smaller sparse expansion unchanged.
        let mut filter_room = (budget.room / 16).min(32_768);
        let before = filter_room;
        let filters = if odd.len() * squares.len() >= 8
            && !self.facts.equations.is_empty()
            && odd.iter().any(|(x, q)| {
                q[1..q.len() - 1].iter().all(|c| c.num == 0)
                    && squares.iter().any(|(y, h, _)| x != y && *h == Number::ZERO)
            }) {
            self.rows::<20>(base.len(), &mut filter_room)
        } else {
            Vec::new()
        };
        budget.room -= before - filter_room;

        // Try every original product basis before any scaled basis.
        // Opposite magnitudes can cancel in the original product and
        // leave more room for subsequent model evaluations. In each
        // pass try one partner per source before the other pairings.
        // A second representation is useful only when neither product
        // generator fits, or some point could not be evaluated exactly.
        // Leave the original model order and the trial limits intact.
        let mut retry = vec![false; odd.len() * squares.len()];
        for basis in [Basis::Product, Basis::Balanced, Basis::Separate] {
            if basis == Basis::Separate && !retry.contains(&true) {
                break;
            }
            for offset in 0..squares.len() {
                for (i, (x, p)) in odd.iter().enumerate() {
                    let x = *x;
                    let (y, h, d) = squares[(i + offset) % squares.len()];
                    let slot = odd.len() * offset + i;
                    if x == y || (basis == Basis::Separate && !retry[slot]) {
                        continue;
                    }
                    if work.expired() {
                        return Err(Unknown::Deadline);
                    }
                    if budget.remaining == 0 || budget.room < 4096 {
                        return Ok(Open);
                    }
                    filter_room = filter_room.min(budget.room);
                    if h == Number::ZERO && filter_room >= 128 {
                        let before = filter_room;
                        let reject = filters.iter().any(|row| {
                            incompatible(row, (x, p), (y, d), &mut filter_room) == Some(true)
                        });
                        budget.room -= before - filter_room;
                        if reject {
                            continue;
                        }
                    }

                    let points = match basis {
                        Basis::Separate => {
                            Root::with_radical(p, d, &mut budget.room, || work.expired())
                        }
                        _ => Root::with_square(
                            p,
                            d,
                            basis == Basis::Balanced,
                            &mut budget.room,
                            || work.expired(),
                        ),
                    };
                    let Some(points) = points else {
                        if basis == Basis::Product {
                            retry[slot] = true;
                        }
                        continue;
                    };
                    budget.incomplete_replay = false;
                    for (field, b, s) in points {
                        let Ok(r) = Value::rational(h).add_scaled(Number::ONE, s) else {
                            continue;
                        };
                        let mut point = base.to_vec();
                        point[x] = Some(b);
                        point[y] = Some(r);
                        if let Sat(model) = self.complete(&field, point, rows, budget, work)? {
                            return Ok(Sat(model));
                        }
                    }
                    retry[slot] = budget.incomplete_replay;
                }
            }
        }
        // A reducible source cannot define an odd field, but an ordinary
        // quadratic value from it may share the other coordinate's field.
        if squares.is_empty() || self.axes.iter().filter(|&&i| base[i].is_none()).count() != 2 {
            return Ok(Open);
        }
        for (x, p) in odd {
            if p[2] == Number::ZERO && p.get(4).is_none_or(|a| *a == Number::ZERO) {
                continue;
            }
            if budget.remaining == 0 || budget.room < 256 {
                break;
            }
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            budget.room -= 256;
            for u in square_factors(x, &p) {
                for &q in &squares {
                    if budget.remaining == 0 || budget.room < 128 {
                        return Ok(Open);
                    }
                    if x != q.0
                        && let Sat(m) = self.common_pair((x, u), q, base, budget, work)?
                    {
                        return Ok(Sat(m));
                    }
                }
            }
        }
        Ok(Open)
    }

    fn common_pair(
        &mut self,
        (x, u): (usize, Number),
        (y, h, d): (usize, Number, Number),
        base: &[Option<Value>],
        budget: &mut Trials,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        budget.room -= 128;
        let basis = Field::new(u).or_else(|| Field::new(d));
        let field = active(basis);
        let (Some(a), Some(b)) = (field.root(u), field.root(d)) else {
            return Ok(Open);
        };
        let mut point: Vec<_> = base
            .iter()
            .map(|v| v.and_then(Value::as_rational).map(Scalar::rational))
            .collect();
        for i in [Number::ONE, Number::MINUS_ONE] {
            let Ok(r) = Scalar::ZERO.add_scaled(i, a) else {
                continue;
            };
            point[x] = Some(r);
            for j in [Number::ONE, Number::MINUS_ONE] {
                let Ok(s) = Scalar::rational(h).add_scaled(j, b) else {
                    continue;
                };
                if budget.remaining == 0 || budget.room < self.cost {
                    return Ok(Open);
                }
                point[y] = Some(s);
                budget.remaining -= 1;
                budget.room -= self.cost;
                budget.charge(work)?;
                if let Sat(m) = self.validate(&point, basis, work)? {
                    return Ok(Sat(m));
                }
            }
        }
        Ok(Open)
    }
}

// Write p(x) = E(x²) + x O(x²). Both polynomials have degree at most
// two. Each common positive rational root u suggests x = ±sqrt(u).
// This is only a source of witnesses, including for repeated factors.
fn square_factors(x: usize, p: &[Number]) -> Vec<Number> {
    let even = Poly {
        variable: Some(x),
        coeff: [p[0], p[2], p.get(4).copied().unwrap_or(Number::ZERO)].map(Scalar::rational),
    };
    let Some((_, roots)) = even.roots(None) else {
        return Vec::new();
    };
    roots
        .into_iter()
        .filter_map(|u| {
            if u.b != Number::ZERO || u.a.num <= 0 {
                return None;
            }
            let odd = p[1..]
                .iter()
                .step_by(2)
                .rev()
                .try_fold(Number::ZERO, |c, &k| c.times(u.a)?.plus(k))
                .ok()?;
            (odd == Number::ZERO).then_some(u.a)
        })
        .collect()
}
