//! Exact sign certificates over a bounded variable x and one additional
//! symbolic real y satisfying y² = C(x). The sign test does not choose
//! either square root. If A is nonnegative and A² - C*B² is positive,
//! then A + y*B is positive for both signs of y.

use super::{Atom, Factors, Number, Polynomial, Range, Unknown, Work, multiply};

// The second coordinate is a formal variable in the power basis. Do not
// use the half-line sign test on this coordinate. Its sign is unrestricted.
const RAYS: [bool; 3] = [false, true, false];

#[derive(Clone, Copy)]
struct Square {
    column: usize,
    variable: usize,
    scale: Number,
}

impl Square {
    fn new((column, (x, y)): &(usize, &Factors)) -> Option<Self> {
        let (&[(i, a)], &[(j, b)]) = (&*x.row, &*y.row) else {
            return None;
        };
        if i != j || x.offset != Number::ZERO || y.offset != Number::ZERO {
            return None;
        }
        let scale = a.times(b).ok()?;
        (scale.num != 0).then_some(Self {
            column: *column,
            variable: i as usize,
            scale,
        })
    }

    fn interval(self, bounds: &[Range]) -> Option<(Number, Number)> {
        let mut r = bounds[self.variable];
        let p = bounds[self.column];
        let max = if self.scale.num > 0 { p.hi } else { p.lo };
        if let Some(h) = max
            .and_then(|m| m.divide(self.scale).ok())
            .and_then(|v| super::super::root(v, false))
        {
            let neg = h.negate().ok()?;
            r.lo = Some(r.lo.map_or(neg, |l| l.max(neg)));
            r.hi = Some(r.hi.map_or(h, |u| u.min(h)));
        }
        let (lo, hi) = (r.lo?, r.hi?);
        (lo < hi).then_some((lo, hi))
    }
}

fn norm(
    p: &Polynomial,
    c: &Polynomial,
    lower: bool,
    strict: bool,
    open: [bool; 2],
    room: &mut usize,
) -> Option<bool> {
    let n = p.degrees[0] + 1;
    let (a, b) = p.coefficients.split_at(n);
    if a.iter().any(|v| v.num != 0 && (v.num < 0) != lower) {
        return Some(false);
    }
    // All three polynomials use unnormalized Bernstein coefficients.
    // Elevate A² by the degree of C to align both products exactly.
    let d = c.degrees[0];
    *room = room.checked_sub(2 * n * n * (d + 1))?;
    let mut v = vec![Number::ZERO; 2 * n - 1 + d];
    for i in 0..n {
        for j in 0..n {
            let aa = a[i].times(a[j]).ok()?;
            let bb = b[i].times(b[j]).ok()?.negate().ok()?;
            let mut choose = 1;
            for (k, &t) in c.coefficients.iter().enumerate() {
                let w = &mut v[i + j + k];
                *w = w
                    .add_product(aa, Number::integer(choose as i128))
                    .ok()?
                    .add_product(bb, t)
                    .ok()?;
                choose = choose * (d - k) / (k + 1);
            }
        }
    }
    Some(
        v.iter().all(|q| q.num >= 0)
            && (strict
                || v.iter().any(|q| q.num > 0)
                    && (open[0] || v[0].num > 0)
                    && (open[1] || v.last()?.num > 0)),
    )
}

struct System<'a> {
    equations: Vec<&'a Atom>,
    facts: &'a [Atom],
    bounds: &'a [Range],
    rows: &'a [(usize, &'a Factors)],
}

impl System<'_> {
    fn check(&self, x: Square, y: Square, room: &mut usize) -> Option<bool> {
        let (lo, hi) = x.interval(self.bounds)?;
        let mut columns = vec![None; self.bounds.len()];
        columns[x.variable] = Some(Polynomial::linear(0, lo, hi));
        columns[y.variable] = Some(Polynomial::linear(1, Number::ZERO, Number::ONE));
        // Reserve y² for an equation independent of y. Every substitution
        // is an identity implied by an unconditional equality or product.
        for _ in 0..3 {
            *room = room.checked_sub(self.rows.len() + self.equations.len())?;
            let mut progress = false;
            for &(i, pair) in self.rows {
                if i != y.column && columns[i].is_none() {
                    columns[i] = multiply(pair, &columns, RAYS, room);
                    progress |= columns[i].is_some();
                }
            }
            for a in &self.equations {
                let &[u, v] = &*a.row else { continue };
                for ((i, k), (j, m)) in [(u, v), (v, u)] {
                    let i = i as usize;
                    if columns[i].is_none() && columns[j as usize].is_some() {
                        let ratio = m.negate().ok()?.divide(k).ok()?;
                        let offset = a.bound.divide(k).ok()?;
                        columns[i] =
                            Polynomial::affine(&[(j, ratio)], offset, &columns, RAYS, room);
                        progress |= columns[i].is_some();
                    }
                }
            }
            if !progress {
                break;
            }
        }
        let mut c = columns[y.column].as_ref()?.clone();
        if c.degrees[1] != 0 {
            return None;
        }
        for t in &mut c.coefficients {
            *t = t.divide(y.scale).ok()?;
        }
        let mut open = [false; 2];
        let mut tests = Vec::new();
        for a in self.facts {
            let Some(p) = Polynomial::affine(&a.row, a.bound.negate().ok()?, &columns, RAYS, room)
            else {
                continue;
            };
            match p.degrees[1] {
                0 => {
                    let violates = |v: Number| {
                        if v.num == 0 {
                            a.strict
                        } else {
                            (v.num < 0) == a.lower
                        }
                    };
                    open[0] |= violates(p.coefficients[0]);
                    open[1] |= violates(*p.coefficients.last()?);
                }
                1 => tests.push((a, p)),
                _ => {}
            }
        }
        for (a, p) in tests {
            if norm(&p, &c, a.lower, a.strict, open, room) == Some(true) {
                return Some(true);
            }
        }
        Some(false)
    }
}

pub(in super::super) fn refutes(
    facts: &[Atom],
    bounds: &[Range],
    rows: &[(usize, &Factors)],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    const CAP: usize = 16384;
    if facts.len() > 24
        || bounds.len() > 48
        || rows.len() < 2
        || work.limit.saturating_sub(work.propagations) < CAP as u64
    {
        return Ok(false);
    }
    work.charge(rows.len())?;
    let squares: Vec<_> = rows.iter().filter_map(Square::new).take(5).collect();
    if !(2..=4).contains(&squares.len()) {
        return Ok(false);
    }
    work.charge(facts.len() * facts.len())?;
    let equations: Vec<_> = facts
        .iter()
        .filter(|a| {
            a.lower
                && !a.strict
                && a.row.len() == 2
                && facts
                    .iter()
                    .any(|b| !b.lower && !b.strict && a.bound == b.bound && b.row == a.row)
        })
        .collect();
    if equations.is_empty() {
        return Ok(false);
    }
    let system = System {
        equations,
        facts,
        bounds,
        rows,
    };
    let mut room = CAP;
    for &y in &squares {
        if !system
            .equations
            .iter()
            .any(|a| a.row.iter().any(|&(i, _)| i as usize == y.column))
        {
            continue;
        }
        for &x in &squares {
            if x.variable == y.variable || room == 0 {
                continue;
            }
            let before = room;
            let contradiction = system.check(x, y, &mut room);
            work.charge(before - room)?;
            if contradiction == Some(true) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
