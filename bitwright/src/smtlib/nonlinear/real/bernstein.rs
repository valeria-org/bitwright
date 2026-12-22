//! Small exact polynomial sign certificates on closed boxes. In each
//! coordinate x in [a,b], substitute x = a*s + b*t with s,t nonnegative
//! and s+t=1. Make degrees match by multiplying by powers of s+t. The
//! resulting coefficients (unnormalized Bernstein coefficients) bound
//! the sign on the whole box, including its boundary. On a half-line
//! use x=a+t or x=b-t, t>=0. There s=1 and raising degree simply pads
//! with a zero coefficient, leaving an ordinary power series.

use super::{Atom, Factors, Number, Range, Unknown, Work};

#[path = "extension.rs"]
pub(super) mod extension;

type Degrees = [usize; 3];
type Rays = [bool; 3];
const TERMS: usize = 32;
const DEGREE: usize = 16;
pub(super) const CAP: usize = 8192;

#[derive(Clone)]
struct Polynomial {
    degrees: Degrees,
    // At index j on one axis the corresponding term is s^(d-j) * t^j.
    coefficients: Vec<Number>,
}

impl Polynomial {
    fn constant(x: Number) -> Self {
        Self {
            degrees: [0; 3],
            coefficients: vec![x],
        }
    }

    fn linear(axis: usize, a: Number, b: Number) -> Self {
        let mut degrees = [0; 3];
        degrees[axis] = 1;
        Self {
            degrees,
            coefficients: vec![a, b],
        }
    }

    fn size(degrees: Degrees) -> Option<usize> {
        let n = degrees.iter().map(|d| d + 1).product::<usize>();
        (n <= 512 && degrees.iter().all(|&d| d <= DEGREE)).then_some(n)
    }

    // Reindex using result strides. Products add their coordinate
    // exponents, so the resulting flat indices add too.
    fn remap(&self, mut i: usize, to: Degrees) -> usize {
        let mut k = 0;
        let mut stride = 1;
        for (dim, d) in self.degrees.into_iter().zip(to) {
            k += (i % (dim + 1)) * stride;
            i /= dim + 1;
            stride *= d + 1;
        }
        k
    }

    fn times(&self, other: &Self, room: &mut usize) -> Option<Self> {
        let degrees: Degrees = std::array::from_fn(|i| self.degrees[i] + other.degrees[i]);
        let size = Self::size(degrees)?;
        *room = room.checked_sub(self.coefficients.len() * other.coefficients.len())?;
        let mut coefficients = vec![Number::ZERO; size];
        for (i, &a) in self.coefficients.iter().enumerate() {
            if a.num == 0 {
                continue;
            }
            let start = self.remap(i, degrees);
            for (j, &b) in other.coefficients.iter().enumerate() {
                if b.num == 0 {
                    continue;
                }
                let v = &mut coefficients[start + other.remap(j, degrees)];
                *v = v.add_product(a, b).ok()?;
            }
        }
        Some(Self {
            degrees,
            coefficients,
        })
    }

    fn elevate(mut self, to: Degrees, rays: Rays, room: &mut usize) -> Option<Self> {
        let size = Self::size(to)?;
        for (axis, d) in to.into_iter().enumerate() {
            while !rays[axis] && self.degrees[axis] < d {
                self = self.times(&Self::linear(axis, Number::ONE, Number::ONE), room)?;
            }
        }
        // On a half-line, degree elevation adds only zero coefficients.
        if self.degrees != to {
            *room = room.checked_sub(size)?;
            let mut coefficients = vec![Number::ZERO; size];
            for (i, &v) in self.coefficients.iter().enumerate() {
                coefficients[self.remap(i, to)] = v;
            }
            self = Self {
                degrees: to,
                coefficients,
            };
        }
        Some(self)
    }

    fn affine(
        row: &[(u32, Number)],
        offset: Number,
        columns: &[Option<Self>],
        rays: Rays,
        room: &mut usize,
    ) -> Option<Self> {
        if row.len() > TERMS {
            return None;
        }
        *room = room.checked_sub(1 + row.len())?;
        let mut degrees = [0; 3];
        for &(i, _) in row {
            let p = columns[i as usize].as_ref()?;
            degrees = std::array::from_fn(|j| degrees[j].max(p.degrees[j]));
        }
        let mut result = Self::constant(offset).elevate(degrees, rays, room)?;
        for &(i, c) in row {
            *room = room.checked_sub(result.coefficients.len())?;
            let p = columns[i as usize].clone()?.elevate(degrees, rays, room)?;
            for (a, b) in result.coefficients.iter_mut().zip(p.coefficients) {
                *a = a.add_product(c, b).ok()?;
            }
        }
        Some(result)
    }

    // At every point at least one endpoint monomial has positive
    // weight. For a half-line the constant term always has weight one.
    fn corner(&self, mut i: usize, rays: Rays) -> bool {
        for (d, ray) in self.degrees.into_iter().zip(rays) {
            let j = i % (d + 1);
            if j != 0 && (ray || j != d) {
                return false;
            }
            i /= d + 1;
        }
        true
    }

    // Divide by the sole adverse monomial while it has positive
    // weight. In the log ratios log(t/s) the remaining terms, up to
    // the desired sign, are nonnegative exponentials plus a constant.
    // The result is convex. A zero gradient gives a global minimum.
    // All checks use rationals, including the gradient in log space.
    fn tangent(&self, lower: bool, strict: bool, rays: Rays) -> Option<()> {
        let good = |v: Number| {
            if v.num == 0 {
                strict
            } else {
                (v.num < 0) == lower
            }
        };
        let mut adverse = None;
        for (i, &v) in self.coefficients.iter().enumerate() {
            if v.num == 0 {
                // Where the adverse monomial vanishes, a corner still
                // has positive weight. Keep ties for closed comparisons.
                if !strict && self.corner(i, rays) {
                    return None;
                }
            } else if !good(v) && adverse.replace(i).is_some() {
                return None;
            }
        }
        let indices = |mut i: usize| {
            self.degrees.map(|d| {
                let j = i % (d + 1);
                i /= d + 1;
                j
            })
        };
        let peak = indices(adverse?);
        let mut powers = [[Number::ONE; DEGREE + 1]; 3];
        for (axis, d) in self.degrees.into_iter().enumerate() {
            let j = peak[axis];
            // For an endpoint index, retain only the slice at j and
            // factor out its common monomial. Every discarded term has
            // the desired sign. For an interior index try t/s = j/(d-j).
            if j == 0 || j == d {
                powers[axis].fill(Number::ZERO);
                powers[axis][j] = Number::ONE;
            } else {
                let y = Number::new(j as i128, (d - j) as i128);
                for k in 1..=d {
                    powers[axis][k] = powers[axis][k - 1].times(y).ok()?;
                }
            }
        }
        // The value and log derivatives omit the same positive
        // divisor. Differentiation multiplies each weight by the
        // exponent left after removing the adverse monomial.
        let mut value = Number::ZERO;
        let mut gradient = [Number::ZERO; 3];
        for (i, &c) in self.coefficients.iter().enumerate() {
            let exponents = indices(i);
            let mut weight = c;
            for (p, j) in powers.iter().zip(exponents) {
                weight = weight.times(p[j]).ok()?;
            }
            value = value.plus(weight).ok()?;
            for ((g, j), k) in gradient.iter_mut().zip(exponents).zip(peak) {
                *g = g
                    .add_product(weight, Number::integer(j as i128 - k as i128))
                    .ok()?;
            }
        }
        (good(value) && gradient == [Number::ZERO; 3]).then_some(())
    }

    fn excludes(&self, lower: bool, strict: bool, rays: Rays, positive: Option<usize>) -> bool {
        let c = &self.coefficients;
        let good = |v: Number| v.num == 0 || (v.num < 0) == lower;
        if !strict
            && c.iter()
                .enumerate()
                .any(|(i, v)| v.num == 0 && self.corner(i, rays))
        {
            // The final coordinate may be a strictly positive slack.
            // At each corner of the other coordinates, any power of
            // that slack now has positive weight.
            let Some(axis) = positive else { return false };
            let stride = c.len() / (1 + self.degrees[axis]);
            return c.iter().copied().all(good)
                && (0..stride).all(|i| {
                    !self.corner(i, rays) || (i..c.len()).step_by(stride).any(|j| c[j].num != 0)
                });
        }
        if c.iter().copied().all(good) {
            return true;
        }
        // Group terms along a single quadratic axis. An adverse middle
        // coefficient in A*s^2+B*s*t+C*t^2 is harmless if B^2 <= 4*A*C
        // and A,C have the desired sign. Equality may introduce an interior
        // zero, so require a strict gap for a non-strict comparison.
        let mut stride = 1;
        for (axis, d) in self.degrees.into_iter().enumerate() {
            // On a bounded axis s+t=1. Raising the degree once keeps
            // both endpoints and adds adjacent coefficients in between.
            // Check those sums directly, without allocating a new tensor.
            if d >= 3 && !rays[axis] {
                let raised = |(i, &v): (usize, &Number)| {
                    let j = i / stride % (d + 1);
                    (j > 0 && j < d || good(v)) && (j == 0 || v.plus(c[i - stride]).is_ok_and(good))
                };
                if c.iter().enumerate().all(raised) {
                    return true;
                }
            }
            let valid = |(i, &v): (usize, &Number)| {
                if good(v) {
                    return true;
                }
                if i / stride % 3 != 1 {
                    return false;
                }
                let ac = c[i - stride]
                    .times(c[i + stride])
                    .and_then(|x| x.times(Number::integer(4)));
                matches!((v.times(v), ac), (Ok(lhs), Ok(rhs)) if lhs < rhs || (strict && lhs == rhs))
            };
            if d == 2 && c.iter().enumerate().all(valid) {
                return true;
            }
            stride *= d + 1;
        }
        false
    }
}

// If k*x + m*y >= b, every satisfying point can be written as
// x=(b-m*y)/k + sign(k)*t for some t>=0. Reverse the sign for <=.
// A strict premise gives t>0. The pivot must be a free
// coordinate. The right side needs a polynomial independent of it.
fn eliminate(
    a: &Atom,
    axis: usize,
    bounds: &[Range],
    rows: &[(usize, &Factors)],
    columns: &[Option<Polynomial>],
    mut rays: Rays,
    room: &mut usize,
) -> Option<(usize, Polynomial)> {
    let &[u, v] = &*a.row else { return None };
    let ((x, k), (y, m)) = if columns[u.0 as usize].is_none() {
        (u, v)
    } else {
        (v, u)
    };
    let x = x as usize;
    let r = bounds[x];
    if r.lo.is_some() || r.hi.is_some() || rows.binary_search_by_key(&x, |&(i, _)| i).is_ok() {
        return None;
    }
    let y = columns[y as usize].as_ref()?;
    *room = room.checked_sub(y.coefficients.len())?;
    rays[axis] = true;
    let sign = if a.lower == (k.num > 0) {
        Number::ONE
    } else {
        Number::MINUS_ONE
    };
    let t = Polynomial::linear(axis, Number::ZERO, Number::ONE);
    let row = [(0, m.negate().ok()?.divide(k).ok()?), (1, sign)];
    let offset = a.bound.divide(k).ok()?;
    let p = Polynomial::affine(&row, offset, &[Some(y.clone()), Some(t)], rays, room)?;
    Some((x, p))
}

fn multiply(
    (a, b): &Factors,
    columns: &[Option<Polynomial>],
    rays: Rays,
    room: &mut usize,
) -> Option<Polynomial> {
    let x = Polynomial::affine(&a.row, a.offset, columns, rays, room)?;
    let y = Polynomial::affine(&b.row, b.offset, columns, rays, room)?;
    x.times(&y, room)
}

// Eliminate one free variable t from two unconditional inequalities
// A*t+B >= 0 and -C*t+D >= 0 with A,C nonnegative on the box. Adding
// C times the first to A times the second proves C*B+A*D >= 0. For a
// strict conclusion require that a strict premise's weight is positive.
fn cancel(
    facts: &[Atom],
    rows: &[(usize, &Factors)],
    columns: &mut [Option<Polynomial>],
    axis: usize,
    mut rays: Rays,
    room: &mut usize,
) -> Option<()> {
    struct Side {
        slope: Polynomial,
        offset: Polynomial,
        negative: bool,
        nonzero: bool,
        strict: bool,
    }

    // t uses the highest axis. It is an unrestricted indeterminate,
    // never an input to a sign test. Its coefficient is the upper half
    // of a polynomial of degree one along that axis.
    rays[axis] = true;
    for &(i, factors) in rows {
        if columns[i].is_none() {
            columns[i] = multiply(factors, columns, rays, room);
        }
    }
    let mut seen: Vec<Side> = Vec::new();
    for a in facts {
        let Some(mut offset) =
            Polynomial::affine(&a.row, a.bound.negate().ok()?, columns, rays, room)
        else {
            continue;
        };
        if offset.degrees[axis] != 1 {
            continue;
        }
        let n = offset.coefficients.len() / 2;
        *room = room.checked_sub(6 * n)?;
        if !a.lower {
            for c in &mut offset.coefficients {
                *c = c.negate().ok()?;
            }
        }
        offset.degrees[axis] = 0;
        let mut slope = Polynomial {
            coefficients: offset.coefficients.split_off(n),
            degrees: offset.degrees,
        };
        let negative = slope.coefficients.iter().all(|v| v.num <= 0);
        if negative {
            for c in &mut slope.coefficients {
                *c = c.negate().ok()?;
            }
        } else if slope.coefficients.iter().any(|v| v.num < 0) {
            continue;
        }
        let nonzero = slope
            .coefficients
            .iter()
            .enumerate()
            .all(|(i, v)| v.num > 0 || !slope.corner(i, rays));
        for other in seen.iter().filter(|s| s.negative != negative) {
            let first = slope.times(&other.offset, room)?;
            let second = offset.times(&other.slope, room)?;
            let sum = Polynomial::affine(
                &[(0, Number::ONE), (1, Number::ONE)],
                Number::ZERO,
                &[Some(first), Some(second)],
                rays,
                room,
            )?;
            *room = room.checked_sub(4 * sum.coefficients.len())?;
            let strict = (a.strict && other.nonzero) || (other.strict && nonzero);
            if sum.excludes(true, strict, rays, None) {
                return Some(());
            }
        }
        seen.push(Side {
            slope,
            offset,
            negative,
            nonzero,
            strict: a.strict,
        });
        if seen.len() == 8 {
            break;
        }
    }
    None
}

pub(super) fn refutes(
    facts: &[Atom],
    bounds: &[Range],
    rows: &[(usize, &Factors)],
    relaxation: &mut super::super::Relaxation<true>,
    work: &mut Work<'_>,
    cap: usize,
    remaining: &mut usize,
) -> Result<bool, Unknown> {
    if work.limit.saturating_sub(work.propagations) < *remaining as u64 {
        *remaining = 0;
        return Ok(false);
    }
    work.charge(bounds.len() + rows.len())?;
    // A coordinate occurring only in single-variable bounds does
    // not need a polynomial axis.
    let mut used = vec![false; bounds.len()];
    let terms = rows
        .iter()
        .flat_map(|(_, (x, y))| [&*x.row, &*y.row])
        .chain(facts.iter().filter(|a| a.row.len() > 1).map(|a| &*a.row));
    for row in terms.filter(|row| row.len() <= TERMS) {
        work.charge(row.len())?;
        for &(i, _) in row {
            used[i as usize] = true;
        }
    }
    let mut room = *remaining;
    let mut columns = vec![None; bounds.len()];
    let mut axis = 0;
    let mut rays = [false; 3];
    let mut products = rows.iter().copied().peekable();
    for (i, r) in bounds.iter().enumerate().skip(1) {
        if let Some((_, factors)) = products.next_if(|&(v, _)| v == i) {
            let before = room;
            columns[i] = multiply(factors, &columns, rays, &mut room);
            work.charge(before - room)?;
        } else if let Some(lo) = r.lo
            && r.hi == Some(lo)
        {
            columns[i] = Some(Polynomial::constant(lo));
        } else if axis < 3 && used[i] {
            let (a, b) = match (r.lo, r.hi) {
                (Some(lo), Some(hi)) => (lo, hi),
                (Some(lo), None) => (lo, Number::ONE),
                (None, Some(hi)) => (hi, Number::MINUS_ONE),
                (None, None) => continue,
            };
            rays[axis] = r.lo.is_none() || r.hi.is_none();
            columns[i] = Some(Polynomial::linear(axis, a, b));
            axis += 1;
        }
    }
    let mut lifted = false;
    let mut positive = None;
    if axis < 3 {
        let before = room;
        work.charge(2 * facts.len())?;
        let pivot = [false, true].into_iter().find_map(|strict| {
            facts
                .iter()
                .filter(|a| a.strict == strict)
                .find_map(|a| eliminate(a, axis, bounds, rows, &columns, rays, &mut room))
                .map(|(x, p)| (x, p, strict))
        });
        work.charge(before - room)?;
        if let Some((x, p, strict)) = pivot {
            positive = strict.then_some(axis);
            rays[axis] = true;
            lifted = true;
            columns[x] = Some(p);
            for &(i, factors) in rows {
                if columns[i].is_none() {
                    let before = room;
                    columns[i] = multiply(factors, &columns, rays, &mut room);
                    work.charge(before - room)?;
                }
            }
        }
    }
    let mut project = |a: &Atom, tests: usize| -> Result<Option<Polynomial>, Unknown> {
        let Ok(offset) = a.bound.negate() else {
            return Ok(None);
        };
        let before = room;
        let p = Polynomial::affine(&a.row, offset, &columns, rays, &mut room);
        work.charge(before - room)?;
        if let Some(p) = &p {
            let cost = tests * 4 * p.coefficients.len();
            if room < cost {
                return Ok(None);
            }
            room -= cost;
            work.charge(cost)?;
        }
        Ok(p)
    };
    let mut pending = Vec::new();
    for a in facts {
        if let Some(p) = project(a, 1)? {
            if p.excludes(a.lower, a.strict, rays, positive) {
                return Ok(true);
            }
            if pending.len() < 4 && p.degrees.iter().any(|&d| d >= 2) {
                pending.push((a, p));
            }
        }
    }
    // A guarded comparison is a conclusion only. When the asserted
    // domain decides it, constrain its symbol in the private relaxation.
    if lifted && facts.len() < relaxation.atoms.len() && relaxation.atoms.len() <= 64 {
        for (a, e) in &relaxation.atoms {
            if relaxation.cx.len() >= cap {
                break;
            }
            let Some(p) = project(a, 2)? else { continue };
            if p.excludes(a.lower, a.strict, rays, positive) {
                if let Ok(negated) = relaxation.cx.not(*e) {
                    relaxation.roots.push(negated);
                }
            } else if p.excludes(!a.lower, !a.strict, rays, positive) {
                relaxation.roots.push(*e);
            }
        }
    }
    if !lifted && axis < 3 && room > 0 && facts.len() >= 2 {
        work.charge(bounds.len() + rows.len() + facts.len())?;
        if let Some(x) = (1..bounds.len()).find(|&x| {
            used[x] && columns[x].is_none() && rows.binary_search_by_key(&x, |&(i, _)| i).is_err()
        }) {
            columns[x] = Some(Polynomial::linear(axis, Number::ZERO, Number::ONE));
            let before = room;
            let contradiction = cancel(facts, rows, &mut columns, axis, rays, &mut room);
            work.charge(before - room)?;
            if contradiction.is_some() {
                return Ok(true);
            }
        }
    }
    // Try the more expensive stationary-point test only with room
    // left after the cheaper signs, guarded conclusions and elimination.
    for (a, p) in pending {
        let cost = 10 * p.coefficients.len();
        if cost <= room {
            room -= cost;
            work.charge(cost)?;
            if p.tangent(a.lower, a.strict, rays).is_some() {
                return Ok(true);
            }
        }
    }
    *remaining = room;
    Ok(false)
}
