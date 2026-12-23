//! Checked arithmetic at an isolated real root and an optional independent
//! square root. All coordinates in a model share one certified field.
//! Failure to certify a polynomial or to fit an operation leaves the search
//! open. This module never uses a floating-point root as a value.

use super::{Error, Number, gcd, large};
#[path = "cubic.rs"]
mod cubic;
#[path = "mixed_radical.rs"]
mod mixed_radical;
#[path = "quadratic_extension.rs"]
mod quadratic_extension;
#[path = "root_order.rs"]
mod root_order;
use core::cmp::Ordering;

pub(super) const N: usize = 10;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct Element([Number; N]);

impl Element {
    pub(super) const ZERO: Self = Self([Number::ZERO; N]);

    pub(super) fn rational(x: Number) -> Self {
        let mut v = Self::ZERO;
        v.0[0] = x;
        v
    }

    pub(super) fn as_rational(self) -> Option<Number> {
        self.0[1..].iter().all(|x| x.num == 0).then_some(self.0[0])
    }

    // A nonzero coefficient fixes the only possible rational scale.
    // Always check the full vector, including the zero coefficients.
    pub(super) fn rational_ratio(self, other: Self) -> Option<Number> {
        let i = other.0.iter().position(|k| k.num != 0)?;
        let k = self.0[i].divide(other.0[i]).ok()?;
        (Self::ZERO.add_scaled(k, other).ok()? == self).then_some(k)
    }

    pub(super) fn from_coordinates(xs: [Number; N]) -> Self {
        Self(xs)
    }

    pub(super) fn coefficients(self) -> [Number; N] {
        self.0
    }

    pub(super) fn basis(i: usize) -> Self {
        let mut v = Self::ZERO;
        v.0[i + 1] = Number::ONE;
        v
    }

    pub(super) fn add_scaled(mut self, k: Number, other: Self) -> Result<Self, Error> {
        for (u, v) in self.0.iter_mut().zip(other.0) {
            if v.num != 0 {
                *u = u.add_product(k, v)?;
            }
        }
        Ok(self)
    }

    pub(super) fn negate(self) -> Result<Self, Error> {
        Self::ZERO.add_scaled(Number::MINUS_ONE, self)
    }

    pub(super) fn row(
        row: &[(u32, Number)],
        values: &[Self],
        offset: Number,
    ) -> Result<Self, Error> {
        row.iter().try_fold(Self::rational(offset), |v, &(i, k)| {
            v.add_scaled(k, *values.get(i as usize).ok_or_else(large)?)
        })
    }
}

/// A generator can only be obtained after certification. The
/// coordinate test for equality requires irreducibility over the rationals.
#[derive(Clone, Copy, Debug)]
pub(super) struct Root {
    polynomial: [Number; N + 1],
    degree: usize,
    extension: Option<super::Field>,
    left: Number,
    right: Number,
}

type Poly = Vec<Number>;

fn trim(p: &mut Poly) {
    while p.last().is_some_and(|x| x.num == 0) {
        p.pop();
    }
}

fn evaluate(p: &[Number], x: Number) -> Result<Number, Error> {
    p.iter()
        .rev()
        .try_fold(Number::ZERO, |y, &a| a.add_product(x, y))
}

fn derivative(p: &[Number]) -> Result<Poly, Error> {
    p.iter()
        .enumerate()
        .skip(1)
        .map(|(i, a)| a.times(Number::integer(i as i128)))
        .collect()
}

fn primitive(p: &[Number]) -> Option<Vec<i128>> {
    let mut m = 1;
    for x in p {
        m = (m / gcd(m, x.den)).checked_mul(x.den)?;
    }
    let mut out: Vec<_> = p
        .iter()
        .map(|x| x.num.checked_mul(m / x.den))
        .collect::<Option<_>>()?;
    let g = out
        .iter()
        .try_fold(0, |g, x| Some(gcd(g, x.checked_abs()?)))?;
    if g == 0 {
        return None;
    }
    for a in &mut out {
        *a /= g;
    }
    Some(out)
}

// Translating the unknown by an integer preserves rational factorization.
// If one prime divides every lower coefficient, avoids the leading one
// and does not divide the constant twice, Eisenstein's criterion applies.
fn eisenstein(p: &[i128], shift: i128) -> Option<bool> {
    let (&lead, _) = p.split_last()?;
    let mut q = p.to_vec();
    for i in 1..q.len() {
        for j in (i..q.len()).rev() {
            q[j - 1] = q[j - 1].checked_add(q[j].checked_mul(shift)?)?;
        }
    }
    let lower = &q[..q.len() - 1];
    Some(
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
            .into_iter()
            .any(|d| lead % d != 0 && q[0] % (d * d) != 0 && lower.iter().all(|a| a % d == 0)),
    )
}

// A reducible cubic has a rational root. After clearing denominators,
// every possible reduced numerator divides the constant and every
// denominator divides the leading coefficient.
fn certified(p: &[Number], room: &mut usize) -> Option<bool> {
    let integers = primitive(p)?;
    for shift in -8..=8 {
        *room = room.checked_sub(16 * p.len())?;
        if eisenstein(&integers, shift) == Some(true) {
            return Some(true);
        }
    }
    if integers.len() != 4 {
        return Some(false);
    }
    let (a, b) = (integers[0].checked_abs()?, integers[3].checked_abs()?);
    if a == 0 || a.max(b) > 1024 {
        return Some(false);
    }
    *room = room.checked_sub((a + b) as usize)?;
    let denominators: Vec<_> = (1..=b).filter(|i| b % i == 0).collect();
    for num in (1..=a).filter(|i| a % i == 0) {
        for &den in &denominators {
            *room = room.checked_sub(8)?;
            if evaluate(p, Number::new(num, den)).ok()?.num == 0
                || evaluate(p, Number::new(-num, den)).ok()?.num == 0
            {
                return Some(false);
            }
        }
    }
    Some(true)
}

// Signed Euclidean remainders. Each chain entry can be divided by a
// positive constant without changing any sign variation.
fn remainders(p: &[Number], mut q: Poly) -> Result<Vec<Poly>, Error> {
    trim(&mut q);
    let mut seq = vec![p.to_vec()];
    while let Some(&c) = q.last() {
        let last = seq.last().expect("nonempty chain");
        if last.len() <= q.len() {
            return Err(large());
        }
        let scale = if c.num < 0 { c.negate()? } else { c };
        for a in &mut q {
            *a = a.divide(scale)?;
        }
        let mut r = last.clone();
        let k = q.len() - 1;
        for i in (k..r.len()).rev() {
            let a = r[i].divide(q[k])?.negate()?;
            for j in 0..k {
                r[i - k + j] = r[i - k + j].add_product(a, q[j])?;
            }
        }
        r.truncate(k);
        trim(&mut r);
        for x in &mut r {
            *x = x.negate()?;
        }
        seq.push(q);
        q = r;
    }
    Ok(seq)
}

fn chain(p: &[Number], q: Poly) -> Result<Vec<Poly>, Error> {
    let seq = remainders(p, q)?;
    if seq.last().is_none_or(|x| x.len() != 1) {
        return Err(large());
    }
    Ok(seq)
}

fn variations(seq: &[Poly], x: Number) -> Result<usize, Error> {
    let mut last = 0;
    let mut count = 0;
    for p in seq {
        let s = evaluate(p, x)?.num.signum();
        if s != 0 {
            count += usize::from(last != 0 && s != last);
            last = s;
        }
    }
    Ok(count)
}

// A failed division drops a candidate. Only a separate irreducibility
// certificate and root isolation can establish a basis for exact values.
fn quotient(mut p: Poly, q: &[Number]) -> Option<Poly> {
    let n = q.len().checked_sub(1)?;
    let mut out = vec![Number::ZERO; p.len().checked_sub(n)?];
    for i in (0..out.len()).rev() {
        let a = p[i + n].divide(q[n]).ok()?;
        out[i] = a;
        let k = a.negate().ok()?;
        for (c, &d) in p[i..].iter_mut().zip(q) {
            *c = c.add_product(k, d).ok()?;
        }
    }
    p.iter().all(|c| c.num == 0).then_some(out)
}

impl Root {
    /// Write ±p as the quadratic form on (1,x,...,x^d) with diagonal
    /// a[2i] and adjacent entries a[2i+1]/2. Positive elimination pivots
    /// certify a strict sign everywhere because the vector starts at 1.
    /// The update c-b²/t increases with t>0. Replacing a positive pivot
    /// by a smaller positive integer keeps a lower bound and avoids
    /// growing denominators. A failed bound has no logical consequence.
    fn strict_sign(p: &[Number]) -> Option<()> {
        if p.len().is_multiple_of(2) || p.first()?.num == 0 {
            return None;
        }
        let sign = Number::integer(p[0].num.signum());
        let mut pivot = p[0].times(sign).ok()?;
        for pair in p[1..].as_chunks::<2>().0 {
            let b = pair[0].times(Number::new(1, 2)).ok()?;
            let c = pair[1].times(sign).ok()?;
            if c.num <= 0 {
                return None;
            }
            if pivot.num > pivot.den {
                pivot = Number::integer(pivot.floor());
            }
            pivot = c
                .add_product(b.negate().ok()?, b.divide(pivot).ok()?)
                .ok()?;
            if pivot.num <= 0 {
                return None;
            }
        }
        Some(())
    }

    /// Count distinct real roots without an isolation radius. Remove
    /// repeated factors by exact division by gcd(p,p'), then use a
    /// Sturm chain whose final entry must be a nonzero constant.
    pub(super) fn real_count(p: &[Number], room: &mut usize) -> Option<usize> {
        let n = p.len();
        if !(2..=N + 1).contains(&n) || p.last()?.num == 0 {
            return None;
        }
        if n % 2 == 1
            && p.iter()
                .step_by(2)
                .all(|x| x.num.signum() == p[n - 1].num.signum())
        {
            *room = room.checked_sub(12 * n)?;
            // A positive rescaling preserves all real roots. Clearing
            // denominators can make the elimination pivots integral.
            let certified = Self::strict_sign(p).or_else(|| {
                let v: Vec<_> = primitive(p)?.into_iter().map(Number::integer).collect();
                Self::strict_sign(&v)
            });
            if certified.is_some() {
                return Some(0);
            }
        }
        *room = room.checked_sub(4 * n * n * n + 64 * n * n)?;
        let mut seq = remainders(p, derivative(p).ok()?).ok()?;
        let g = seq.last()?;
        if g.len() != 1 {
            let square_free = quotient(p.to_vec(), g)?;
            seq = chain(&square_free, derivative(&square_free).ok()?).ok()?;
        }
        let changes = |negative: bool| {
            let mut last = None;
            let mut count = 0usize;
            for row in &seq {
                // At minus infinity, reverse the leading sign for
                // odd degree. At plus infinity, use it unchanged.
                let leading = row.last()?.num;
                if leading == 0 {
                    return None;
                }
                let sign = (leading < 0) ^ (negative && row.len().is_multiple_of(2));
                count += usize::from(last.is_some_and(|s| s != sign));
                last = Some(sign);
            }
            Some(count)
        };
        changes(true)?.checked_sub(changes(false)?)
    }

    /// Divide out x−v only for forbidden values v. Each successful
    /// division has zero remainder and loses no admissible zero.
    fn remove_excluded(p: &[Number], skip: &[Number], room: &mut usize) -> Option<Poly> {
        let mut q = p.to_vec();
        for &v in skip {
            let Ok(c) = v.negate() else {
                continue;
            };
            let factor = [c, Number::ONE];
            while q.len() > 1 {
                *room = room.checked_sub(4 * q.len())?;
                let Some(rest) = quotient(q.clone(), &factor) else {
                    break;
                };
                q = rest;
            }
        }
        Some(q)
    }

    /// Upper bound after mandatory disequalities. Subtract a value
    /// only once, and only if exact evaluation proves it is a root.
    /// Arithmetic failure may leave too many candidates, never too few.
    pub(super) fn remaining_roots(
        p: &[Number],
        excluded: &[Number],
        room: &mut usize,
    ) -> Option<usize> {
        let Some(mut count) = Self::real_count(p, room) else {
            // The original Sturm chain can overflow before a much
            // smaller residual is reached. The residual may still
            // contain forbidden zeros, so this is only an upper bound.
            if excluded.is_empty() || !(2..=N + 1).contains(&p.len()) || p.last()?.num == 0 {
                return None;
            }
            let q = Self::remove_excluded(p, excluded, room)?;
            if q.len() == p.len() {
                return None;
            }
            return if q.len() == 1 {
                Some(0)
            } else {
                Self::real_count(&q, room)
            };
        };
        for (i, &v) in excluded.iter().enumerate() {
            *room = room.checked_sub(i + p.len())?;
            if !excluded[..i].contains(&v) && evaluate(p, v).is_ok_and(|t| t.num == 0) {
                count = count.checked_sub(1)?;
            }
        }
        Some(count)
    }

    /// Locate a rational crossing outside the small sample grid.
    /// Skipping a known root or removing repeated factors only affects
    /// the proposal. Accept a value solely by evaluating the original
    /// polynomial exactly. In particular a failed search says nothing.
    pub(super) fn crossing(
        p: &[Number],
        skip: &[Number],
        room: &mut usize,
        stopped: impl Fn() -> bool,
    ) -> Option<Number> {
        if !(2..=N + 1).contains(&p.len()) || p.last()?.num == 0 || stopped() {
            return None;
        }
        *room = room.checked_sub(p.len() + skip.len() + 8)?;
        let mut q = Self::remove_excluded(p, skip, room)?;
        let n = q.len();
        if n <= 1 {
            return None;
        }
        if n % 2 == 1 {
            // An even multiplicity need not change sign. Search the
            // square-free quotient before abandoning a repeated root.
            *room = room.checked_sub(2 * n * n * n + 16 * n * n)?;
            let seq = remainders(&q, derivative(&q).ok()?).ok()?;
            q = quotient(q, seq.last()?)?;
        }
        let check = |x| (evaluate(p, x).ok()?.num == 0 && !skip.contains(&x)).then_some(x);
        if q.len() == 2 {
            return check(q[0].negate().ok()?.divide(q[1]).ok()?);
        }
        let start = q[0].num.signum();
        if start == 0 {
            return check(Number::ZERO);
        }
        if q.len() % 2 == 1 {
            return None;
        }
        // On one half-axis the sign at infinity differs from q(0).
        // Keep opposite signs bracketing the crossing, starting with
        // magnitudes 0/1 and 1/0. Mediant steps use small denominators.
        let sign = if q.last()?.num.signum() == start {
            -1
        } else {
            1
        };
        let mut lo = (0i128, 1i128);
        let mut hi = (1i128, 0i128);
        let mut stride = 1i128;
        let mut lower = true;
        for step in 0..192 {
            if step % 16 == 0 && stopped() {
                return None;
            }
            *room = room.checked_sub(1 + q.len())?;
            // If one endpoint keeps moving, try several mediants toward
            // the stationary side. Move only the predicted endpoint, so
            // the two numerator/denominator pairs remain adjacent. Retry
            // with a shorter step on an overshoot or arithmetic failure.
            let (a, b) = if lower { (lo, hi) } else { (hi, lo) };
            let trial = || {
                let mid = (
                    a.0.checked_add(stride.checked_mul(b.0)?)?,
                    a.1.checked_add(stride.checked_mul(b.1)?)?,
                );
                let x = Number::new(sign * mid.0, mid.1);
                Some((mid, x, evaluate(&q, x).ok()?.num.signum()))
            };
            let candidate = trial();
            if stride > 1 && candidate.is_none_or(|(_, _, s)| s != 0 && (s == start) != lower) {
                stride /= 2;
                continue;
            }
            let (mid, x, s) = candidate?;
            if s == 0 {
                return check(x);
            }
            let left = s == start;
            if left {
                lo = mid;
            } else {
                hi = mid;
            }
            stride = if lower == left {
                (stride * 2).min(1 << 32)
            } else {
                1
            };
            lower = left;
        }
        None
    }

    /// Optional samples only. In lowest terms a rational zero has
    /// numerator dividing the constant and denominator dividing the
    /// leading coefficient of a primitive integer polynomial. Test a
    /// bounded subset, retaining only exact zeros of the original row.
    pub(super) fn small_rationals(p: &[Number], room: &mut usize) -> Option<Vec<Number>> {
        *room = room.checked_sub(160 + 3 * p.len())?;
        let mut out = Vec::new();
        let start = p.iter().position(|v| v.num != 0)?;
        if start != 0 {
            out.push(Number::ZERO);
        }
        let coeff = primitive(&p[start..])?;
        let num: Vec<_> = (1..=128).filter(|i| coeff[0] % i == 0).collect();
        let lead = *coeff.last()?;
        for den in (1..=32).filter(|i| lead % i == 0) {
            for &n in &num {
                let Some(left) = room.checked_sub(1 + 2 * p.len()) else {
                    return Some(out);
                };
                *room = left;
                if gcd(n, den) != 1 {
                    continue;
                }
                for v in [n, -n] {
                    let x = Number::new(v, den);
                    if evaluate(p, x).is_ok_and(|t| t.num == 0) {
                        out.push(x);
                    }
                }
            }
        }
        Some(out)
    }

    /// Optional lower-degree proposals only. The last nonzero
    /// Euclidean remainder separates repeated factors from the
    /// square-free quotient. Also remove a few simple rational roots.
    pub(super) fn factors(p: &[Number], room: &mut usize) -> Vec<Poly> {
        let n = p.len();
        if !(4..=N + 1).contains(&n) {
            return Vec::new();
        }
        let Some(left) = room.checked_sub(2 * n * n * n + 64 * n * n) else {
            return Vec::new();
        };
        *room = left;
        let mut out = Vec::new();
        if let Ok(mut seq) = derivative(p).and_then(|d| remainders(p, d))
            && let Some(g) = seq.pop()
            && g.len() > 1
        {
            if let Some(q) = quotient(p.to_vec(), &g)
                && q.len() >= 3
            {
                out.push(q);
            }
            if g.len() >= 3 && !out.contains(&g) {
                out.push(g);
            }
        }
        let mut q = p.to_vec();
        for r in [
            Number::ONE,
            Number::integer(2),
            Number::integer(3),
            Number::integer(4),
            Number::new(1, 2),
        ] {
            let Ok(s) = r.negate() else { continue };
            for a in [r, s] {
                while q.len() > 3 && evaluate(&q, a).is_ok_and(|v| v.num == 0) {
                    let Ok(k) = a.negate() else { break };
                    let Some(rest) = quotient(q.clone(), &[k, Number::ONE]) else {
                        break;
                    };
                    q = rest;
                }
            }
        }
        if q.len() < n && !out.contains(&q) {
            out.push(q);
        }
        out
    }

    pub(super) fn cost(&self) -> usize {
        self.degree * self.degree * if self.extension.is_some() { 4 } else { 1 }
    }
    /// Each returned open interval contains exactly one real root. No
    /// claim about completeness is made if a bound or check fails.
    pub(super) fn isolate(mut p: Poly, room: &mut usize) -> Option<Vec<Self>> {
        trim(&mut p);
        if !(4..=N + 1).contains(&p.len()) || p[0].num == 0 || !certified(&p, room)? {
            return None;
        }
        Self::from_irreducible(p, room)
    }

    // Private callers must certify irreducibility before using structural
    // equality, coordinate reduction or quotient operations.
    fn from_irreducible(mut p: Poly, room: &mut usize) -> Option<Vec<Self>> {
        let degree = p.len() - 1;
        debug_assert!((3..=N).contains(&degree));
        let lead = p[degree];
        let mut polynomial = [Number::ZERO; N + 1];
        let mut radius = 1i128;
        for (i, a) in p.iter_mut().enumerate() {
            *a = a.divide(lead).ok()?;
            polynomial[i] = *a;
            if i < degree && a.num != 0 {
                // With |a_i| <= R^(d-i), the leading term dominates
                // the geometric sum of all lower terms at |x|>=2R.
                // Capping the trial radius may omit very distant roots.
                let cap = a.floor().saturating_abs().saturating_add(1);
                while radius < 32768 && radius.saturating_pow((degree - i) as u32) < cap {
                    radius *= 2;
                }
            }
        }
        let bound = 2 * radius;
        let seq = chain(&p, derivative(&p).ok()?).ok()?;
        let left = Number::integer(-bound);
        let right = Number::integer(bound);
        let at = |x| variations(&seq, x).ok();
        let mut pending = vec![(left, right, at(left)?, at(right)?)];
        let mut out = Vec::new();
        let mut splits = 0;
        while let Some((l, r, a, b)) = pending.pop() {
            *room = room.checked_sub(64)?;
            match a.checked_sub(b)? {
                0 => {}
                1 => out.push(Self {
                    polynomial,
                    degree,
                    extension: None,
                    left: l,
                    right: r,
                }),
                _ => {
                    splits += 1;
                    if splits > 64 {
                        return None;
                    }
                    let m = l.plus(r).ok()?.times(Number::new(1, 2)).ok()?;
                    let v = at(m)?;
                    pending.push((m, r, v, b));
                    pending.push((l, m, a, v));
                }
            }
        }
        Some(out)
    }

    // Multiply by the generator and replace its top power by the
    // negative lower coefficients of the monic defining equation.
    fn shift(&self, x: Element) -> Result<Element, Error> {
        let c = x.0[self.degree - 1].negate()?;
        let mut y = Element::ZERO;
        for i in 0..self.degree {
            let t = if i == 0 { Number::ZERO } else { x.0[i - 1] };
            y.0[i] = t.add_product(c, self.polynomial[i])?;
        }
        Ok(y)
    }

    pub(super) fn times(&self, x: Element, y: Element) -> Result<Element, Error> {
        if let Some(square) = self.extension {
            return self.radical_times(square, x, y);
        }
        let mut t = Element::ZERO;
        for &k in y.0[..self.degree].iter().rev() {
            t = self.shift(t)?.add_scaled(k, x)?;
        }
        Ok(t)
    }

    // A nonzero field element acts by an invertible rational matrix.
    // Solve the matrix equation for the requested quotient.
    pub(super) fn divide(&self, x: Element, y: Element) -> Result<Element, Error> {
        if let Some(k) = y.as_rational() {
            let mut z = Element::ZERO;
            for (p, a) in z.0.iter_mut().zip(x.0) {
                *p = a.divide(k)?;
            }
            return Ok(z);
        }
        if let Some(square) = self.extension {
            return self.radical_divide(square, x, y);
        }
        let mut a = [[Number::ZERO; N + 1]; N];
        let mut t = y;
        let n = self.degree;
        for j in 0..n {
            if j != 0 {
                t = self.shift(t)?;
            }
            for (r, &v) in a.iter_mut().zip(&t.0) {
                r[j] = v;
            }
            a[j][n] = x.0[j];
        }
        for j in 0..n {
            let i = (j..n).find(|&i| a[i][j].num != 0).ok_or_else(large)?;
            a.swap(i, j);
            let d = a[j][j];
            for v in &mut a[j][j..=n] {
                *v = v.divide(d)?;
            }
            let pivot = a[j];
            for (i, r) in a[..n].iter_mut().enumerate() {
                if i != j && r[j].num != 0 {
                    let k = r[j].negate()?;
                    for c in j..=n {
                        r[c] = r[c].add_product(k, pivot[c])?;
                    }
                }
            }
        }
        Ok(Element(a.map(|r| r[n])))
    }

    // A small common denominator often separates the signs before
    // the more expensive signed-remainder test. Every endpoint is exact.
    fn interval_sign(&self, q: Element) -> Option<Ordering> {
        let p = &self.polynomial[..=self.degree];
        let (mut l, mut h) = (self.left, self.right);
        let sign = evaluate(p, l).ok()?.num.signum();
        for _ in 0..24 {
            let (mut lo, mut hi) = (Number::ZERO, Number::ZERO);
            for &a in q.0[..self.degree].iter().rev() {
                let b = [
                    a.add_product(l, lo).ok()?,
                    a.add_product(h, lo).ok()?,
                    a.add_product(l, hi).ok()?,
                    a.add_product(h, hi).ok()?,
                ];
                lo = *b.iter().min()?;
                hi = *b.iter().max()?;
            }
            if lo.num >= 0 {
                return Some(Ordering::Greater);
            }
            if hi.num <= 0 {
                return Some(Ordering::Less);
            }
            let m = l.plus(h).ok()?.times(Number::new(1, 2)).ok()?;
            if evaluate(p, m).ok()?.num.signum() == sign {
                l = m;
            } else {
                h = m;
            }
        }
        None
    }

    /// If the difference is A+B*x, compare the selected root with
    /// -A/B directly. This handles thresholds too close for a rational
    /// midpoint or even for subtracting the constant terms.
    #[cold]
    fn affine_sign(&self, x: Element, y: Element) -> Result<Ordering, Error> {
        type Int = super::signed::Signed<84>;
        let z = Int::from;
        // A common positive denominator scales both coefficients to
        // integers of magnitude below 2^509 (four i128 factors and a sum).
        let coefficient = |i: usize| {
            let (a, b) = (x.0[i], y.0[i]);
            z(a.num)
                .mul(z(b.den))
                .diff(z(b.num).mul(z(a.den)))
                .mul(z(x.0[1 - i].den))
                .mul(z(y.0[1 - i].den))
        };
        let (a, b) = (coefficient(0), coefficient(1));
        let at = |r: Number| a.mul(z(r.den)).sum(b.mul(z(r.num))).sign();
        let (l, h) = (at(self.left), at(self.right));
        if l == h || h == Ordering::Equal {
            return Ok(l);
        }
        if l == Ordering::Equal {
            return Ok(h);
        }
        let (u, v) = if b.sign().is_lt() {
            (a, z(0).diff(b))
        } else {
            (z(0).diff(a), b)
        };
        // The threshold lies strictly inside the isolating interval.
        // The defining polynomial changes sign only once in it.
        // At degree <= 10 the denominator-cleared value is bounded by
        // 11 * 2^(127+10*509) < 2^5221, within 84 signed limbs.
        let p = &self.polynomial[..=self.degree];
        let cs = primitive(p).ok_or_else(large)?;
        let mut r = z(cs[self.degree]);
        let mut den = z(1);
        for &c in cs[..self.degree].iter().rev() {
            den = den.mul(v);
            r = r.mul(u).sum(z(c).mul(den));
        }
        let sign = r.sign();
        if sign == Ordering::Equal {
            return Err(large());
        }
        Ok(if evaluate(p, self.left)?.num.cmp(&0) == sign {
            h
        } else {
            l
        })
    }

    /// The signed remainder chain for p and p' q gives the sign of q
    /// at our isolated root. An internal zero has opposite neighbors, so
    /// the variation is unchanged there. At a root of p the first pair
    /// loses one variation if q is positive and gains one if negative.
    /// Reducing p' q modulo p preserves that second sign at the root.
    pub(super) fn compare(&self, x: Element, y: Element) -> Result<Ordering, Error> {
        self.compare_until(x, y, || false)
    }

    pub(super) fn compare_until(
        &self,
        x: Element,
        y: Element,
        stopped: impl Fn() -> bool,
    ) -> Result<Ordering, Error> {
        if stopped() {
            return Err(large());
        }
        if x.0[1..] == y.0[1..] {
            return Ok(x.0[0].cmp(&y.0[0]));
        }
        if let Some(square) = self.extension {
            return self.radical_compare(square, x, y, &stopped);
        }
        let p = &self.polynomial[..=self.degree];
        let q = x.add_scaled(Number::MINUS_ONE, y);
        if let Ok(q) = q.as_ref()
            && let Some(sign) = self.interval_sign(*q)
        {
            return Ok(sign);
        }
        if x.0[2..] == y.0[2..] {
            return self.affine_sign(x, y);
        }
        let small = || {
            let q = q?;
            let mut dp = Element::ZERO;
            dp.0[..self.degree].copy_from_slice(&derivative(p)?);
            let seq = chain(p, self.times(dp, q)?.0.to_vec())?;
            match (variations(&seq, self.left)?, variations(&seq, self.right)?) {
                (a, b) if a == b + 1 => Ok(Ordering::Greater),
                (a, b) if a + 1 == b => Ok(Ordering::Less),
                _ => Err(large()),
            }
        };
        small().or_else(|_| root_order::compare(self, x, y, &stopped))
    }
}

#[cfg(test)]
mod count_tests {
    use super::*;

    #[test]
    fn a_zero_elimination_pivot_cannot_certify_a_strict_sign() {
        // (1-x)²(1+x²) ± εx⁴. The zero and negative perturbations
        // have a real zero. The positive perturbation has none.
        let mut p = [1, -2, 2, -2, 1].map(Number::integer);
        assert!(Root::strict_sign(&p).is_none());
        let d = 10i128.pow(27);
        p[4] = Number::new(d - 1, d);
        assert!(Root::strict_sign(&p).is_none());
        p[4] = Number::new(d + 1, d);
        assert!(Root::strict_sign(&p).is_some());
        assert_eq!(Root::real_count(&p, &mut 24_576), Some(0));
        assert_eq!(Root::real_count(&p, &mut 0), None);
        let q = p.map(|a| a.negate().unwrap());
        assert!(Root::strict_sign(&q).is_some());
    }

    #[test]
    fn fast_crossing_keeps_the_neighbouring_fraction() {
        // (dx−n)(1+x²). These coordinates have a long run of mediants
        // close to an integer, in both directions and on either sign.
        for (n, d) in [
            (1_000_002, 1_000_003),
            (-1, 200_003),
            (510_007, 1),
            (-495, 247),
        ] {
            let p = [-n, d, -n, d].map(Number::integer);
            let r = Number::new(n, d);
            assert_eq!(Root::crossing(&p, &[], &mut 8192, || false), Some(r));
        }
    }

    #[test]
    fn exact_deflation_must_retain_every_allowed_zero() {
        // x (4099x+1)² (12x²−12x+23). The quadratic is positive.
        let p = [0, 23, 188542, 386343059, -201523236, 201621612].map(|n| Number::new(n, 23));
        let x = Number::new(-1, 4099);
        let y = Number::new(-1, 4098);
        let remove = |cuts: &[Number]| Root::remaining_roots(&p, cuts, &mut 24_576);
        assert_eq!(remove(&[Number::ZERO, x]), Some(0));
        assert_eq!(remove(&[x, x, y]), Some(1));
        assert_eq!(remove(&[Number::ZERO, y]), Some(1));
        assert_eq!(Root::remaining_roots(&p, &[Number::ZERO, x], &mut 0), None);
    }

    #[test]
    fn only_distinct_excluded_zeros_count() {
        let p = [0, 0, 2, -3, 1].map(Number::integer); // x²(x−1)(x−2)
        for (excluded, expected) in [(&[0, 0, -1, 3][..], 2), (&[1, 2, 1, 2], 1), (&[2, 0, 1], 0)] {
            let cuts: Vec<_> = excluded.iter().copied().map(Number::integer).collect();
            assert_eq!(
                Root::remaining_roots(&p, &cuts, &mut 24_576),
                Some(expected)
            );
        }
    }

    #[test]
    fn a_rational_crossing_must_satisfy_the_original_equation() {
        // (37x−13)²(x²+1), expanded so the root is not explicit.
        let p = [169, -962, 1538, -962, 1369].map(Number::integer);
        let x = Number::new(13, 37);
        assert_eq!(Root::crossing(&p, &[], &mut 8192, || false), Some(x));
        assert_eq!(Root::crossing(&p, &[x], &mut 8192, || false), None);
        assert_eq!(Root::crossing(&p, &[], &mut 0, || false), None);
        assert_eq!(Root::crossing(&p, &[], &mut 8192, || true), None);
        let p = [-2, 0, 0, 1].map(Number::integer);
        assert_eq!(Root::crossing(&p, &[], &mut 8192, || false), None);
    }

    #[test]
    fn counts_distinct_real_roots_and_ignores_multiplicity() {
        let cases: &[(&[i128], usize)] = &[
            (&[1, 0, 3, 0, 3, 0, 1], 0),       // (x²+1)³
            (&[16, 32, 40, 40, 25, 8, 1], 1),  // (x+2)⁴(x²+1)
            (&[4, 0, 0, 0, -3, 0, 1], 2),      // (x²−2)²(x²+1)
            (&[0, -8, 0, 12, 0, -6, 0, 1], 3), // x(x²−2)³
            (&[0, 0, 0, 0, 0, 1], 1),          // x⁵
        ];
        for &(terms, expected) in cases {
            for sign in [-1, 1] {
                let p: Vec<_> = terms.iter().map(|&v| Number::new(sign * v, 3)).collect();
                assert_eq!(Root::real_count(&p, &mut 24_576), Some(expected));
                assert_eq!(Root::real_count(&p, &mut 0), None);
            }
        }
        // A positive diagonal proves that the first polynomial has
        // no zero. The opposite constant forces a derivative whose
        // leading coefficient exceeds the checked arithmetic limit.
        let p = [Number::ONE, Number::ZERO, Number::integer(i128::MAX)];
        assert_eq!(Root::real_count(&p, &mut 24_576), Some(0));
        let p = [Number::MINUS_ONE, Number::ZERO, Number::integer(i128::MAX)];
        assert_eq!(Root::real_count(&p, &mut 24_576), None);
        assert_eq!(Root::real_count(&[Number::ZERO], &mut 24_576), None);
    }
}
