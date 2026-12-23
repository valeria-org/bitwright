//! A quadratic extension of an odd-degree real field, for mixed
//! models that cannot fit a single product generator. In a field of
//! odd degree, an irrational square root of a rational cannot belong
//! to the field, since an intermediate quadratic would divide its
//! degree. Thus a + b*sqrt(d) has unique coordinates over this field.
//! The positive square root is fixed in each embedding.

use super::super::{Field, Scalar};
use super::{Element, Error, Number, Ordering, Root, large};

fn quadratic(a: Element, b: Element) -> Option<Scalar> {
    Some(Scalar {
        a: a.as_rational()?,
        b: b.as_rational()?,
    })
}

impl Root {
    pub(in super::super) fn with_radical(
        p: &[Number],
        d: Number,
        room: &mut usize,
        stopped: impl Fn() -> bool,
    ) -> Option<Vec<(Self, Element, Element)>> {
        if stopped() || !matches!(p.len(), 4 | 6) || p[0].num == 0 {
            return None;
        }
        let square = Field::new(d)?;
        let n = p.len() - 1;
        if p[n].num == 0 {
            return None;
        }
        *room = room.checked_sub(128 + 16 * n * n)?;
        let mut polynomial = p.to_vec();
        let mut scale = Number::ONE;
        if p[1..n].iter().all(|c| c.num == 0) {
            // Isolate t in x = scale*t. Only exact dyadic changes of
            // variables are used. Certification is on the new polynomial.
            let c = p[0].divide(p[n]).ok()?;
            let k = (c.num.unsigned_abs().ilog2() as i32 - c.den.ilog2() as i32) / n as i32;
            scale = if k < 0 {
                Number::new(1, 1i128 << -k)
            } else {
                Number::integer(1i128 << k)
            };
            polynomial[0] = (0..n).try_fold(c, |a, _| a.divide(scale).ok())?;
            polynomial[n] = Number::ONE;
        }
        let odd = Self::isolate(polynomial, room)?;
        let x = Element::ZERO.add_scaled(scale, Element::basis(0)).ok()?;
        let y = Element::basis(n - 1);
        let mut out = Vec::new();
        for mut root in odd {
            if stopped() {
                return None;
            }
            *room = room.checked_sub(8 * n * n)?;
            root.extension = Some(square);
            out.push((root, x, y));
            out.push((root, x, y.negate().ok()?));
        }
        Some(out)
    }

    // A further rational square may use this very same quadratic
    // extension. Field::root checks the ratio of the two radicands.
    pub(in super::super) fn companion_root(&self, x: Element) -> Option<Element> {
        let v = self.extension?.root(x.as_rational()?)?;
        Some(self.join(Element::rational(v.a), Element::rational(v.b)))
    }

    fn base(&self) -> Self {
        Self {
            extension: None,
            ..*self
        }
    }

    // The existing ten slots hold two blocks of n coefficients each.
    fn parts(&self, x: Element) -> (Element, Element) {
        let n = self.degree;
        let mut a = Element::ZERO;
        let mut b = Element::ZERO;
        a.0[..n].copy_from_slice(&x.0[..n]);
        b.0[..n].copy_from_slice(&x.0[n..2 * n]);
        (a, b)
    }

    fn join(&self, mut a: Element, b: Element) -> Element {
        let n = self.degree;
        a.0[n..2 * n].copy_from_slice(&b.0[..n]);
        a
    }

    pub(super) fn radical_times(
        &self,
        square: Field,
        x: Element,
        y: Element,
    ) -> Result<Element, Error> {
        if let Some(k) = x.as_rational() {
            return Element::ZERO.add_scaled(k, y);
        }
        if let Some(k) = y.as_rational() {
            return Element::ZERO.add_scaled(k, x);
        }
        let (a, b) = self.parts(x);
        let (c, e) = self.parts(y);
        if let (Some(u), Some(v)) = (quadratic(a, b), quadratic(c, e)) {
            let w = square.times(u, v)?;
            return Ok(self.join(Element::rational(w.a), Element::rational(w.b)));
        }
        let base = self.base();
        let product = |u, v| {
            if u == Element::ZERO || v == Element::ZERO {
                Ok(Element::ZERO)
            } else {
                base.times(u, v)
            }
        };
        let low = product(a, c)?.add_scaled(square.radicand(), product(b, e)?)?;
        let high = product(a, e)?.add_scaled(Number::ONE, product(b, c)?)?;
        Ok(self.join(low, high))
    }

    pub(super) fn radical_divide(
        &self,
        square: Field,
        x: Element,
        y: Element,
    ) -> Result<Element, Error> {
        // Rational denominators, including zero, were handled by the caller.
        if x == y {
            return Ok(Element::rational(Number::ONE));
        }
        if x == Element::ZERO {
            return Ok(x);
        }
        let (a, b) = self.parts(x);
        let (c, e) = self.parts(y);
        if let (Some(u), Some(v)) = (quadratic(a, b), quadratic(c, e)) {
            let w = square.divide(u, v)?;
            return Ok(self.join(Element::rational(w.a), Element::rational(w.b)));
        }
        let base = self.base();
        if e == Element::ZERO {
            return Ok(self.join(base.divide(a, c)?, base.divide(b, c)?));
        }
        if c == Element::ZERO {
            // (a + b*s)/(e*s) = b/e + (a/e)/d * s. In particular
            // x/(x*s) need not construct the much larger d*x².
            let high = base.divide(a, e)?;
            let d = Element::rational(square.radicand());
            return Ok(self.join(base.divide(b, e)?, base.divide(high, d)?));
        }
        // Multiplication by the conjugate gives a nonzero norm in the
        // base field because the extension is independent.
        let neg = square.radicand().negate()?;
        let norm = base.times(c, c)?.add_scaled(neg, base.times(e, e)?)?;
        // A rational multiple of the norm divided by its generator is
        // the same multiple of the conjugate. A matrix solve can overflow
        // even when these coordinates fit. Verify proportionality exactly.
        if b == Element::ZERO
            && let Some(k) = a.rational_ratio(norm)
        {
            return Element::ZERO.add_scaled(k, self.join(c, e.negate()?));
        }
        let low = base.times(a, c)?.add_scaled(neg, base.times(b, e)?)?;
        let high = base
            .times(b, c)?
            .add_scaled(Number::MINUS_ONE, base.times(a, e)?)?;
        Ok(self.join(base.divide(low, norm)?, base.divide(high, norm)?))
    }

    pub(super) fn radical_compare(
        &self,
        square: Field,
        x: Element,
        y: Element,
        stopped: &dyn Fn() -> bool,
    ) -> Result<Ordering, Error> {
        let (a, b) = self.parts(x);
        let (c, e) = self.parts(y);
        if let (Some(u), Some(v)) = (quadratic(a, b), quadratic(c, e)) {
            return Ok(square.compare(u, v));
        }
        let base = self.base();
        let r = base.compare_until(a, c, stopped)?;
        let s = base.compare_until(b, e, stopped)?;
        if r == Ordering::Equal {
            return Ok(s);
        }
        if s == Ordering::Equal || r == s {
            return Ok(r);
        }
        // Only opposed signs require comparing squared magnitudes.
        let u = a.add_scaled(Number::MINUS_ONE, c)?;
        let v = b.add_scaled(Number::MINUS_ONE, e)?;
        let uu = base.times(u, u)?;
        let vv = base.times(v, v)?;
        let d = square.radicand();
        let order = if let Ok(rhs) = Element::ZERO.add_scaled(d, vv) {
            base.compare_until(uu, rhs, stopped)?
        } else {
            base.compare_until(base.divide(uu, Element::rational(d))?, vv, stopped)?
        };
        match order {
            Ordering::Greater => Ok(r),
            Ordering::Less => Ok(s),
            Ordering::Equal => Err(large()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_certified_nontrivial_extensions_are_admitted() {
        let cubic = [-2, 0, 0, 1].map(Number::integer);
        let d = Number::integer(3);
        let fresh = 100_000;
        for r in [
            Number::ZERO,
            Number::MINUS_ONE,
            Number::new(4, 9),
            Number::integer(16),
        ] {
            let mut room = fresh;
            assert!(Root::with_radical(&cubic, r, &mut room, || false).is_none());
        }
        for p in [
            &[-2, 0, 1][..],
            &[-2, 0, 0, 0, 1],
            &[0, -2, 0, 1],
            &[-2, 0, 0, 0],
            &[-8, 0, 0, 1],
            &[-32, 0, 0, 0, 0, 1],
        ] {
            let p: Vec<_> = p.iter().copied().map(Number::integer).collect();
            let mut room = fresh;
            assert!(Root::with_radical(&p, d, &mut room, || false).is_none());
        }
        let mut room = 1;
        assert!(Root::with_radical(&cubic, d, &mut room, || false).is_none());
        let mut room = fresh;
        assert!(Root::with_radical(&cubic, d, &mut room, || true).is_none());
        assert_eq!(room, fresh);
    }

    #[test]
    fn all_conjugates_keep_independent_coordinates() -> Result<(), Error> {
        let cubic = [-1, -3, 0, 1].map(Number::integer);
        let d = Number::new(3, 2);
        let mut room = 100_000;
        let points = Root::with_radical(&cubic, d, &mut room, || false).expect("certified roots");
        assert_eq!(points.len(), 6);
        let one = Element::rational(Number::ONE);
        for (f, x, y) in points {
            assert!(f.compare_until(x, y, || true).is_err());
            assert!(f.divide(x, Element::ZERO).is_err());
            assert_eq!(f.times(y, y)?, Element::rational(d));
            assert_eq!(
                f.times(f.times(x, x)?, x)?,
                one.add_scaled(Number::integer(3), x)?
            );
            let sum = x.add_scaled(Number::ONE, y)?;
            let difference = x.add_scaled(Number::MINUS_ONE, y)?;
            assert_eq!(f.compare(sum, x)?, f.compare(y, Element::ZERO)?);
            assert_ne!(f.compare(x, y)?, Ordering::Equal);
            let quotient = f.divide(difference, sum)?;
            assert_eq!(f.times(quotient, sum)?, difference);
            assert_eq!(f.divide(sum, sum)?, one);
            assert_eq!(f.divide(Element::ZERO, sum)?, Element::ZERO);
        }
        Ok(())
    }
}
