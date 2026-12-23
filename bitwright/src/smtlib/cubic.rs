//! Exact real cube roots of small rationals in one certified extension.
//! The number of independent generators is capped at two. Dependent
//! radicals reuse the same basis, including negative and repeated roots.

use super::{Element, Number, Root};

fn integer_cube(n: u128) -> Option<i128> {
    // Every i128 magnitude is below 2^129. The upper endpoint can
    // saturate in u128 without affecting the comparison with n.
    let (mut l, mut r) = (0u128, 1u128 << 43);
    while l + 1 < r {
        let m = (l + r) / 2;
        if m.saturating_pow(3) <= n {
            l = m;
        } else {
            r = m;
        }
    }
    (l.checked_pow(3)? == n).then_some(l as i128)
}

// Number is reduced with a positive denominator.
fn rational_cube(q: Number) -> Option<Number> {
    Some(Number::new(
        q.num.signum() * integer_cube(q.num.unsigned_abs())?,
        integer_cube(q.den as u128)?,
    ))
}

#[derive(Default)]
struct Generators {
    a: Option<Number>,
    b: Option<Number>,
}

impl Generators {
    // Write cbrt(q) as k * cbrt(a)^i * cbrt(b)^j if possible. All
    // ratio operations must succeed before we can add a new generator.
    fn coordinate(&mut self, q: Number) -> Option<(Number, usize, usize)> {
        let mut r = Number::ONE;
        for i in 0..=2 {
            if i != 0 {
                let Some(a) = self.a else { break };
                r = r.times(a).ok()?;
            }
            let mut s = r;
            for j in 0..=2 {
                if j != 0 {
                    let Some(b) = self.b else { break };
                    s = s.times(b).ok()?;
                }
                if let Some(k) = rational_cube(q.divide(s).ok()?) {
                    return Some((k, i, j));
                }
            }
        }
        let d = q.num.checked_abs()?;
        if d > 64 || q.den > 64 {
            return None;
        }
        let x = Number::new(d, q.den);
        let sign = Number::integer(q.num.signum());
        if self.a.is_none() {
            self.a = Some(x);
            Some((sign, 1, 0))
        } else if self.b.is_none() {
            self.b = Some(x);
            Some((sign, 0, 1))
        } else {
            None
        }
    }

    // Let u^3=a>0 be a noncube. Then u has degree three. If
    // v=A+B*u+C*u^2 has rational cube, at most one coefficient is
    // nonzero. For A=0 this follows from the u and u^2 coefficients
    // of v^3. Otherwise set r=B*u/A, s=C*u^2/A. The two coefficients,
    // rescaled, give r+r^2*s+s^2 = s+r^2+r*s^2 = 0. Subtraction gives
    // (r-s)(1-r)(1-s)=0. Irrationality of u and u^2 rules out r=1
    // and s=1, and permits r=s only when B=C=0. Thus b, b/a and b/a^2
    // being noncubes proves that X^3-b has no root in Q(u). A cubic
    // without a root is irreducible, so adjoining v gives degree nine.
    fn field(&self, room: &mut usize) -> Option<Root> {
        let a = self.a?;
        let polynomial = if let Some(b) = self.b {
            // With t=u+v, c=a+b, t^3-c=3uvt. Since t>0 and
            // u-v = 3(a-b)t/(2t^3+c), both u and v belong to Q(t).
            // Hence t has degree nine. Its monic annihilator
            // (T^3-c)^3-27abT^3 is its irreducible polynomial.
            let c = a.plus(b).ok()?;
            let d = c.times(c).ok()?;
            let mut p = vec![Number::ZERO; 10];
            p[0] = d.times(c).ok()?.negate().ok()?;
            p[3] = d
                .times(Number::integer(3))
                .ok()?
                .add_product(Number::integer(-27), a.times(b).ok()?)
                .ok()?;
            p[6] = c.times(Number::integer(-3)).ok()?;
            p[9] = Number::ONE;
            p
        } else {
            vec![a.negate().ok()?, Number::ZERO, Number::ZERO, Number::ONE]
        };
        let roots = Root::from_irreducible(polynomial, room)?;
        let [f] = roots.as_slice() else { return None };
        Some(*f)
    }

    fn values(&self, f: &Root) -> Option<[Element; 2]> {
        let t = Element::basis(0);
        let Some(b) = self.b else {
            return Some([t, Element::ZERO]);
        };
        let a = self.a?;
        let k = a
            .plus(b.negate().ok()?)
            .ok()?
            .times(Number::integer(3))
            .ok()?;
        let num = Element::ZERO.add_scaled(k, t).ok()?;
        let den = Element::rational(a.plus(b).ok()?)
            .add_scaled(Number::integer(2), Element::basis(2))
            .ok()?;
        let diff = f.divide(num, den).ok()?;
        let half = Number::new(1, 2);
        let h = Element::ZERO.add_scaled(half, t).ok()?;
        Some([
            h.add_scaled(half, diff).ok()?,
            h.add_scaled(Number::new(-1, 2), diff).ok()?,
        ])
    }
}

impl Root {
    pub(in super::super) fn cube_roots(
        qs: &[Number],
        room: &mut usize,
        stopped: impl Fn() -> bool,
    ) -> Option<(Option<Self>, Vec<Element>)> {
        if qs.is_empty() || qs.len() > 8 {
            return None;
        }
        *room = room.checked_sub(4096 + qs.len() * 1024)?;
        let mut generators = Generators::default();
        // A large radicand might be a rational cube multiple of
        // a smaller one. Try small representatives before applying the
        // generator cap, then restore the caller's coordinate order.
        let mut order: Vec<_> = (0..qs.len()).collect();
        order.sort_by_key(|&i| qs[i].num.unsigned_abs().max(qs[i].den as u128));
        let mut coords = vec![(Number::ZERO, 0, 0); qs.len()];
        for i in order {
            if stopped() {
                return None;
            }
            coords[i] = generators.coordinate(qs[i])?;
        }
        if generators.a.is_none() {
            return Some((
                None,
                coords
                    .into_iter()
                    .map(|(k, _, _)| Element::rational(k))
                    .collect(),
            ));
        }
        let f = generators.field(room)?;
        if stopped() {
            return None;
        }
        let [u, v] = generators.values(&f)?;
        let powers = |x: Element| Some([Element::rational(Number::ONE), x, f.times(x, x).ok()?]);
        let (a, b) = (powers(u)?, powers(v)?);
        let mut values = Vec::new();
        for ((k, i, j), &q) in coords.into_iter().zip(qs) {
            if stopped() {
                return None;
            }
            let t = if i == 0 {
                b[j]
            } else if j == 0 {
                a[i]
            } else {
                f.times(a[i], b[j]).ok()?
            };
            let x = Element::ZERO.add_scaled(k, t).ok()?;
            if f.times(f.times(x, x).ok()?, x).ok()? != Element::rational(q) {
                return None;
            }
            values.push(x);
        }
        Some((Some(f), values))
    }
}
