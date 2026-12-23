//! Model arithmetic in one real quadratic extension. The field is chosen
//! once per witness. All coordinates in a witness use the same generator.
//! The cone proof also uses a single field for all its coefficients.
//! Linear search stays rational.

use super::{Error, Number, gcd};
use crate::value::wide::{self, Limbs};
use core::cmp::Ordering;

#[derive(Clone, Copy, Debug)]
pub(super) struct Field {
    d: Number,
}

/// a + b*sqrt(d). With d a positive nonsquare, this representation is
/// unique in its field. Equality and hashing are local to one model.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct Scalar {
    pub(super) a: Number,
    pub(super) b: Number,
}

impl Scalar {
    pub(super) const ZERO: Self = Self::rational(Number::ZERO);
    pub(super) const ONE: Self = Self::rational(Number::ONE);

    pub(super) const fn rational(a: Number) -> Self {
        Self { a, b: Number::ZERO }
    }

    pub(super) fn plus(self, rhs: Self) -> Result<Self, Error> {
        Ok(Self {
            a: self.a.plus(rhs.a)?,
            b: self.b.plus(rhs.b)?,
        })
    }

    pub(super) fn negate(self) -> Result<Self, Error> {
        Ok(Self {
            a: self.a.negate()?,
            b: self.b.negate()?,
        })
    }

    pub(super) fn add_scaled(self, k: Number, other: Self) -> Result<Self, Error> {
        Ok(Self {
            a: self.a.add_product(k, other.a)?,
            b: self.b.add_product(k, other.b)?,
        })
    }

    pub(super) fn row(
        terms: &[(u32, Number)],
        values: &[Self],
        offset: Number,
    ) -> Result<Self, Error> {
        terms.iter().try_fold(Self::rational(offset), |v, &(i, k)| {
            let x = values
                .get(i as usize)
                .ok_or_else(|| Error::Unsupported("missing model coordinate".into()))?;
            v.add_scaled(k, *x)
        })
    }

    fn divide_rational(self, rhs: Number) -> Result<Self, Error> {
        Ok(Self {
            a: self.a.divide(rhs)?,
            b: self.b.divide(rhs)?,
        })
    }
}

fn exact_root(x: i128) -> Option<i128> {
    let s = x.checked_isqrt()?;
    (s * s == x).then_some(s)
}

// sqrt(a*b) can fit even when a*b would not. Divide out the common
// factor, then the two coprime factors must each be perfect squares.
fn root_product(a: i128, b: i128) -> Option<i128> {
    let g = gcd(a, b);
    Some(g * exact_root(a / g)? * exact_root(b / g)?)
}

impl Field {
    pub(super) fn radicand(self) -> Number {
        self.d
    }

    /// Sufficient proof that a positive element is not a square here.
    /// Failing to compute its root can also mean intermediate overflow.
    pub(super) fn independent(self, x: Scalar) -> bool {
        if x.b == Number::ZERO {
            // root uses only exact integer square roots and reduced
            // products whose roots fit whenever the inputs fit.
            return x.a.num > 0 && self.root(x.a).is_none();
        }
        if !self.compare(x, Scalar::ZERO).is_gt() {
            return false;
        }
        let Some(conjugate) = x.b.negate().ok().map(|b| Scalar { a: x.a, b }) else {
            return false;
        };
        if self.compare(conjugate, Scalar::ZERO).is_lt() {
            return true;
        }
        let Ok(norm) = self.times(x, conjugate) else {
            return false;
        };
        let (Some(n), Some(d)) = (exact_root(norm.a.num), exact_root(norm.a.den)) else {
            return true;
        };
        // Any square (u+v√d)² would require one of these to equal u².
        [n, -n].into_iter().all(|t| {
            x.a.plus(Number::new(t, d))
                .and_then(|v| v.times(Number::new(1, 2)))
                .is_ok_and(|v| exact_root(v.num).is_none() || exact_root(v.den).is_none())
        })
    }

    pub(super) fn new(d: Number) -> Option<Self> {
        (d.num > 0 && (exact_root(d.num).is_none() || exact_root(d.den).is_none()))
            .then_some(Self { d })
    }

    /// The nonnegative square root, when representable in this field.
    /// Two nonsquare rationals share a field iff their ratio is a square.
    pub(super) fn root(self, x: Number) -> Option<Scalar> {
        if let (Some(a), Some(b)) = (exact_root(x.num), exact_root(x.den)) {
            return Some(Scalar::rational(Number::new(a, b)));
        }
        if x.num <= 0 {
            return None;
        }
        let g = gcd(x.num, self.d.num);
        let h = gcd(x.den, self.d.den);
        let n = root_product(x.num / g, self.d.den / h)?;
        let d = root_product(x.den / h, self.d.num / g)?;
        Some(Scalar {
            a: Number::ZERO,
            b: Number::new(n, d),
        })
    }

    /// Recover a nonnegative square root in the active field. If
    /// x=(u+v√d)², then norm(x)=(u²-d*v²)² and 2u²=a±sqrt(norm(x)).
    /// Validate the resulting pair before returning it.
    pub(super) fn square_root(self, x: Scalar) -> Option<Scalar> {
        if x.b == Number::ZERO {
            return self.root(x.a);
        }
        if x.a.num <= 0 {
            return None;
        }
        let conjugate = Scalar {
            a: x.a,
            b: x.b.negate().ok()?,
        };
        let norm = self.times(x, conjugate).ok()?.a;
        let t = Number::new(exact_root(norm.num)?, exact_root(norm.den)?);
        [t, t.negate().ok()?].into_iter().find_map(|s| {
            let square = x.a.plus(s).ok()?.times(Number::new(1, 2)).ok()?;
            let u = Number::new(exact_root(square.num)?, exact_root(square.den)?);
            let v = x.b.divide(u).ok()?.times(Number::new(1, 2)).ok()?;
            let r = Scalar { a: u, b: v };
            if self.times(r, r).ok()? != x {
                return None;
            }
            if self.compare(r, Scalar::ZERO).is_lt() {
                r.negate().ok()
            } else {
                Some(r)
            }
        })
    }

    pub(super) fn times(self, x: Scalar, y: Scalar) -> Result<Scalar, Error> {
        if x.b == Number::ZERO {
            return Scalar::ZERO.add_scaled(x.a, y);
        }
        if y.b == Number::ZERO {
            return Scalar::ZERO.add_scaled(y.a, x);
        }
        // Combine the generator square with a coefficient first when
        // the two coefficients alone overflow before cancellation.
        let sum = |a: Number, b: Number, c: Number, e: Number| match a.times(b) {
            Ok(p) => p.add_product(c, e),
            Err(_) => c.times(e)?.add_product(a, b),
        };
        let a = match x.b.times(y.b) {
            Ok(t) => sum(x.a, y.a, t, self.d)?,
            Err(_) => match self.d.times(x.b) {
                Ok(t) => sum(x.a, y.a, t, y.b)?,
                Err(_) => sum(x.a, y.a, self.d.times(y.b)?, x.b)?,
            },
        };
        let b = sum(x.a, y.b, x.b, y.a)?;
        Ok(Scalar { a, b })
    }

    /// The caller handles zero through the current model's total division
    /// interpretation. Every nonzero element has nonzero rational norm.
    pub(super) fn divide(self, x: Scalar, y: Scalar) -> Result<Scalar, Error> {
        if y.b == Number::ZERO {
            return x.divide_rational(y.a);
        }
        if x == y {
            return Ok(Scalar::ONE);
        }
        if x == Scalar::ZERO {
            return Ok(x);
        }
        if y.a == Number::ZERO {
            let a = x.b.divide(y.b)?;
            let b =
                x.a.divide(y.b)
                    .and_then(|v| v.divide(self.d))
                    .or_else(|_| x.a.divide(self.d).and_then(|v| v.divide(y.b)))
                    .or_else(|_| x.a.divide(self.d.times(y.b)?))?;
            return Ok(Scalar { a, b });
        }
        let quotient = |x: Scalar, y: Scalar| {
            let conjugate = Scalar {
                a: y.a,
                b: y.b.negate()?,
            };
            let norm = self.times(y, conjugate)?.a;
            self.times(x, conjugate)
                .and_then(|v| v.divide_rational(norm))
                .or_else(|_| self.times(x.divide_rational(norm)?, conjugate))
                .or_else(|_| self.times(x, conjugate.divide_rational(norm)?))
        };
        // A common rational scaling can avoid a large norm.
        quotient(x, y).or_else(|err| {
            for k in [y.a, y.b] {
                if k != Number::ONE
                    && k != Number::MINUS_ONE
                    && let (Ok(u), Ok(v)) = (x.divide_rational(k), y.divide_rational(k))
                    && let Ok(q) = quotient(u, v)
                {
                    return Ok(q);
                }
            }
            Err(err)
        })
    }

    /// Compare the two differences by sign first. Only opposing signs
    /// require comparing squared magnitudes. No subtraction has to fit
    /// in a Number, even when both operands are near the i128 limits.
    pub(super) fn compare(self, x: Scalar, y: Scalar) -> Ordering {
        let r = x.a.cmp(&y.a);
        let s = x.b.cmp(&y.b);
        if r == Ordering::Equal {
            return s;
        }
        if s == Ordering::Equal || r == s {
            return r;
        }
        let small = |a: Number, b: Number, c: Number, e: Number, k: i128| {
            let u = a
                .num
                .checked_mul(b.den)?
                .checked_sub(b.num.checked_mul(a.den)?)?
                .checked_mul(c.den)?
                .checked_mul(e.den)?
                .unsigned_abs();
            u.checked_mul(u)?.checked_mul(k as u128)
        };
        let order = match (
            small(x.a, y.a, x.b, y.b, self.d.den),
            small(x.b, y.b, x.a, y.a, self.d.num),
        ) {
            (Some(p), Some(q)) => p.cmp(&q),
            _ => wide_order(x, y, self.d),
        };
        debug_assert_ne!(order, Ordering::Equal);
        if order == Ordering::Greater { r } else { s }
    }
}

// The numerator of a-b uses at most 255 magnitude bits. Clearing the
// other difference's denominators takes it to at most 509. Its square
// times a positive i128 fits in 1145 bits, or 18 unsigned limbs.
#[cold]
fn wide_order(x: Scalar, y: Scalar, d: Number) -> Ordering {
    fn limbs(n: i128) -> Limbs {
        let mut a = [0; wide::MAX_LIMBS];
        a[0] = n as u64;
        a[1] = (n >> 64) as u64;
        wide::sext(&a, 128, 512)
    }

    fn side(a: Number, b: Number, c: Number, e: Number, k: i128) -> [u64; 18] {
        let p = wide::mul(512, &limbs(a.num), &limbs(b.den));
        let q = wide::mul(512, &limbs(b.num), &limbs(a.den));
        let diff = if a > b {
            wide::sub(512, &p, &q)
        } else {
            wide::sub(512, &q, &p)
        };
        let t = wide::mul(512, &diff, &wide::mul(512, &limbs(c.den), &limbs(e.den)));
        let lo = wide::mul(512, &t, &t);
        let hi = wide::umulhi(512, &t, &t);
        let mut out = [0u64; 18];
        for (i, u) in [k as u64, (k >> 64) as u64].into_iter().enumerate() {
            let mut carry = 0u128;
            for (j, &v) in lo[..8].iter().chain(&hi[..8]).enumerate() {
                let w = u128::from(u) * u128::from(v) + u128::from(out[i + j]) + carry;
                out[i + j] = w as u64;
                carry = w >> 64;
            }
            out[i + 16] = carry as u64;
        }
        out.reverse();
        out
    }

    side(x.a, y.a, x.b, y.b, d.den).cmp(&side(x.b, y.b, x.a, y.a, d.num))
}
