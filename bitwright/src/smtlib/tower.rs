//! A second square root for a model whose values share a single real
//! quadratic field. Both generators are positive. Each adjunction must
//! be proved independent before coefficient equality or division is valid.

use super::{Error, Field, Number, Scalar};
use core::cmp::Ordering;

#[derive(Clone, Copy, Debug)]
pub(super) struct Tower {
    base: Field,
    extra: Option<Scalar>,
}

// u + v*s, where u and v have the form a + b*r, r²=d and s²=extra.
// Without an extra generator v is always zero.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct Value {
    u: Scalar,
    v: Scalar,
}

impl Value {
    pub(super) const ZERO: Self = Self::low(Scalar::ZERO);
    pub(super) const ONE: Self = Self::low(Scalar::ONE);
    const SECOND: Self = Self {
        u: Scalar::ZERO,
        v: Scalar::ONE,
    };

    pub(super) const fn low(u: Scalar) -> Self {
        Self { u, v: Scalar::ZERO }
    }

    pub(super) const fn rational(x: Number) -> Self {
        Self::low(Scalar::rational(x))
    }

    pub(super) fn as_rational(self) -> Option<Number> {
        (self.v == Scalar::ZERO && self.u.b == Number::ZERO).then_some(self.u.a)
    }

    pub(super) fn coefficients(self) -> [Number; 4] {
        [self.u.a, self.u.b, self.v.a, self.v.b]
    }

    pub(super) fn basis(i: usize) -> Self {
        const R: Scalar = Scalar {
            a: Number::ZERO,
            b: Number::ONE,
        };
        [
            Self::low(R),
            Self::SECOND,
            Self {
                u: Scalar::ZERO,
                v: R,
            },
        ][i]
    }

    pub(super) fn plus(self, other: Self) -> Result<Self, Error> {
        Ok(Self {
            u: self.u.plus(other.u)?,
            v: self.v.plus(other.v)?,
        })
    }

    pub(super) fn add_scaled(self, k: Number, other: Self) -> Result<Self, Error> {
        Ok(Self {
            u: self.u.add_scaled(k, other.u)?,
            v: if other.v == Scalar::ZERO {
                self.v
            } else {
                self.v.add_scaled(k, other.v)?
            },
        })
    }

    pub(super) fn negate(self) -> Result<Self, Error> {
        Ok(Self {
            u: self.u.negate()?,
            v: self.v.negate()?,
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
}

impl Tower {
    pub(super) fn simple(base: Field) -> Self {
        Self { base, extra: None }
    }

    pub(super) fn is_extended(self) -> bool {
        self.extra.is_some()
    }

    fn extra(self) -> Scalar {
        self.extra
            .expect("nonzero second coefficient needs a second generator")
    }

    pub(super) fn times(self, x: Value, y: Value) -> Result<Value, Error> {
        let f = self.base;
        let mut u = f.times(x.u, y.u)?;
        if x.v == Scalar::ZERO && y.v == Scalar::ZERO {
            return Ok(Value::low(u));
        }
        let v = f.times(x.u, y.v)?.plus(f.times(x.v, y.u)?)?;
        if x.v != Scalar::ZERO && y.v != Scalar::ZERO {
            u = u.plus(f.times(f.times(x.v, y.v)?, self.extra())?)?;
        }
        Ok(Value { u, v })
    }

    fn norm(self, x: Value) -> Result<Scalar, Error> {
        let f = self.base;
        let second = f.times(self.extra(), f.times(x.v, x.v)?)?;
        f.times(x.u, x.u)?.add_scaled(Number::MINUS_ONE, second)
    }

    // Division by zero is interpreted by the model before this call.
    pub(super) fn divide(self, x: Value, y: Value) -> Result<Value, Error> {
        let f = self.base;
        if y.v == Scalar::ZERO {
            return Ok(Value {
                u: f.divide(x.u, y.u)?,
                v: f.divide(x.v, y.u)?,
            });
        }
        if x == Value::ZERO {
            return Ok(x);
        }
        if x == y {
            return Ok(Value::ONE);
        }
        if y.u == Scalar::ZERO {
            return Ok(Value {
                u: f.divide(x.v, y.v)?,
                v: f.divide(f.divide(x.u, y.v)?, self.extra())?,
            });
        }
        let norm = self.norm(y)?;
        let p = self.times(
            x,
            Value {
                u: y.u,
                v: y.v.negate()?,
            },
        )?;
        Ok(Value {
            u: f.divide(p.u, norm)?,
            v: f.divide(p.v, norm)?,
        })
    }

    // In the active field, if x=(p+q*s)² then norm(x)=(p²-Dq²)²
    // and 2p²=u±sqrt(norm(x)). When v=0 a root can also be q*s.
    fn square_root(self, x: Value) -> Option<Value> {
        let f = self.base;
        if x.v == Scalar::ZERO {
            if let Some(u) = f.square_root(x.u) {
                return Some(Value::low(u));
            }
            return Some(Value {
                u: Scalar::ZERO,
                v: f.square_root(f.divide(x.u, self.extra?).ok()?)?,
            });
        }
        let norm = f.square_root(self.norm(x).ok()?)?;
        [Number::ONE, Number::MINUS_ONE]
            .into_iter()
            .find_map(|sign| {
                let square = x.u.add_scaled(sign, norm).ok()?;
                let u = f.square_root(Scalar::ZERO.add_scaled(Number::new(1, 2), square).ok()?)?;
                let v = f.divide(x.v, u.plus(u).ok()?).ok()?;
                let y = Value { u, v };
                if self.times(y, y).ok()? != x {
                    return None;
                }
                if self.compare(y, Value::ZERO).is_lt() {
                    y.negate().ok()
                } else {
                    Some(y)
                }
            })
    }

    // Bounded witness construction only. An unavailable or overflowing
    // square root never certifies that a real equation has no solution.
    pub(super) fn root(self, x: Value) -> Option<(Self, Value)> {
        if let Some(y) = self.square_root(x) {
            return (self.times(y, y).ok()? == x).then_some((self, y));
        }
        if self.extra.is_some() || x.v != Scalar::ZERO || !self.base.independent(x.u) {
            return None;
        }
        Some((
            Self {
                base: self.base,
                extra: Some(x.u),
            },
            Value::SECOND,
        ))
    }

    pub(super) fn compare(self, x: Value, y: Value) -> Ordering {
        let f = self.base;
        let a = f.compare(x.u, y.u);
        let b = f.compare(x.v, y.v);
        if a == Ordering::Equal {
            return b;
        }
        if b == Ordering::Equal || a == b {
            return a;
        }
        let d = self.extra();
        let small = || {
            let p = x.u.add_scaled(Number::MINUS_ONE, y.u).ok()?;
            let q = x.v.add_scaled(Number::MINUS_ONE, y.v).ok()?;
            Some(f.compare(f.times(p, p).ok()?, f.times(d, f.times(q, q).ok()?).ok()?))
        };
        let order = small().unwrap_or_else(|| wide::order(x, y, f.radicand(), d));
        debug_assert_ne!(order, Ordering::Equal);
        if order.is_gt() { a } else { b }
    }
}

// Cold exact comparison when even subtracting the coordinates may overflow.
// Compute a fixed integer polynomial with signed 5120-bit intermediates.
mod wide {
    use super::{Number, Ordering, Scalar, Value};
    type Int = super::super::signed::Signed<80>;

    #[cold]
    pub(super) fn order(x: Value, y: Value, d: Number, extra: Scalar) -> Ordering {
        let z = Int::from;
        // Put both differences p=a+b*r and q=c+e*r over the same
        // positive denominator. Each scaled numerator has <2^1017
        // magnitude (255 bits plus three pairs of i128 denominators).
        let xs = x.coefficients();
        let ys = y.coefficients();
        let [a, b, c, e] = [0, 1, 2, 3].map(|i| {
            let u = xs[i];
            let v = ys[i];
            let mut w = z(u.num).mul(z(v.den)).diff(z(v.num).mul(z(u.den)));
            for j in 0..4 {
                if j != i {
                    w = w.mul(z(xs[j].den)).mul(z(ys[j].den));
                }
            }
            w
        });
        // r²=m/n, extra=(s+t*r)/j. Expand n*j*(p²-extra*q²)
        // as P+Q*r. Each coefficient has magnitude below 2^2418.
        let (m, n) = (z(d.num), z(d.den));
        let s = z(extra.a.num).mul(z(extra.b.den));
        let t = z(extra.b.num).mul(z(extra.a.den));
        let j = z(extra.a.den).mul(z(extra.b.den));
        let square = |u: Int, v: Int| (u.mul(u).mul(n).sum(v.mul(v).mul(m)), u.mul(v).mul(z(2)));
        let (a, b) = square(a, b);
        let (c, e) = square(c, e);
        let p = j.mul(a).diff(s.mul(c)).diff(t.mul(e).mul(m));
        let q = j.mul(b).mul(n).diff(s.mul(e).mul(n)).diff(t.mul(c));
        let (u, v) = (p.sign(), q.sign());
        if u == Ordering::Equal {
            return v;
        }
        if v == Ordering::Equal || u == v {
            return u;
        }
        // |P²*n-Q²*m| < 2^4964. Truncation to N limbs is exact.
        match p.mul(p).mul(n).diff(q.mul(q).mul(m)).sign() {
            Ordering::Less => v,
            Ordering::Greater => u,
            Ordering::Equal => Ordering::Equal,
        }
    }
}
