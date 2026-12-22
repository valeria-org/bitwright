//! Reduced, checked rational arithmetic for constants, tableau entries and models.

use super::{Error, large};
use core::cmp::Ordering;

fn small_gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub(super) fn gcd(mut a: i128, mut b: i128) -> i128 {
    if (a as u128 | b as u128) <= u64::MAX as u128 {
        return small_gcd(a as u64, b as u64) as i128;
    }
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct Number {
    pub(super) num: i128,
    pub(super) den: i128,
}

impl Default for Number {
    fn default() -> Self {
        Self::integer(0)
    }
}

impl Number {
    pub(super) const ZERO: Self = Self::integer(0);
    pub(super) const ONE: Self = Self::integer(1);
    pub(super) const MINUS_ONE: Self = Self::integer(-1);

    pub(super) fn floor(self) -> i128 {
        self.num.div_euclid(self.den)
    }

    /// Two products of 31-bit magnitudes, even added, fit in i64.
    /// Most tableau operations can therefore reduce with hardware
    /// integer division. Larger operands retain checked i128 arithmetic.
    fn small_pair(self, b: Self) -> bool {
        (self.num.unsigned_abs() | self.den as u128 | b.num.unsigned_abs() | b.den as u128)
            <= i32::MAX as u128
    }

    fn reduce_small(num: i64, den: i64) -> Self {
        if den == 1 || num == 0 {
            return Self::integer(num as i128);
        }
        let d = small_gcd(num.unsigned_abs(), den as u64) as i64;
        Self {
            num: (num / d) as i128,
            den: (den / d) as i128,
        }
    }

    pub(super) fn times(self, b: Self) -> Result<Self, Error> {
        if self.num == 0 || b.num == 0 {
            return Ok(Self::ZERO);
        }
        if b == Self::ONE {
            return Ok(self);
        }
        if self == Self::ONE {
            return Ok(b);
        }
        if self.den == 1 && b.den == 1 {
            return Ok(Self::integer(
                self.num.checked_mul(b.num).ok_or_else(large)?,
            ));
        }
        if b == Self::MINUS_ONE {
            return self.negate();
        }
        if self == Self::MINUS_ONE {
            return b.negate();
        }
        if self.small_pair(b) {
            return Ok(Self::reduce_small(
                self.num as i64 * b.num as i64,
                self.den as i64 * b.den as i64,
            ));
        }
        let g = gcd(self.num.rem_euclid(b.den), b.den);
        let h = gcd(b.num.rem_euclid(self.den), self.den);
        let num = (self.num / g).checked_mul(b.num / h).ok_or_else(large)?;
        let den = (self.den / h).checked_mul(b.den / g).ok_or_else(large)?;
        Ok(Self { num, den })
    }

    pub(super) const fn integer(num: i128) -> Self {
        Self { num, den: 1 }
    }

    pub(super) fn new(num: i128, den: i128) -> Self {
        debug_assert!(den > 0);
        if den == 1 || num == 0 {
            return Self::integer(num);
        }
        if (num.unsigned_abs() | den as u128) <= i64::MAX as u128 {
            return Self::reduce_small(num as i64, den as i64);
        }
        let divisor = gcd(num.rem_euclid(den), den);
        Self {
            num: num / divisor,
            den: den / divisor,
        }
    }

    pub(super) fn parse(text: &str, real: bool) -> Result<Self, Error> {
        let digits = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit());
        if digits(text) {
            return Ok(Self::integer(text.parse().map_err(|_| large())?));
        }
        if real
            && let Some((whole, fraction)) = text.split_once('.')
            && digits(whole)
            && digits(fraction)
        {
            let frac = fraction.trim_end_matches('0');
            let places = u32::try_from(frac.len()).map_err(|_| large())?;
            let den = 10i128.checked_pow(places).ok_or_else(large)?;
            let num = format!("{whole}{frac}").parse().map_err(|_| large())?;
            return Ok(Self::new(num, den));
        }
        Err(Error::Unsupported("expected a numeric literal".into()))
    }

    pub(super) fn negate(self) -> Result<Self, Error> {
        Ok(Self {
            num: self.num.checked_neg().ok_or_else(large)?,
            ..self
        })
    }

    /// Compute self + a*b with a single reduction for small entries.
    /// Two products of three magnitudes below 2^20 fit in signed 64 bits.
    #[inline]
    pub(super) fn add_product(self, a: Self, b: Self) -> Result<Self, Error> {
        if self.den == 1 && a.den == 1 && b.den == 1 {
            return Ok(Self::integer(
                a.num
                    .checked_mul(b.num)
                    .and_then(|x| x.checked_add(self.num))
                    .ok_or_else(large)?,
            ));
        }
        if (self.num.unsigned_abs()
            | self.den as u128
            | a.num.unsigned_abs()
            | a.den as u128
            | b.num.unsigned_abs()
            | b.den as u128)
            < (1 << 20)
        {
            let d = a.den as i64 * b.den as i64;
            return Ok(Self::reduce_small(
                self.num as i64 * d + a.num as i64 * b.num as i64 * self.den as i64,
                self.den as i64 * d,
            ));
        }
        self.plus(a.times(b)?)
    }

    pub(super) fn plus(self, b: Self) -> Result<Self, Error> {
        if self.den == b.den {
            return Ok(Self::new(
                self.num.checked_add(b.num).ok_or_else(large)?,
                self.den,
            ));
        }
        if self.num == 0 {
            return Ok(b);
        }
        if b.num == 0 {
            return Ok(self);
        }
        if self.small_pair(b) {
            return Ok(Self::reduce_small(
                self.num as i64 * b.den as i64 + b.num as i64 * self.den as i64,
                self.den as i64 * b.den as i64,
            ));
        }
        let g = gcd(self.den, b.den);
        let denom = self.den.checked_mul(b.den / g).ok_or_else(large)?;
        let x = self.num.checked_mul(b.den / g).ok_or_else(large)?;
        let y = b.num.checked_mul(self.den / g).ok_or_else(large)?;
        Ok(Self::new(x.checked_add(y).ok_or_else(large)?, denom))
    }

    pub(super) fn divide(self, b: Self) -> Result<Self, Error> {
        if b == Self::ONE {
            return Ok(self);
        }
        if b.num == 0 {
            return Err(Error::Unsupported(
                "zero denominator in a rational constant".into(),
            ));
        }
        self.times(Self {
            num: b.num.signum() * b.den,
            den: b.num.checked_abs().ok_or_else(large)?,
        })
    }

    pub(super) fn text(self, real: bool) -> String {
        let n = self.num.unsigned_abs();
        let body = if !real {
            debug_assert_eq!(self.den, 1);
            n.to_string()
        } else if self.den == 1 {
            format!("{n}.0")
        } else {
            format!("(/ {n}.0 {}.0)", self.den)
        };
        if self.num < 0 {
            format!("(- {body})")
        } else {
            body
        }
    }

    /// Compare a new get-value term with a model at a possibly unrelated
    /// scale. Euclidean quotients avoid overflowing a cross product.
    fn compare(mut self, mut b: Self) -> Ordering {
        if self.den == b.den {
            return self.num.cmp(&b.num);
        }
        if let (Some(x), Some(y)) = (self.num.checked_mul(b.den), b.num.checked_mul(self.den)) {
            return x.cmp(&y);
        }
        let mut reversed = false;
        loop {
            let order = self.num.div_euclid(self.den).cmp(&b.num.div_euclid(b.den));
            let x = self.num.rem_euclid(self.den);
            let y = b.num.rem_euclid(b.den);
            if order != Ordering::Equal || x == 0 || y == 0 {
                let order = order.then(x.cmp(&y));
                return if reversed { order.reverse() } else { order };
            }
            self = Self {
                num: self.den,
                den: x,
            };
            b = Self { num: b.den, den: y };
            reversed = !reversed;
        }
    }
}

impl Ord for Number {
    fn cmp(&self, b: &Self) -> Ordering {
        self.compare(*b)
    }
}

impl PartialOrd for Number {
    fn partial_cmp(&self, b: &Self) -> Option<Ordering> {
        Some(self.cmp(b))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    #[test]
    fn short_rational_arithmetic_agrees_with_full_width_products() {
        let mut r = Rng(591849);
        for bits in [4, 16, 30, 31, 32, 55, 61] {
            let n = 1u64 << bits;
            for _ in 0..2000 {
                let mut value =
                    || Number::new(r.below(2 * n) as i128 - n as i128, r.below(n) as i128 + 1);
                let (x, y) = (value(), value());
                if bits <= 32 {
                    let z = value();
                    assert_eq!(
                        z.add_product(x, y).unwrap(),
                        z.plus(x.times(y).unwrap()).unwrap()
                    );
                }
                assert_eq!(
                    x.times(y).unwrap(),
                    Number::new(x.num * y.num, x.den * y.den)
                );
                assert_eq!(
                    x.plus(y).unwrap(),
                    Number::new(x.num * y.den + y.num * x.den, x.den * y.den)
                );
                assert_eq!(x.cmp(&y), (x.num * y.den).cmp(&(y.num * x.den)));
                if y.num != 0 {
                    assert_eq!(
                        x.divide(y).unwrap(),
                        Number::new(x.num * y.den * y.num.signum(), x.den * y.num.abs())
                    );
                }
            }
        }
        let huge = Number::new(i128::MAX - 1, i128::MAX);
        assert!(huge > Number::new(i128::MAX - 2, i128::MAX - 1));
        assert_eq!(huge.divide(huge).unwrap(), Number::ONE);
        assert!(Number::integer(i128::MAX).plus(Number::ONE).is_err());
    }
}
