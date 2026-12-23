//! Reduced, checked rational arithmetic for constants, tableau entries and models.

use super::{Error, large};
use core::cmp::Ordering;

use crate::value::wide::{self, Limbs};
const W: u16 = 384;
fn extend(n: i128) -> Limbs {
    let mut x = [0; wide::MAX_LIMBS];
    x[0] = n as u64;
    x[1] = (n >> 64) as u64;
    wide::sext(&x, 128, W)
}
/// A comparison can fit the solver even when the value being
/// compared does not. A signed 128-bit product has magnitude at
/// most 2^254 and a row has at most 2^32 distinct variable IDs.
/// Its sum minus the bound fits in the same 384-bit scratch value
/// used for exact rational products.
#[cold]
pub(super) fn integer_order(
    row: &[(u32, Number)],
    values: &[Number],
    bound: Number,
) -> Option<Ordering> {
    if bound.den != 1 {
        return None;
    }
    let mut total = wide::neg(W, &extend(bound.num));
    for &(v, c) in row {
        let x = values.get(v as usize).copied().unwrap_or_default();
        if c.den != 1 || x.den != 1 {
            return None;
        }
        let term = wide::mul(W, &extend(c.num), &extend(x.num));
        total = wide::add(W, &total, &term);
    }
    Some(if wide::is_zero(&total) {
        Ordering::Equal
    } else if total[W as usize / 64 - 1] >> 63 != 0 {
        Ordering::Less
    } else {
        Ordering::Greater
    })
}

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

    /// Compute self + a*b with one reduction when all intermediate
    /// products fit. Two products of three magnitudes below 2^20 fit
    /// in i64. The same calculation fits in i128 below 2^42.
    pub(super) fn add_product(self, a: Self, b: Self) -> Result<Self, Error> {
        self.accumulate(a, b)
    }

    /// Keep the common case inside the tableau's inner elimination
    /// loop. Other callers share the out-of-line entry above.
    #[inline(always)]
    pub(super) fn accumulate(self, a: Self, b: Self) -> Result<Self, Error> {
        if self.den == 1 && a.den == 1 && b.den == 1 {
            return match a.num.checked_mul(b.num) {
                Some(x) => Ok(Self::integer(x.checked_add(self.num).ok_or_else(large)?)),
                None => self.wide_sum(a, b),
            };
        }
        let size = self.num.unsigned_abs()
            | self.den as u128
            | a.num.unsigned_abs()
            | a.den as u128
            | b.num.unsigned_abs()
            | b.den as u128;
        if size < (1 << 20) {
            let d = a.den as i64 * b.den as i64;
            return Ok(Self::reduce_small(
                self.num as i64 * d + a.num as i64 * b.num as i64 * self.den as i64,
                self.den as i64 * d,
            ));
        }
        // Coefficients from the same tableau row often share a
        // denominator. Then each product needs only two factors and
        // two 63-bit products still fit when added.
        if size <= i64::MAX as u128 && self.den == a.den {
            return Ok(Self::new(
                self.num * b.den + a.num * b.num,
                self.den * b.den,
            ));
        }
        if size < (1 << 42) {
            let d = a.den * b.den;
            return Ok(Self::new(
                self.num * d + a.num * b.num * self.den,
                self.den * d,
            ));
        }
        match a.times(b) {
            Ok(product) => self.plus(product),
            Err(_) => self.wide_sum(a, b),
        }
    }

    pub(super) fn plus(self, b: Self) -> Result<Self, Error> {
        if self.den == b.den {
            return match self.num.checked_add(b.num) {
                Some(num) => Ok(Self::new(num, self.den)),
                None if self.den == 1 => Err(large()),
                None => self.wide_sum(b, Self::ONE),
            };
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
        let denom = self.den.checked_mul(b.den / g);
        let x = self.num.checked_mul(b.den / g);
        let y = b.num.checked_mul(self.den / g);
        if let (Some(den), Some(a), Some(c)) = (denom, x, y)
            && let Some(n) = a.checked_add(c)
        {
            return Ok(Self::new(n, den));
        }
        self.wide_sum(b, Self::ONE)
    }

    /// Keep a pivot exact when only the *unreduced* intermediate overflows.
    /// Each numerator product has magnitude at most 2^381, so their sum and
    /// the positive denominator fit in a signed 384-bit temporary. Reduce
    /// before requiring the result to fit the ordinary pair of i128s.
    #[cold]
    fn wide_sum(self, a: Self, b: Self) -> Result<Self, Error> {
        fn product(x: i128, y: i128, z: i128) -> Limbs {
            wide::mul(W, &wide::mul(W, &extend(x), &extend(y)), &extend(z))
        }
        fn reduced(x: &Limbs, g: &Limbs) -> Result<u128, Error> {
            let (q, r) = wide::udivrem(W, x, g);
            debug_assert!(wide::is_zero(&r));
            if q[2..].iter().any(|&v| v != 0) {
                return Err(large());
            }
            Ok(u128::from(q[0]) | (u128::from(q[1]) << 64))
        }
        let x = product(self.num, a.den, b.den);
        let y = product(self.den, a.num, b.num);
        let mut num = wide::add(W, &x, &y);
        if wide::is_zero(&num) {
            return Ok(Self::ZERO);
        }
        let negative = num[W as usize / 64 - 1] >> 63 != 0;
        if negative {
            num = wide::neg(W, &num);
        }
        let den = product(self.den, a.den, b.den);
        let (mut g, mut r) = (num, den);
        while !wide::is_zero(&r) {
            (g, r) = (r, wide::udivrem(W, &g, &r).1);
        }
        let mag = reduced(&num, &g)?;
        let num = if negative && mag == i128::MIN.unsigned_abs() {
            i128::MIN
        } else {
            let signed = i128::try_from(mag).map_err(|_| large())?;
            if negative { -signed } else { signed }
        };
        let den = i128::try_from(reduced(&den, &g)?).map_err(|_| large())?;
        Ok(Self { num, den })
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
        if b.num == i128::MIN {
            // The reciprocal's denominator needs 128 magnitude bits.
            // It can fit only after cancellation with an even numerator.
            if self.num % 2 != 0 {
                return Err(large());
            }
            return Self::new(self.num / 2, self.den).divide(Self {
                num: b.num / 2,
                ..b
            });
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
    fn overflowing_intermediates_reduce_before_narrowing() {
        let m = i128::MAX;
        let lo = Number::integer(i128::MIN);
        let hi = Number::integer(m);
        let half = Number::new(m, 2);
        assert_eq!(half.plus(half).unwrap(), hi);
        assert_eq!(lo.divide(lo).unwrap(), Number::ONE);
        assert!(Number::ONE.divide(lo).is_err());
        assert!(hi.add_product(lo, Number::integer(2)).is_err());
        assert_eq!(
            lo.add_product(hi, Number::integer(2)).unwrap(),
            Number::integer(m - 1)
        );
        assert_eq!(
            Number::MINUS_ONE
                .add_product(Number::integer(1 << 126), Number::integer(2))
                .unwrap(),
            hi
        );
        assert_eq!(
            Number::integer(2)
                .add_product(Number::integer(-(1 << 126) - 1), Number::integer(2))
                .unwrap(),
            lo
        );
        assert!(hi.plus(Number::ONE).is_err());
        assert!(Number::ZERO.add_product(hi, hi).is_err());
        // All three denominators share a large factor. Adding before
        // reduction would require about 380 bits.
        let p = (1i128 << 120) - 1;
        let x = Number::new(p + 1, p);
        let y = Number::new(p - 1, p);
        assert_eq!(x.wide_sum(y, Number::ONE).unwrap(), Number::integer(2));
        for n in [m, m - 1, 1 << 126, -(1 << 126), i128::MIN] {
            let x = Number::new(n, p);
            let y = Number::new(n, p + 2);
            assert_eq!(
                x.add_product(y, Number::new(-p - 2, p)).unwrap(),
                Number::ZERO
            );
        }
    }

    #[test]
    fn multiply_add_at_the_limits_of_the_single_reduction() {
        for bits in [20, 42, 63] {
            let m = (1i128 << bits) - 1;
            for sign in [-1, 1] {
                let x = Number::new(sign * m, m - 1);
                let a = Number::new(m - 2, m - 1);
                let b = Number::new(sign * m, m - 2);
                // a*b = x. The numerator and denominator reach the
                // shared-denominator cutoff in the 63-bit case.
                assert_eq!(x.add_product(a, b).unwrap(), x.plus(x).unwrap());
                assert_eq!(x.add_product(a, b.negate().unwrap()).unwrap(), Number::ZERO);
                if bits <= 42 {
                    let y = Number::new(sign * m, m - 2);
                    let z = Number::new(sign * m, m - 3);
                    assert_eq!(
                        x.add_product(y, z).unwrap(),
                        x.plus(y.times(z).unwrap()).unwrap()
                    );
                }
            }
        }
    }

    #[test]
    fn short_rational_arithmetic_agrees_with_full_width_products() {
        let mut r = Rng(591849);
        for bits in [4, 16, 30, 31, 32, 41, 42, 55, 61] {
            let n = 1u64 << bits;
            for _ in 0..2000 {
                let mut value =
                    || Number::new(r.below(2 * n) as i128 - n as i128, r.below(n) as i128 + 1);
                let (x, y) = (value(), value());
                if bits <= 42 {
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
