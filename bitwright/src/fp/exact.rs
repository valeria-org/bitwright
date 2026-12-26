//! Exact, bounded rational constants at the SMT-LIB floating-point boundary.
//! Use the software format's integer frame. Only the final conversion rounds.

use super::{BitVec, FpFormat, Frame, RoundingMode, Wide, frame::Big, soft};
use std::cmp::Ordering;
use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Rational {
    negative: bool,
    num: Wide,
    den: Wide,
}

fn digits(bytes: impl Iterator<Item = u8>) -> Option<Wide> {
    let mut limbs = [0u64; 20];
    for d in bytes {
        if !d.is_ascii_digit() {
            return None;
        }
        let mut carry = u128::from(d - b'0');
        for word in &mut limbs {
            let v = u128::from(*word) * 10 + carry;
            *word = v as u64;
            carry = v >> 64;
        }
        if carry != 0 {
            return None;
        }
    }
    Some(Wide::from_limbs(&limbs))
}

fn words(x: Wide) -> [u64; 20] {
    let mut a = [0; 20];
    x.write_limbs(&mut a);
    a
}

// Cross products of 1,280-bit operands always fit in twice the space.
fn product(x: Wide, y: Wide) -> Big<40> {
    Big::from_limbs(&words(x)).mul(Big::from_limbs(&words(y)))
}

fn mul(x: Wide, y: Wide) -> Option<Wide> {
    if x.bits() + y.bits() <= 1280 {
        return Some(x.mul(y));
    }
    let p = product(x, y);
    if p.bits() > 1280 {
        return None;
    }
    let mut a = [0; 20];
    p.write_limbs(&mut a);
    Some(Wide::from_limbs(&a))
}

fn gcd(mut a: Wide, mut b: Wide) -> Wide {
    while !b.is_zero() {
        (a, b) = (b, a.divrem(b).1);
    }
    a
}

impl Rational {
    fn new(negative: bool, num: Wide, den: Wide) -> Self {
        debug_assert!(!den.is_zero());
        if num.is_zero() {
            return Self {
                negative: false,
                num,
                den: Wide::one(),
            };
        }
        let g = if den == Wide::one() {
            den
        } else {
            gcd(num, den)
        };
        if g == Wide::one() {
            Self { negative, num, den }
        } else {
            Self {
                negative,
                num: num.divrem(g).0,
                den: den.divrem(g).0,
            }
        }
    }

    /// From magnitudes in 64-bit limbs, lowest first. The denominator is not zero.
    #[cfg(feature = "prove")]
    pub(crate) fn from_limbs(negative: bool, num: &[u64], den: &[u64]) -> Self {
        Self::new(negative, Wide::from_limbs(num), Wide::from_limbs(den))
    }

    /// The sign, and the magnitudes of numerator and denominator.
    #[cfg(feature = "prove")]
    pub(crate) fn limbs(&self) -> (bool, [u64; 20], [u64; 20]) {
        (self.negative, words(self.num), words(self.den))
    }

    pub(crate) fn decimal(s: &str) -> Option<Self> {
        let (whole, frac) = match s.split_once('.') {
            Some(("", _) | (_, "")) => return None,
            Some((w, f)) => (w, f.trim_end_matches('0')),
            None if s.is_empty() => return None,
            None => (s, ""),
        };
        let num = digits(whole.bytes().chain(frac.bytes()))?;
        let den = digits(std::iter::once(b'1').chain(std::iter::repeat_n(b'0', frac.len())))?;
        Some(Self::new(false, num, den))
    }

    pub(crate) fn integer(x: &BitVec) -> Self {
        let neg = x.msb();
        let mag = if neg {
            BitVec::un_unchecked(crate::UnOp::Neg, x)
        } else {
            *x
        };
        Self::new(neg, Wide::from_limbs(mag.limbs()), Wide::one())
    }

    pub(crate) fn finite(f: FpFormat, x: &BitVec) -> Option<Self> {
        debug_assert_eq!(f.width(), x.width());
        let (sign, mut sig, mut exp) = match soft::decode(&f.fmt(), Wide::from_limbs(x.limbs())) {
            soft::Val::Zero(_) => return Some(Self::new(false, Wide::zero(), Wide::one())),
            soft::Val::Fin { sign, sig, exp } => (sign, sig, exp),
            soft::Val::Nan | soft::Val::Inf(_) => return None,
        };
        while exp < 0 && !sig.bit(0) {
            exp += 1;
            sig = sig.shr(1);
        }
        if exp <= -1280 || exp > 1280 - i64::from(sig.bits()) {
            return None;
        }
        let num = sig.shl(exp.max(0) as u32);
        let den = Wide::pow2((-exp).max(0) as u32);
        Some(Self {
            negative: sign,
            num,
            den,
        })
    }

    pub(crate) fn round(&self, f: FpFormat, mode: RoundingMode) -> Option<BitVec> {
        f.round_rational(mode, self.negative, &words(self.num), &words(self.den))
    }

    pub(crate) fn negated(mut self) -> Self {
        if !self.num.is_zero() {
            self.negative = !self.negative;
        }
        self
    }

    pub(crate) fn times(self, other: Self) -> Option<Self> {
        // Cancel before multiplying, so a very small decimal can still
        // be divided by another of comparable magnitude.
        let a = Self::new(self.negative, self.num, other.den);
        let b = Self::new(other.negative, other.num, self.den);
        Some(Self::new(
            a.negative != b.negative,
            mul(a.num, b.num)?,
            mul(a.den, b.den)?,
        ))
    }

    pub(crate) fn over(self, other: Self) -> Option<Self> {
        if other.num.is_zero() {
            return None;
        }
        self.times(Self {
            negative: other.negative,
            num: other.den,
            den: other.num,
        })
    }

    pub(crate) fn plus(self, other: Self) -> Option<Self> {
        let common = gcd(self.den, other.den);
        let left = self.den.divrem(common).0;
        let right = other.den.divrem(common).0;
        let a = mul(self.num, right)?;
        let b = mul(other.num, left)?;
        let den = mul(self.den, right)?;
        let (sign, num) = if self.negative == other.negative {
            if a.bits().max(b.bits()) == 1280 {
                let max = Wide::from_limbs(&[u64::MAX; 20]);
                if b > max.sub(a) {
                    return None;
                }
            }
            (self.negative, a.add(b))
        } else if a >= b {
            (self.negative, a.sub(b))
        } else {
            (other.negative, b.sub(a))
        };
        Some(Self::new(sign, num, den))
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.negative != other.negative {
            return other.negative.cmp(&self.negative);
        }
        let order = product(self.num, other.den).cmp(&product(other.num, self.den));
        if self.negative {
            order.reverse()
        } else {
            order
        }
    }
}
impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn numeral(mut n: Wide) -> String {
    let mut out = Vec::new();
    loop {
        let (q, r) = n.divrem(Wide::from_u64(10));
        out.push(char::from(b'0' + words(r)[0] as u8));
        if q.is_zero() {
            break;
        }
        n = q;
    }
    out.into_iter().rev().collect()
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.negative {
            f.write_str("(- ")?;
        }
        if self.den == Wide::one() {
            write!(f, "{}.0", numeral(self.num))?;
        } else {
            write!(f, "(/ {}.0 {}.0)", numeral(self.num), numeral(self.den))?;
        }
        if self.negative {
            f.write_str(")")?;
        }
        Ok(())
    }
}

// The key of a real used only in comparisons. Every finite value of an
// admitted source format fits, as does each dyadic endpoint. Keep extra
// bits to separate small non-dyadic literals and the unspecified values.
pub(crate) fn order_format() -> FpFormat {
    FpFormat::new(12, 197).expect("a 209-bit ordering key")
}

const SMALL: u32 = 90;

#[cfg(any(feature = "prove", test))]
fn order_power(exp: i64) -> BitVec {
    let f = order_format();
    super::store(
        f.width(),
        soft::round(&f.fmt(), RoundingMode::Rne, false, Wide::one(), exp, false),
    )
}

impl Rational {
    fn small(&self) -> bool {
        self.num.bits().max(self.den.bits()) <= SMALL
    }
    /// Admit reduced fractions of at most 90 bits on each side, and
    /// dyadics with <= 53 significant bits throughout the binary64 range.
    pub(crate) fn order_key(&self) -> Option<BitVec> {
        let f = order_format();
        if self.small() {
            return self.round(f, RoundingMode::Rtz);
        }
        let shift = self.den.bits() - 1;
        if shift > 1074 || self.num.bits() > 1024 || self.den != Wide::pow2(shift) {
            return None;
        }
        let extra = self.num.bits().saturating_sub(53);
        if !self.num.low(extra).is_zero() {
            return None;
        }
        let bits = soft::round(
            &f.fmt(),
            RoundingMode::Rne,
            self.negative,
            self.num.shr(extra),
            i64::from(extra) - i64::from(shift),
            false,
        );
        Some(super::store(f.width(), bits))
    }

    /// Signed ranks are ordered the way integers are. A negative
    /// value has the complement of the rank of its magnitude. Both
    /// signed floating-point zeros convert to the single rank zero.
    pub(crate) fn order_rank(&self) -> Option<BitVec> {
        let key = self.order_key()?;
        if self.negative {
            let abs = order_format().abs(&key).ok()?;
            Some(BitVec::un_unchecked(crate::UnOp::Not, &abs))
        } else {
            Some(key)
        }
    }

    /// The special inputs have a free rank. Decode every one, including
    /// the patterns outside the finite range, into a different rational.
    /// This keeps the ordering faithful without constraining a SAT choice.
    ///
    /// The middle interval contains all exact anchors. Below it, increasing
    /// the rank decreases an integer denominator above 2^1076. Above it,
    /// increasing the rank increases an integer above 2^1025. Both parts
    /// need at most 1077 bits. The complement of rank zero belongs to the
    /// negative tail and stands for a strictly negative number.
    #[cfg(any(feature = "prove", test))]
    pub(crate) fn from_order_rank(rank: &BitVec) -> Option<Self> {
        if rank.width() != order_format().width() {
            return None;
        }
        if rank.is_zero() {
            return Some(Self::new(false, Wide::zero(), Wide::one()));
        }
        let negative = rank.msb();
        let abs = if negative {
            BitVec::un_unchecked(crate::UnOp::Not, rank)
        } else {
            *rank
        };
        let m = Wide::from_limbs(abs.limbs());
        let lo = Wide::from_limbs(order_power(-1076).limbs());
        let hi = Wide::from_limbs(order_power(1025).limbs());
        if m < lo {
            return Some(Self::new(
                negative,
                Wide::one(),
                Wide::pow2(1076).add(lo.sub(m)),
            ));
        }
        if m > hi {
            return Some(Self::new(
                negative,
                Wide::pow2(1025).add(m.sub(hi)),
                Wide::one(),
            ));
        }
        let r = Self::from_order_key(&abs)?;
        Some(if negative { r.negated() } else { r })
    }

    /// Map an order key back into its exact interval. The dyadic at the
    /// near-zero edge is a witness unless the key denotes a small fraction,
    /// in which case that exact fraction must be used. This interpretation
    /// depends on the bits alone, including after pop or in a later query.
    #[cfg(any(feature = "prove", test))]
    pub(crate) fn from_order_key(key: &BitVec) -> Option<Self> {
        let dyadic = Self::finite(order_format(), key)?;
        if dyadic.small() || dyadic.num.bits().abs_diff(dyadic.den.bits()) > SMALL {
            return Some(dyadic);
        }
        // If p/q rounds to this key, the absolute error is below
        // (p/q)*2^-196 < 1/(2q^2) since p*q < 2^180. Legendre's criterion
        // puts p/q among the convergents of the key's magnitude. Stop once
        // a numerator or denominator exceeds the bound, and check the
        // forward map. Each convergent fits in the original dyadic's limbs.
        let (mut n, mut d) = (dyadic.num, dyadic.den);
        let (mut p0, mut p1) = (Wide::zero(), Wide::one());
        let (mut q0, mut q1) = (Wide::one(), Wide::zero());
        while !d.is_zero() {
            let (a, b) = n.divrem(d);
            let p = p0.add(a.mul(p1));
            let q = q0.add(a.mul(q1));
            if p.bits().max(q.bits()) > SMALL {
                break;
            }
            let r = Self {
                negative: dyadic.negative,
                num: p,
                den: q,
            };
            if !p.is_zero() && r.order_key().as_ref() == Some(key) {
                return Some(r);
            }
            (p0, p1) = (p1, p);
            (q0, q1) = (q1, q);
            (n, d) = (d, b);
        }
        Some(dyadic)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Width, fp::FpTest};

    #[test]
    fn all_finite_binary16_encodings_round_trip() {
        let f = FpFormat::F16;
        for i in 0..=u16::MAX {
            let b = BitVec::wrapping_from_u64(Width::W16, u64::from(i));
            let x = Rational::finite(f, &b);
            if f.test(FpTest::Nan, &b).unwrap() || f.test(FpTest::Infinite, &b).unwrap() {
                assert!(x.is_none());
            } else {
                let b = if f.test(FpTest::Zero, &b).unwrap() {
                    f.zero(false)
                } else {
                    b
                };
                assert_eq!(x.unwrap().round(f, RoundingMode::Rne), Some(b));
            }
        }
    }

    #[test]
    fn exact_boundary_values_and_capacity_are_checked() {
        let f = FpFormat::F64;
        for bits in [
            1,
            0x000f_ffff_ffff_ffff,
            0x0010_0000_0000_0000,
            0x7fef_ffff_ffff_ffff,
        ] {
            let x = BitVec::wrapping_from_u64(Width::W64, bits);
            let r = Rational::finite(f, &x).unwrap();
            assert_eq!(r.round(f, RoundingMode::Rne), Some(x));
        }
        let one = Rational::decimal("1").unwrap();
        let zero = Rational::decimal("0.0").unwrap();
        assert_eq!(zero.negated(), zero);
        assert!(one.over(zero).is_none());
        let large = Rational::decimal(&format!("18{}", "0".repeat(384))).unwrap();
        assert!(Rational::decimal(&"9".repeat(386)).is_none());
        assert_eq!(large.over(large), Some(one));
        assert_eq!(large.times(one), Some(large));
        assert_eq!(large.plus(large.negated()), Some(zero));
        assert!(large.plus(large).is_none());
        assert!(large.times(large).is_none());
        let tiny = one.over(large).unwrap();
        assert!(tiny < one && one < large && large.negated() < tiny.negated());
    }

    #[test]
    fn small_fractions_and_extreme_dyadics_keep_their_order_and_read_back() {
        let mut values = Vec::new();
        let ceiling = Wide::pow2(SMALL).sub(Wide::one());
        for i in 1..=12 {
            let k = Wide::from_u64(i);
            let d = ceiling.sub(k);
            values.extend([
                Rational::new(false, d.add(Wide::one()), d),
                Rational::new(false, k, d),
                Rational::new(false, ceiling, k),
                Rational::new(false, d, ceiling),
            ]);
        }
        let mut a = Wide::one();
        let mut b = Wide::one();
        while b.bits() <= SMALL {
            values.push(Rational::new(false, a, b));
            (a, b) = (b, a.add(b));
        }
        for bits in [
            0,
            1,
            2,
            0x000f_ffff_ffff_ffff,
            0x0010_0000_0000_0000,
            0x0010_0000_0000_0001,
            0x7fef_ffff_ffff_fffe,
            0x7fef_ffff_ffff_ffff,
        ] {
            let x = BitVec::wrapping_from_u64(Width::W64, bits);
            let r = Rational::finite(FpFormat::F64, &x).unwrap();
            let k = FpFormat::F64
                .convert(order_format(), RoundingMode::Rne, &x)
                .unwrap();
            assert_eq!(r.order_key().unwrap(), k);
            values.push(r);
        }
        values.extend(values.clone().into_iter().map(Rational::negated));
        values.sort_unstable();
        values.dedup();
        let mut prev = None;
        for v in values {
            let key = v.order_key().unwrap();
            let rank = v.order_rank().unwrap();
            assert_eq!(Rational::from_order_rank(&rank), Some(v));
            assert_eq!(Rational::from_order_key(&key), Some(v));
            if let Some(ref lo) = prev {
                assert!(
                    order_format()
                        .cmp(crate::fp::FpCmpOp::Lt, lo, &key)
                        .unwrap()
                );
            }
            prev = Some(key);
        }
        for exp in [-1076, 1025] {
            let key = order_power(exp);
            let value = Rational::from_order_key(&key).unwrap();
            assert_eq!(value.num, Wide::pow2(exp.max(0) as u32));
            assert_eq!(value.den, Wide::pow2((-exp).max(0) as u32));
        }
        let out = Rational::new(false, Wide::one(), Wide::pow2(90).add(Wide::one()));
        assert!(out.order_key().is_none());
    }

    #[test]
    fn every_rank_tail_decodes_in_signed_order() {
        let w = order_format().width();
        let zero = BitVec::zero(w);
        let one = BitVec::one(w);
        let complement = |x: &BitVec| BitVec::un_unchecked(crate::UnOp::Not, x);
        let mut points = vec![zero, one];
        for exp in [-1076, -1074, -90, 0, 90, 1023, 1025] {
            let b = order_power(exp);
            points.extend([
                BitVec::bin_unchecked(crate::BinOp::Sub, &b, &one),
                b,
                BitVec::bin_unchecked(crate::BinOp::Add, &b, &one),
            ]);
        }
        let max = BitVec::wrapping_from_limbs(w, &[u64::MAX, u64::MAX, u64::MAX, (1 << 16) - 1]);
        points.push(max);
        let ranks: Vec<_> = points
            .iter()
            .rev()
            .map(complement)
            .chain(points.iter().copied())
            .collect();
        let decode = |r: &BitVec| Rational::from_order_rank(r).unwrap();
        for pair in ranks.windows(2) {
            assert!(BitVec::cmp_unchecked(crate::CmpOp::Slt, &pair[0], &pair[1]));
            assert!(decode(&pair[0]) < decode(&pair[1]));
        }
        assert_eq!(decode(&zero), Rational::decimal("0").unwrap());
        assert_eq!(decode(&max).num.bits(), 1026);
        assert_eq!(decode(&complement(&zero)).den.bits(), 1077);
        assert!(Rational::from_order_rank(&BitVec::zero(Width::W64)).is_none());
    }
}
