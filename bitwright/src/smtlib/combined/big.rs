//! Integers and fractions of any size. A value that fits 64 bits is held in
//! place and needs no allocation: the simplex works on those almost always.

use core::cmp::Ordering;
use core::fmt;

/// An integer. [`Int::Big`] never holds a value that fits [`Int::Small`], so
/// equal integers are equal representations.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Int {
    Small(i64),
    Big(Box<Large>),
}

/// Magnitude in 64-bit limbs, lowest first, without leading zeros.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Large {
    negative: bool,
    limbs: Vec<u64>,
}

const CHUNK: u64 = 10_000_000_000_000_000_000;

fn trim(limbs: &mut Vec<u64>) {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
}

fn cmp_limbs(a: &[u64], b: &[u64]) -> Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn add_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Vec::with_capacity(long.len() + 1);
    let mut carry = false;
    for (i, &x) in long.iter().enumerate() {
        let (s, c) = x.overflowing_add(short.get(i).copied().unwrap_or(0));
        let (s, d) = s.overflowing_add(u64::from(carry));
        out.push(s);
        carry = c | d;
    }
    if carry {
        out.push(1);
    }
    out
}

/// `a - b` for `a >= b`.
fn sub_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = false;
    for (i, &x) in a.iter().enumerate() {
        let (s, c) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (s, d) = s.overflowing_sub(u64::from(borrow));
        out.push(s);
        borrow = c | d;
    }
    debug_assert!(!borrow);
    trim(&mut out);
    out
}

/// Bits a product may have.
pub(super) const LONGEST: u32 = 1 << 14;

fn mul_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let t = u128::from(x) * u128::from(y) + u128::from(out[i + j]) + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
        out[i + b.len()] = carry as u64;
    }
    trim(&mut out);
    out
}

fn div_small(a: &[u64], d: u64) -> (Vec<u64>, u64) {
    let mut out = vec![0; a.len()];
    let mut rest = 0u128;
    for i in (0..a.len()).rev() {
        let t = rest << 64 | u128::from(a[i]);
        out[i] = (t / u128::from(d)) as u64;
        rest = t % u128::from(d);
    }
    trim(&mut out);
    (out, rest as u64)
}

fn shift_left(a: &[u64], s: u32) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry = 0;
    for &x in a {
        out.push(if s == 0 { x } else { x << s | carry });
        carry = if s == 0 { 0 } else { x >> (64 - s) };
    }
    out.push(carry);
    out
}

/// Quotient and remainder of magnitudes, by Knuth's algorithm D.
fn div_limbs(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if cmp_limbs(a, b).is_lt() {
        return (Vec::new(), a.to_vec());
    }
    if let &[d] = b {
        let (q, r) = div_small(a, d);
        return (q, if r == 0 { Vec::new() } else { vec![r] });
    }
    let s = b[b.len() - 1].leading_zeros();
    let mut v = shift_left(b, s);
    v.pop();
    let mut u = shift_left(a, s);
    let n = v.len();
    let m = u.len() - n;
    let mut q = vec![0; m];
    let (top, next) = (u128::from(v[n - 1]), u128::from(v[n - 2]));
    for j in (0..m).rev() {
        let head = u128::from(u[j + n]) << 64 | u128::from(u[j + n - 1]);
        let mut guess = head / top;
        let mut rest = head % top;
        while guess >> 64 != 0 || guess * next > (rest << 64 | u128::from(u[j + n - 2])) {
            guess -= 1;
            rest += top;
            if rest >> 64 != 0 {
                break;
            }
        }
        // Subtract guess * v from this window of u.
        let (mut borrow, mut carry) = (0i128, 0u128);
        for i in 0..n {
            let p = guess * u128::from(v[i]) + carry;
            carry = p >> 64;
            let t = i128::from(u[i + j]) - borrow - i128::from(p as u64);
            u[i + j] = t as u64;
            borrow = i128::from(t < 0);
        }
        let t = i128::from(u[j + n]) - borrow - carry as i128;
        u[j + n] = t as u64;
        if t < 0 {
            guess -= 1;
            let mut carry = 0u128;
            for i in 0..n {
                let t = u128::from(u[i + j]) + u128::from(v[i]) + carry;
                u[i + j] = t as u64;
                carry = t >> 64;
            }
            u[j + n] = u[j + n].wrapping_add(carry as u64);
        }
        q[j] = guess as u64;
    }
    u.truncate(n);
    if s != 0 {
        for i in 0..n {
            let high = u.get(i + 1).copied().unwrap_or(0);
            u[i] = u[i] >> s | high << (64 - s);
        }
    }
    trim(&mut u);
    trim(&mut q);
    (q, u)
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Int {
    pub(super) const ZERO: Self = Self::Small(0);
    pub(super) const ONE: Self = Self::Small(1);

    fn new(negative: bool, mut limbs: Vec<u64>) -> Self {
        trim(&mut limbs);
        match *limbs {
            [] => Self::ZERO,
            [x] if x <= i64::MAX as u64 => {
                Self::Small(if negative { -(x as i64) } else { x as i64 })
            }
            [x] if negative && x == 1 << 63 => Self::Small(i64::MIN),
            _ => Self::Big(Box::new(Large { negative, limbs })),
        }
    }

    fn wide(x: i128) -> Self {
        i64::try_from(x).map_or_else(
            |_| {
                let m = x.unsigned_abs();
                Self::new(x < 0, vec![m as u64, (m >> 64) as u64])
            },
            Self::Small,
        )
    }

    /// The sign and magnitude, the latter in `room` when it is held in place.
    fn parts<'a>(&'a self, room: &'a mut [u64; 1]) -> (bool, &'a [u64]) {
        match self {
            Self::Small(0) => (false, &[]),
            Self::Small(x) => {
                room[0] = x.unsigned_abs();
                (*x < 0, room)
            }
            Self::Big(b) => (b.negative, &b.limbs),
        }
    }

    /// The unsigned value of `limbs`, lowest first.
    pub(super) fn from_limbs(limbs: &[u64]) -> Self {
        Self::new(false, limbs.to_vec())
    }

    pub(super) fn power_of_two(n: u32) -> Self {
        let mut limbs = vec![0; n as usize / 64 + 1];
        limbs[n as usize / 64] = 1 << (n % 64);
        Self::new(false, limbs)
    }

    /// Decimal digits.
    pub(super) fn parse(digits: &str) -> Option<Self> {
        if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        if digits.len() <= 18 {
            return digits.parse().ok().map(Self::Small);
        }
        let mut limbs: Vec<u64> = Vec::new();
        let head = digits.len() % 19;
        let mut at = 0;
        while at < digits.len() {
            let end = if at == 0 && head != 0 { head } else { at + 19 };
            let mut carry = u128::from(digits[at..end].parse::<u64>().ok()?);
            for l in &mut limbs {
                let t = u128::from(*l) * u128::from(CHUNK) + carry;
                *l = t as u64;
                carry = t >> 64;
            }
            if carry != 0 {
                limbs.push(carry as u64);
            }
            at = end;
        }
        Some(Self::new(false, limbs))
    }

    pub(super) fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    pub(super) fn is_one(&self) -> bool {
        matches!(self, Self::Small(1))
    }

    pub(super) fn is_negative(&self) -> bool {
        match self {
            Self::Small(x) => *x < 0,
            Self::Big(b) => b.negative,
        }
    }

    pub(super) fn small(&self) -> Option<i64> {
        match self {
            Self::Small(x) => Some(*x),
            Self::Big(_) => None,
        }
    }

    /// How many bits the magnitude takes.
    pub(super) fn bits(&self) -> u32 {
        let mut room = [0];
        let (_, m) = self.parts(&mut room);
        m.last().map_or(0, |&x| {
            (m.len() as u32).saturating_mul(64) - x.leading_zeros()
        })
    }

    pub(super) fn neg(&self) -> Self {
        match self {
            Self::Small(x) => Self::wide(-i128::from(*x)),
            Self::Big(b) => Self::new(!b.negative, b.limbs.clone()),
        }
    }

    pub(super) fn abs(&self) -> Self {
        if self.is_negative() {
            self.neg()
        } else {
            self.clone()
        }
    }

    pub(super) fn add(&self, o: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, o) {
            return Self::wide(i128::from(*a) + i128::from(*b));
        }
        let (mut r, mut s) = ([0], [0]);
        let ((x, a), (y, b)) = (self.parts(&mut r), o.parts(&mut s));
        if x == y {
            Self::new(x, add_limbs(a, b))
        } else if cmp_limbs(a, b).is_ge() {
            Self::new(x, sub_limbs(a, b))
        } else {
            Self::new(y, sub_limbs(b, a))
        }
    }

    pub(super) fn sub(&self, o: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, o) {
            return Self::wide(i128::from(*a) - i128::from(*b));
        }
        self.add(&o.neg())
    }

    pub(super) fn mul(&self, o: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, o) {
            return Self::wide(i128::from(*a) * i128::from(*b));
        }
        let (mut r, mut s) = ([0], [0]);
        let ((x, a), (y, b)) = (self.parts(&mut r), o.parts(&mut s));
        Self::new(x != y, mul_limbs(a, b))
    }

    /// Quotient rounded towards zero, and the remainder with the sign of `self`.
    fn div_rem(&self, o: &Self) -> (Self, Self) {
        if let (Self::Small(a), Self::Small(b)) = (self, o) {
            let (a, b) = (i128::from(*a), i128::from(*b));
            return (Self::wide(a / b), Self::wide(a % b));
        }
        let (mut r, mut s) = ([0], [0]);
        let ((x, a), (y, b)) = (self.parts(&mut r), o.parts(&mut s));
        let (q, r) = div_limbs(a, b);
        (Self::new(x != y, q), Self::new(x, r))
    }

    /// SMT-LIB's `div` and `mod`: the remainder is never negative. The divisor
    /// is not zero.
    pub(super) fn euclid(&self, o: &Self) -> (Self, Self) {
        let (q, r) = self.div_rem(o);
        if !r.is_negative() {
            (q, r)
        } else if o.is_negative() {
            (q.add(&Self::ONE), r.sub(o))
        } else {
            (q.sub(&Self::ONE), r.add(o))
        }
    }

    /// `self / o` where `o` divides `self`.
    fn exact(&self, o: &Self) -> Self {
        if o.is_one() {
            self.clone()
        } else {
            self.div_rem(o).0
        }
    }

    pub(super) fn gcd(&self, o: &Self) -> Self {
        let (mut a, mut b) = (self.clone(), o.clone());
        loop {
            if let (Self::Small(x), Self::Small(y)) = (&a, &b) {
                return Self::wide(i128::from(gcd_u64(x.unsigned_abs(), y.unsigned_abs())));
            }
            if b.is_zero() {
                return a.abs();
            }
            let r = a.div_rem(&b).1;
            (a, b) = (b, r);
        }
    }

    /// The low `limbs` 64-bit words of the value in two's complement.
    pub(super) fn low_limbs(&self, limbs: usize) -> Vec<u64> {
        let mut room = [0];
        let (negative, m) = self.parts(&mut room);
        let mut out = m.to_vec();
        out.resize(limbs, 0);
        if negative {
            let mut carry = true;
            for l in &mut out {
                let (x, c) = (!*l).overflowing_add(u64::from(carry));
                *l = x;
                carry = c;
            }
        }
        out
    }

    pub(super) fn sign(&self) -> Ordering {
        if self.is_zero() {
            Ordering::Equal
        } else if self.is_negative() {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }
}

impl From<i64> for Int {
    fn from(x: i64) -> Self {
        Self::Small(x)
    }
}

impl Ord for Int {
    fn cmp(&self, o: &Self) -> Ordering {
        if let (Self::Small(a), Self::Small(b)) = (self, o) {
            return a.cmp(b);
        }
        let (mut r, mut s) = ([0], [0]);
        let ((x, a), (y, b)) = (self.parts(&mut r), o.parts(&mut s));
        match (x, y) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmp_limbs(a, b),
            (true, true) => cmp_limbs(b, a),
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// The digits, with a leading `-` when negative.
impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let b = match self {
            Self::Small(x) => return write!(f, "{x}"),
            Self::Big(b) => b,
        };
        let mut chunks = Vec::new();
        let mut rest = b.limbs.clone();
        while !rest.is_empty() {
            let (q, r) = div_small(&rest, CHUNK);
            chunks.push(r);
            rest = q;
        }
        if b.negative {
            f.write_str("-")?;
        }
        write!(f, "{}", chunks.pop().unwrap_or(0))?;
        chunks.iter().rev().try_for_each(|c| write!(f, "{c:019}"))
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// A reduced fraction with a positive denominator.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Rat {
    num: Int,
    den: Int,
}

impl Default for Rat {
    fn default() -> Self {
        Self::ZERO
    }
}

impl From<Int> for Rat {
    fn from(num: Int) -> Self {
        Self { num, den: Int::ONE }
    }
}

impl From<i64> for Rat {
    fn from(x: i64) -> Self {
        Int::from(x).into()
    }
}

impl Rat {
    pub(super) const ZERO: Self = Self::small(0);
    pub(super) const ONE: Self = Self::small(1);
    pub(super) const MINUS_ONE: Self = Self::small(-1);

    const fn small(x: i64) -> Self {
        Self {
            num: Int::Small(x),
            den: Int::ONE,
        }
    }

    /// `num / den` for a denominator other than zero.
    pub(super) fn new(num: Int, den: Int) -> Self {
        debug_assert!(!den.is_zero());
        if den.is_one() || num.is_zero() {
            return num.into();
        }
        let g = num.gcd(&den);
        let (num, den) = (num.exact(&g), den.exact(&g));
        if den.is_negative() {
            Self {
                num: num.neg(),
                den: den.neg(),
            }
        } else {
            Self { num, den }
        }
    }

    /// An SMT-LIB numeral or decimal.
    pub(super) fn parse(text: &str) -> Option<Self> {
        let Some((whole, part)) = text.split_once('.') else {
            return Int::parse(text).map(Self::from);
        };
        if whole.is_empty() || part.is_empty() {
            return None;
        }
        let part = part.trim_end_matches('0');
        let num = Int::parse(&format!("{whole}{part}"))?;
        let den = Int::parse(&format!("1{}", "0".repeat(part.len())))?;
        Some(Self::new(num, den))
    }

    pub(super) fn num(&self) -> &Int {
        &self.num
    }

    pub(super) fn den(&self) -> &Int {
        &self.den
    }

    pub(super) fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub(super) fn is_one(&self) -> bool {
        self.den.is_one() && self.num.is_one()
    }

    pub(super) fn is_int(&self) -> bool {
        self.den.is_one()
    }

    pub(super) fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub(super) fn sign(&self) -> Ordering {
        self.num.sign()
    }

    pub(super) fn floor(&self) -> Int {
        if self.is_int() {
            self.num.clone()
        } else {
            self.num.euclid(&self.den).0
        }
    }

    pub(super) fn ceil(&self) -> Int {
        if self.is_int() {
            self.num.clone()
        } else {
            self.floor().add(&Int::ONE)
        }
    }

    pub(super) fn neg(&self) -> Self {
        Self {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    pub(super) fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    pub(super) fn add(&self, o: &Self) -> Self {
        if self.den.is_one() && o.den.is_one() {
            return self.num.add(&o.num).into();
        }
        if self.den == o.den {
            return Self::new(self.num.add(&o.num), self.den.clone());
        }
        Self::new(
            self.num.mul(&o.den).add(&o.num.mul(&self.den)),
            self.den.mul(&o.den),
        )
    }

    pub(super) fn sub(&self, o: &Self) -> Self {
        if self.den.is_one() && o.den.is_one() {
            return self.num.sub(&o.num).into();
        }
        self.add(&o.neg())
    }

    pub(super) fn mul(&self, o: &Self) -> Self {
        if self.den.is_one() && o.den.is_one() {
            return self.num.mul(&o.num).into();
        }
        Self::new(self.num.mul(&o.num), self.den.mul(&o.den))
    }

    /// The digits of numerator and denominator, in bits.
    pub(super) fn bits(&self) -> u32 {
        self.num.bits().saturating_add(self.den.bits())
    }

    /// A product, unless it gets too long to be of use: a few squares of squares are enough to
    /// fill any memory.
    pub(super) fn product<'a>(factors: impl IntoIterator<Item = &'a Self>) -> Option<Self> {
        let mut p = Self::ONE;
        for x in factors {
            if p.bits().saturating_add(x.bits()) > LONGEST {
                return None;
            }
            p = p.mul(x);
        }
        Some(p)
    }

    /// `1 / self` for a value other than zero.
    pub(super) fn recip(&self) -> Self {
        debug_assert!(!self.is_zero());
        if self.is_negative() {
            Self {
                num: self.den.neg(),
                den: self.num.neg(),
            }
        } else {
            Self {
                num: self.den.clone(),
                den: self.num.clone(),
            }
        }
    }

    pub(super) fn div(&self, o: &Self) -> Self {
        self.mul(&o.recip())
    }

    /// As SMT-LIB writes a term of this value.
    pub(super) fn text(&self, real: bool) -> String {
        let (negative, num) = (self.is_negative(), self.num.abs());
        let point = if real { ".0" } else { "" };
        let body = if self.is_int() {
            format!("{num}{point}")
        } else {
            format!("(/ {num}{point} {}{point})", self.den)
        };
        if negative {
            format!("(- {body})")
        } else {
            body
        }
    }
}

impl Ord for Rat {
    fn cmp(&self, o: &Self) -> Ordering {
        if self.den == o.den {
            return self.num.cmp(&o.num);
        }
        if let (Int::Small(a), Int::Small(b), Int::Small(c), Int::Small(d)) =
            (&self.num, &self.den, &o.num, &o.den)
        {
            return (i128::from(*a) * i128::from(*d)).cmp(&(i128::from(*c) * i128::from(*b)));
        }
        self.num.mul(&o.den).cmp(&o.num.mul(&self.den))
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl fmt::Debug for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text(false))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    /// Values around every limb boundary, as limbs and a sign.
    fn sample(rng: &mut Rng) -> Int {
        let n = rng.below(5) as usize;
        let limbs = (0..n)
            .map(|_| match rng.below(5) {
                0 => 0,
                1 => u64::MAX,
                2 => 1 << 63,
                3 => rng.below(4),
                _ => rng.below(u64::MAX),
            })
            .collect();
        Int::new(rng.below(2) == 0, limbs)
    }

    #[test]
    fn integers_satisfy_the_ring_and_division_laws() {
        let mut rng = Rng(59);
        for _ in 0..20_000 {
            let (a, b, c) = (sample(&mut rng), sample(&mut rng), sample(&mut rng));
            assert_eq!(a.add(&b).sub(&b), a);
            assert_eq!(a.mul(&b.add(&c)), a.mul(&b).add(&a.mul(&c)));
            assert_eq!(a.cmp(&b), a.sub(&b).sign());
            let text = a.abs().to_string();
            assert_eq!(Int::parse(&text), Some(a.abs()));
            if !b.is_zero() {
                let (q, r) = a.euclid(&b);
                assert_eq!(q.mul(&b).add(&r), a);
                assert!(!r.is_negative() && r < b.abs(), "{a} {b} {q} {r}");
                let g = a.gcd(&b);
                assert!(a.euclid(&g).1.is_zero() && b.euclid(&g).1.is_zero());
                assert!(a.exact(&g).gcd(&b.exact(&g)).is_one());
            }
        }
    }

    #[test]
    fn small_and_large_operands_agree_with_machine_integers() {
        let edge = [
            0,
            1,
            -1,
            2,
            i64::MAX,
            i64::MIN,
            i64::MIN + 1,
            1 << 32,
            -(1 << 32),
        ];
        for x in edge {
            for y in edge {
                let (a, b, p, q) = (Int::from(x), Int::from(y), i128::from(x), i128::from(y));
                assert_eq!(a.add(&b).to_string(), (p + q).to_string());
                assert_eq!(a.sub(&b).to_string(), (p - q).to_string());
                assert_eq!(a.mul(&b).to_string(), (p * q).to_string());
                if y != 0 {
                    let (d, r) = a.euclid(&b);
                    assert_eq!(d.to_string(), p.div_euclid(q).to_string());
                    assert_eq!(r.to_string(), p.rem_euclid(q).to_string());
                }
            }
        }
        assert_eq!(Int::from(-3).low_limbs(2), [u64::MAX - 2, u64::MAX]);
        assert_eq!(Int::power_of_two(130).bits(), 131);
    }

    #[test]
    fn fractions_stay_reduced_and_ordered() {
        let mut rng = Rng(60);
        let mut draw = || {
            let d = loop {
                let d = sample(&mut rng);
                if !d.is_zero() {
                    break d;
                }
            };
            Rat::new(sample(&mut rng), d)
        };
        for _ in 0..5_000 {
            let (a, b) = (draw(), draw());
            assert!(!a.den.is_negative() && a.num.gcd(&a.den).is_one());
            assert_eq!(a.add(&b).sub(&b), a);
            assert_eq!(a.cmp(&b), a.sub(&b).sign());
            if !b.is_zero() {
                assert_eq!(a.div(&b).mul(&b), a);
            }
            assert!(Rat::from(a.floor()) <= a && a <= Rat::from(a.ceil()));
        }
        assert_eq!(Rat::parse("12.50"), Some(Rat::new(25.into(), 2.into())));
        assert_eq!(
            Rat::parse("0.10").unwrap().neg().text(true),
            "(- (/ 1.0 10.0))"
        );
        assert_eq!(Rat::parse("1."), None);
    }
}
