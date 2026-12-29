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
    limbs: Limbs,
}

/// Limbs held in place.
const FEW: usize = 6;

/// A list of limbs, in place while there are few: numbers of some hundred bits are what the
/// simplex meets most after small ones.
#[derive(Clone)]
enum Limbs {
    Few(usize, [u64; FEW]),
    Many(Vec<u64>),
}

impl Limbs {
    const NONE: Self = Self::Few(0, [0; FEW]);

    fn zeros(n: usize) -> Self {
        if n <= FEW {
            Self::Few(n, [0; FEW])
        } else {
            Self::Many(vec![0; n])
        }
    }

    fn push(&mut self, x: u64) {
        match self {
            Self::Few(n, few) if *n < FEW => {
                few[*n] = x;
                *n += 1;
            }
            Self::Few(_, few) => {
                let mut all = Vec::with_capacity(2 * FEW);
                all.extend_from_slice(few);
                all.push(x);
                *self = Self::Many(all);
            }
            Self::Many(all) => all.push(x),
        }
    }

    /// Keeps the first `n`.
    fn truncate(&mut self, n: usize) {
        match self {
            Self::Few(len, _) => *len = n.min(*len),
            Self::Many(all) => all.truncate(n),
        }
    }
}

impl From<&[u64]> for Limbs {
    fn from(all: &[u64]) -> Self {
        let mut out = Self::zeros(all.len());
        out.copy_from_slice(all);
        out
    }
}

impl core::ops::Deref for Limbs {
    type Target = [u64];

    fn deref(&self) -> &[u64] {
        match self {
            Self::Few(n, few) => &few[..*n],
            Self::Many(all) => all,
        }
    }
}

impl core::ops::DerefMut for Limbs {
    fn deref_mut(&mut self) -> &mut [u64] {
        match self {
            Self::Few(n, few) => &mut few[..*n],
            Self::Many(all) => all,
        }
    }
}

impl PartialEq for Limbs {
    fn eq(&self, o: &Self) -> bool {
        **self == **o
    }
}

impl Eq for Limbs {}

impl core::hash::Hash for Limbs {
    fn hash<H: core::hash::Hasher>(&self, h: &mut H) {
        (**self).hash(h);
    }
}

const CHUNK: u64 = 10_000_000_000_000_000_000;

fn trim(limbs: &mut Limbs) {
    let zeros = limbs.iter().rev().take_while(|&&x| x == 0).count();
    limbs.truncate(limbs.len() - zeros);
}

fn cmp_limbs(a: &[u64], b: &[u64]) -> Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn add_limbs(a: &[u64], b: &[u64]) -> Limbs {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Limbs::from(long);
    let mut carry = false;
    for (i, x) in out.iter_mut().enumerate() {
        let (s, c) = x.overflowing_add(short.get(i).copied().unwrap_or(0));
        let (s, d) = s.overflowing_add(u64::from(carry));
        *x = s;
        carry = c | d;
    }
    if carry {
        out.push(1);
    }
    out
}

/// `a - b` for `a >= b`.
fn sub_limbs(a: &[u64], b: &[u64]) -> Limbs {
    let mut out = Limbs::from(a);
    let mut borrow = false;
    for (i, x) in out.iter_mut().enumerate() {
        let (s, c) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (s, d) = s.overflowing_sub(u64::from(borrow));
        *x = s;
        borrow = c | d;
    }
    debug_assert!(!borrow);
    out
}

/// Bits a product may have.
pub(super) const LONGEST: u32 = 1 << 14;

fn mul_limbs(a: &[u64], b: &[u64]) -> Limbs {
    let mut out = Limbs::zeros(a.len() + b.len());
    let all = &mut *out;
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let t = u128::from(x) * u128::from(y) + u128::from(all[i + j]) + carry;
            all[i + j] = t as u64;
            carry = t >> 64;
        }
        all[i + b.len()] = carry as u64;
    }
    out
}

fn div_small(a: &[u64], d: u64) -> (Limbs, u64) {
    let mut out = Limbs::zeros(a.len());
    let mut rest = 0u128;
    for i in (0..a.len()).rev() {
        let t = rest << 64 | u128::from(a[i]);
        out[i] = (t / u128::from(d)) as u64;
        rest = t % u128::from(d);
    }
    trim(&mut out);
    (out, rest as u64)
}

/// One limb more than `a`.
fn shift_left(a: &[u64], s: u32) -> Limbs {
    let mut out = Limbs::zeros(a.len() + 1);
    let mut carry = 0;
    for (new, &x) in out.iter_mut().zip(a) {
        *new = if s == 0 { x } else { x << s | carry };
        carry = if s == 0 { 0 } else { x >> (64 - s) };
    }
    out[a.len()] = carry;
    out
}

fn shift_right(a: &mut [u64], s: u32) {
    if s != 0 {
        for i in 0..a.len() {
            let high = a.get(i + 1).copied().unwrap_or(0);
            a[i] = a[i] >> s | high << (64 - s);
        }
    }
}

/// Quotient and remainder of magnitudes, by Knuth's algorithm D.
fn div_limbs(a: &[u64], b: &[u64]) -> (Limbs, Limbs) {
    if cmp_limbs(a, b).is_lt() {
        return (Limbs::NONE, a.into());
    }
    if let &[d] = b {
        let (q, r) = div_small(a, d);
        return (q, if r == 0 { Limbs::NONE } else { [r][..].into() });
    }
    let s = b[b.len() - 1].leading_zeros();
    let v = shift_left(b, s);
    let n = b.len();
    let v = &v[..n];
    let mut rest = shift_left(a, s);
    let u = &mut *rest;
    let m = u.len() - n;
    let mut q = Limbs::zeros(m);
    let (top, next) = (u128::from(v[n - 1]), u128::from(v[n - 2]));
    for j in (0..m).rev() {
        let head = u128::from(u[j + n]) << 64 | u128::from(u[j + n - 1]);
        let (mut guess, mut left) = if head >> 64 == 0 {
            let head = head as u64;
            (u128::from(head / top as u64), u128::from(head % top as u64))
        } else {
            (head / top, head % top)
        };
        while guess >> 64 != 0 || guess * next > (left << 64 | u128::from(u[j + n - 2])) {
            guess -= 1;
            left += top;
            if left >> 64 != 0 {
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
    rest.truncate(n);
    shift_right(&mut rest, s);
    trim(&mut rest);
    trim(&mut q);
    (q, rest)
}

fn gcd_u64(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let twos = (a | b).trailing_zeros();
    let (mut a, mut b) = (a >> a.trailing_zeros(), b >> b.trailing_zeros());
    while a != b {
        let d = a.abs_diff(b);
        (a, b) = (a.min(b), d >> d.trailing_zeros());
    }
    a << twos
}

fn gcd_u128(a: u128, b: u128) -> u128 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let twos = (a | b).trailing_zeros();
    let (mut a, mut b) = (a >> a.trailing_zeros(), b >> b.trailing_zeros());
    while a != b {
        if a >> 64 == 0 && b >> 64 == 0 {
            return u128::from(gcd_u64(a as u64, b as u64)) << twos;
        }
        let d = a.abs_diff(b);
        (a, b) = (a.min(b), d >> d.trailing_zeros());
    }
    a << twos
}

/// The greatest common divisor of magnitudes other than zero. A look at the ends of both
/// numbers is enough for 31 steps of the binary algorithm at a time (Pornin, Optimized Binary
/// GCD for Modular Inversion, 2020).
fn gcd_limbs(a: &[u64], b: &[u64]) -> Limbs {
    const STEPS: u32 = 31;
    let zeros = |x: &[u64]| {
        let words = x.iter().take_while(|&&x| x == 0).count();
        (words, x[words].trailing_zeros())
    };
    let odd = |x: &[u64]| {
        let (words, bits) = zeros(x);
        let mut out = Limbs::from(&x[words..]);
        shift_right(&mut out, bits);
        out
    };
    let ((words, bits), (mut x, mut y)) = (zeros(a).min(zeros(b)), (odd(a), odd(b)));
    let mut n = x.len().max(y.len());
    while x.len() < n {
        x.push(0);
    }
    while y.len() < n {
        y.push(0);
    }
    let (x, y) = (&mut *x, &mut *y);
    // The second one stays odd.
    while n > 2 {
        if x[n - 1] | y[n - 1] == 0 {
            n -= 1;
            continue;
        }
        let s = (x[n - 1] | y[n - 1]).leading_zeros();
        let ends = |x: &[u64]| {
            let top = if s == 0 {
                x[n - 1]
            } else {
                x[n - 1] << s | x[n - 2] >> (64 - s)
            };
            let low = (1 << STEPS) - 1;
            top & !low | x[0] & low
        };
        let (mut p, mut q) = (ends(x), ends(y));
        // What makes the new numbers of the old ones.
        let (mut f, mut g) = ((1i64, 0i64), (0i64, 1i64));
        for _ in 0..STEPS {
            if p & 1 != 0 {
                if p < q {
                    (p, q) = (q, p);
                    (f, g) = (g, f);
                }
                p -= q;
                f = (f.0 - g.0, f.1 - g.1);
            }
            p >>= 1;
            g = (2 * g.0, 2 * g.1);
        }
        let mix = |i: usize, k: (i64, i64), x: &[u64], y: &[u64]| {
            i128::from(x[i]) * i128::from(k.0) + i128::from(y[i]) * i128::from(k.1)
        };
        let (mut u, mut v) = (mix(0, f, x, y), mix(0, g, x, y));
        for i in 0..n {
            let (low, high) = (u as u64, v as u64);
            (u, v) = (u >> 64, v >> 64);
            if i + 1 < n {
                u += mix(i + 1, f, x, y);
                v += mix(i + 1, g, x, y);
            }
            x[i] = low >> STEPS | (u as u64) << (64 - STEPS);
            y[i] = high >> STEPS | (v as u64) << (64 - STEPS);
        }
        for (x, negative) in [(&mut x[..n], u < 0), (&mut y[..n], v < 0)] {
            if negative {
                let mut carry = true;
                for l in x {
                    (*l, carry) = (!*l).overflowing_add(u64::from(carry));
                }
            }
        }
        if x[..n].iter().all(|&l| l == 0) {
            break;
        }
    }
    let odd = if n > 2 {
        let mut y = Limbs::from(&y[..n]);
        trim(&mut y);
        y
    } else {
        let value = |x: &[u64]| u128::from(x[0]) | u128::from(x.get(1).copied().unwrap_or(0)) << 64;
        let g = gcd_u128(value(&x[..n]), value(&y[..n]));
        let mut out = Limbs::from(&[g as u64, (g >> 64) as u64][..]);
        trim(&mut out);
        out
    };
    let odd = shift_left(&odd, bits);
    let mut out = Limbs::zeros(words);
    for &l in &*odd {
        out.push(l);
    }
    out
}

impl Int {
    pub(super) const ZERO: Self = Self::Small(0);
    pub(super) const ONE: Self = Self::Small(1);

    fn new(negative: bool, mut limbs: Limbs) -> Self {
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
                Self::new(x < 0, [m as u64, (m >> 64) as u64][..].into())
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
        Self::new(false, limbs.into())
    }

    pub(super) fn power_of_two(n: u32) -> Self {
        let mut limbs = Limbs::zeros(n as usize / 64 + 1);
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
        let mut limbs = Limbs::NONE;
        let head = digits.len() % 19;
        let mut at = 0;
        while at < digits.len() {
            let end = if at == 0 && head != 0 { head } else { at + 19 };
            let mut carry = u128::from(digits[at..end].parse::<u64>().ok()?);
            for l in &mut *limbs {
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
    pub(super) fn exact(&self, o: &Self) -> Self {
        if o.is_one() {
            self.clone()
        } else {
            self.div_rem(o).0
        }
    }

    /// `self / o` if `o` divides `self`.
    pub(super) fn divided(&self, o: &Self) -> Option<Self> {
        let (q, r) = self.div_rem(o);
        r.is_zero().then_some(q)
    }

    pub(super) fn gcd(&self, o: &Self) -> Self {
        if let (Self::Small(x), Self::Small(y)) = (self, o) {
            return Self::wide(i128::from(gcd_u64(x.unsigned_abs(), y.unsigned_abs())));
        }
        if self.is_zero() {
            return o.abs();
        }
        if o.is_zero() {
            return self.abs();
        }
        if self.is_one() || o.is_one() {
            return Self::ONE;
        }
        let (mut r, mut s) = ([0], [0]);
        let ((_, a), (_, b)) = (self.parts(&mut r), o.parts(&mut s));
        // The first step takes a long number down to the size of a short one.
        if a.len() > b.len() + 1 || b.len() > a.len() + 1 {
            let (long, short) = if a.len() > b.len() { (a, b) } else { (b, a) };
            let rest = div_limbs(long, short).1;
            if rest.is_empty() {
                return Self::new(false, short.into());
            }
            return Self::new(false, gcd_limbs(short, &rest));
        }
        Self::new(false, gcd_limbs(a, b))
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

    /// The remainder modulo a number below 2^63, not negative.
    pub(super) fn residue(&self, modulus: u64) -> u64 {
        let mut room = [0];
        let (negative, m) = self.parts(&mut room);
        let step = |r: u64, &x: &u64| {
            (((u128::from(r) << 64) | u128::from(x)) % u128::from(modulus)) as u64
        };
        let r = m.iter().rev().fold(0, step);
        if negative && r != 0 { modulus - r } else { r }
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
        // What the sum can have in common with its denominator divides what the two of them
        // have: smaller numbers than the sum and the product (Knuth, 4.5.1).
        let common = self.den.gcd(&o.den);
        if common.is_one() {
            return Self {
                num: self.num.mul(&o.den).add(&o.num.mul(&self.den)),
                den: self.den.mul(&o.den),
            };
        }
        let (a, b) = (self.den.exact(&common), o.den.exact(&common));
        let num = self.num.mul(&b).add(&o.num.mul(&a));
        if num.is_zero() {
            return Self::ZERO;
        }
        let rest = num.gcd(&common);
        Self {
            num: num.exact(&rest),
            den: a.mul(&o.den.exact(&rest)),
        }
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
        if self.is_zero() || o.is_zero() {
            return Self::ZERO;
        }
        // The parts of one of them have nothing in common already.
        let (a, b) = (self.num.gcd(&o.den), o.num.gcd(&self.den));
        Self {
            num: self.num.exact(&a).mul(&o.num.exact(&b)),
            den: self.den.exact(&b).mul(&o.den.exact(&a)),
        }
    }

    /// Adds `c / size` times another number.
    pub(super) fn add_part(&mut self, c: &Int, size: &Int, o: &Self) {
        if let (Int::Small(x), Int::Small(1)) = (&self.num, &self.den)
            && let (Int::Small(y), Int::Small(1)) = (&o.num, &o.den)
            && let (Int::Small(c), Int::Small(1)) = (c, size)
        {
            self.num = Int::wide(i128::from(*c) * i128::from(*y) + i128::from(*x));
            return;
        }
        *self = self.add(&Self::new(c.clone(), size.clone()).mul(o));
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
        let limbs: Vec<u64> = (0..n)
            .map(|_| match rng.below(5) {
                0 => 0,
                1 => u64::MAX,
                2 => 1 << 63,
                3 => rng.below(4),
                _ => rng.below(u64::MAX),
            })
            .collect();
        Int::new(rng.below(2) == 0, limbs[..].into())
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
                assert_eq!(a.mul(&c).gcd(&b.mul(&c)), g.mul(&c.abs()));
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
            let (n, d) = (&a.num, &a.den);
            let sum = n.mul(&b.den).add(&b.num.mul(d));
            assert_eq!(a.add(&b), Rat::new(sum, d.mul(&b.den)));
            let double = Rat::new(b.num.clone(), b.den.mul(d));
            let sum = n.mul(&double.den).add(&double.num.mul(d));
            assert_eq!(a.add(&double), Rat::new(sum, d.mul(&double.den)));
            assert_eq!(a.mul(&b), Rat::new(n.mul(&b.num), d.mul(&b.den)));
            assert!(a.mul(&b).num.gcd(&a.mul(&b).den).is_one());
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
