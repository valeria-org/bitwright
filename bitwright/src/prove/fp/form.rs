//! What a float is between two operations: its sign, its exponent, its fraction and whether it
//! is one of the special values, each in literals of their own.

use super::super::aig::{Aig, FALSE, L, TRUE};
use super::super::blast::{self, Bits};
use super::super::lazy::Records;
use crate::BitVec;
use crate::fp::FpFormat;

/// A format's parameters. Exponents are those of a value's leading one, with the format's bias
/// added: that of a normal number is its exponent field, those of subnormals go on downward
/// from 0.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) struct F {
    pub eb: usize,
    /// The significand's bits, the leading one included.
    pub p: usize,
    pub w: usize,
    pub bias: i64,
    /// The exponent of an infinity, above every number's.
    pub top: i64,
    /// The exponent of the smallest subnormal.
    pub least: i64,
    /// The exponent of a zero, below every number's.
    pub nought: i64,
}

impl F {
    pub fn of(f: FpFormat) -> F {
        let (eb, p) = (f.eb() as usize, f.sb() as usize);
        let least = 2 - p as i64;
        // What `unpack` finds for a zero: leading zeros counted by shifts of 1, 2, 4, … that
        // are all taken, and one more bit where the smallest subnormal takes them all too.
        let mut nought = 1 - ones(stages(p));
        if nought == least {
            nought = 1 - ones(stages(p) + 1);
        }
        F {
            eb,
            p,
            w: eb + p,
            bias: ones(eb - 1),
            top: ones(eb),
            least,
            nought,
        }
    }
}

fn ones(n: usize) -> i64 {
    (1 << n) - 1
}

/// The shifts by powers of two that reach every place of a word of `n` bits.
pub(super) fn stages(n: usize) -> usize {
    (usize::BITS - (n - 1).leading_zeros()) as usize
}

/// A signed number in two's complement, of just the bits its range needs. A caller that states
/// a range is relied on: where the number can be outside it, it must not matter.
#[derive(Clone, Debug)]
pub(super) struct Int {
    pub bits: Bits,
    pub lo: i64,
    pub hi: i64,
}

impl Int {
    /// `bits`, a number (modulo `2^len`, sign-extended if it is short) in `lo..=hi`.
    pub fn new(mut bits: Bits, lo: i64, hi: i64) -> Int {
        let w = Int::width(lo, hi);
        bits.resize(w, bits.last().copied().unwrap_or(FALSE));
        if lo >= 0 {
            bits[w - 1] = FALSE;
        } else if hi < 0 {
            bits[w - 1] = TRUE;
        }
        Int { bits, lo, hi }
    }

    /// The bits that hold every number of `lo..=hi`.
    fn width(lo: i64, hi: i64) -> usize {
        debug_assert!(lo <= hi);
        let magnitude = |v: i64| (i64::BITS - (v ^ (v >> 63)).leading_zeros()) as usize;
        magnitude(lo).max(magnitude(hi)) + 1
    }

    pub fn konst(v: i64) -> Int {
        Int::new(blast::small(64, v as u64), v, v)
    }

    /// The number `bits` stand for without a sign.
    pub fn unsigned(mut bits: Bits) -> Int {
        let hi = ones(bits.len());
        bits.push(FALSE);
        Int::new(bits, 0, hi)
    }

    /// The same number, known to be in `lo..=hi` too (where it is not, it does not matter).
    pub fn within(self, lo: i64, hi: i64) -> Int {
        let (low, high) = (self.lo.clamp(lo, hi), self.hi.clamp(lo, hi));
        Int::new(self.bits, low, high)
    }

    /// Its bits, sign-extended or cut to `w`.
    pub fn at(&self, w: usize) -> Bits {
        let mut bits = self.bits.clone();
        bits.resize(w, self.sign());
        bits
    }

    /// Whether it is negative.
    pub fn sign(&self) -> L {
        self.bits[self.bits.len() - 1]
    }
}

/// The bits that order magnitudes of the fraction `frac` and the exponent `exp`, taken to `w`
/// bits, as numbers without a sign.
pub(super) fn ordered(frac: &[L], exp: &Int, w: usize) -> Bits {
    let mut bits = frac.to_vec();
    bits.append(&mut exp.at(w));
    let sign = bits.len() - 1;
    bits[sign] ^= 1;
    bits
}

/// A float. At most one of `nan`, `inf` and `zero` holds. Every value but a NaN has one form:
/// `(−1)^sign · 1.frac · 2^(exp − bias)` for a number, subnormal ones included, and for an
/// infinity and a zero the fraction 0 and the exponent [`F::top`] or [`F::nought`]. So
/// magnitudes compare as `exp` and `frac` do, in this order. Nothing is said of the other
/// fields of a NaN.
#[derive(Clone, Debug)]
pub(super) struct Un {
    pub sign: L,
    pub nan: L,
    pub inf: L,
    pub zero: L,
    pub exp: Int,
    /// The `p − 1` bits below the leading one.
    pub frac: Bits,
}

impl Un {
    /// The exponent, for use where a zero, an infinity or a NaN decides the result by itself.
    pub fn number(&self, f: &F) -> Int {
        self.exp.clone().within(f.least, f.top - 1)
    }

    /// The same float, known not to be a NaN, an infinity or a zero unless it `may`.
    pub fn known(mut self, f: &F, may: (bool, bool, bool)) -> Un {
        if !may.0 {
            self.nan = FALSE;
        }
        if !may.1 {
            self.inf = FALSE;
            self.exp = self.exp.within(f.nought, f.top - 1);
        }
        if !may.2 {
            self.zero = FALSE;
            self.exp = self.exp.within(f.least, f.top);
        }
        self
    }

    /// The significand with its leading one, which a zero does not have.
    pub fn sig(&self) -> Bits {
        let mut sig = self.frac.clone();
        sig.push(self.zero ^ 1);
        sig
    }
}

/// Circuits over one graph.
pub(super) struct C<'g> {
    pub g: &'g mut Aig,
    /// Where products and quotients of significands go, unless they are built.
    pub records: Option<&'g mut Records>,
}

impl C<'_> {
    pub fn and(&mut self, a: L, b: L) -> L {
        self.g.and(a, b)
    }

    pub fn or(&mut self, a: L, b: L) -> L {
        self.g.or(a, b)
    }

    pub fn any(&mut self, a: &[L]) -> L {
        self.g.or_all(a)
    }

    pub fn mux(&mut self, c: L, t: &[L], e: &[L]) -> Bits {
        blast::mux(self.g, c, t, e)
    }

    pub fn mux_int(&mut self, c: L, t: &Int, e: &Int) -> Int {
        let w = t.bits.len().max(e.bits.len());
        let bits = self.mux(c, &t.at(w), &e.at(w));
        Int::new(bits, t.lo.min(e.lo), t.hi.max(e.hi))
    }

    /// `v` where `c`, else `x`.
    pub fn force(&mut self, c: L, v: i64, x: &Int) -> Int {
        self.mux_int(c, &Int::konst(v), x)
    }

    /// `a + b + carry`, of words of one length, in as many bits.
    pub fn sum(&mut self, a: &[L], b: &[L], carry: L) -> Bits {
        blast::add_wrapping_compact(self.g, a, b, carry)
    }

    /// `a + carry`.
    pub fn increment(&mut self, a: &[L], carry: L) -> Bits {
        self.sum(a, &vec![FALSE; a.len()], carry)
    }

    pub fn add(&mut self, a: &Int, b: &Int, carry: L) -> Int {
        let lo = a.lo + b.lo + i64::from(carry == TRUE);
        let hi = a.hi + b.hi + i64::from(carry != FALSE);
        let w = Int::width(lo, hi);
        let bits = self.sum(&a.at(w), &b.at(w), carry);
        Int::new(bits, lo, hi)
    }

    pub fn sub(&mut self, a: &Int, b: &Int) -> Int {
        let not = Int::new(blast::not(self.g, &b.bits), -1 - b.hi, -1 - b.lo);
        self.add(a, &not, TRUE)
    }

    /// `a < b` without signs.
    pub fn less(&mut self, a: &[L], b: &[L]) -> L {
        (a.iter().zip(b)).fold(FALSE, |below, (&x, &y)| self.g.maj(x ^ 1, y, below))
    }

    /// `a < b` and `a = b` without signs.
    pub fn order(&mut self, a: &[L], b: &[L]) -> (L, L) {
        let (mut less, mut equal) = (FALSE, TRUE);
        for (&x, &y) in a.iter().zip(b) {
            let same = self.g.xnor(x, y);
            less = self.g.mux(same, less, y);
            equal = self.and(equal, same);
        }
        (less, equal)
    }

    /// Whether the magnitude of `x` is below that of `y`, and whether they are the same.
    pub fn compare(&mut self, x: &Un, y: &Un) -> (L, L) {
        let w = x.exp.bits.len().max(y.exp.bits.len());
        let (a, b) = (ordered(&x.frac, &x.exp, w), ordered(&y.frac, &y.exp, w));
        self.order(&a, &b)
    }

    /// Whether `x` is not a NaN and its magnitude is below that of the encoding `to`, or it is
    /// not a NaN where `to` is one's.
    pub fn magnitude_below(&mut self, f: &F, x: &Un, to: &BitVec) -> L {
        if to.is_zero() {
            return FALSE;
        }
        let to = self.unpack(f, &blast::konst(to), (true, true, true));
        if to.nan == TRUE {
            return x.nan ^ 1;
        }
        let w = x.exp.bits.len().max(to.exp.bits.len());
        let (a, b) = (ordered(&x.frac, &x.exp, w), ordered(&to.frac, &to.exp, w));
        let below = self.less(&a, &b);
        self.and(below, x.nan ^ 1)
    }

    /// `depth ≥ i` for `i` in `0..n`, of a number without a sign.
    pub fn reaches(&mut self, depth: &[L], n: usize) -> Bits {
        let mut reached = vec![TRUE];
        for (k, &bit) in depth.iter().enumerate() {
            let half = 1usize << k;
            if half >= n {
                // Any bit from here on is past the end by itself.
                let past = self.any(&depth[k..]);
                for r in &mut reached {
                    *r = self.or(*r, past);
                }
                reached.resize(n, past);
                break;
            }
            for i in 0..half {
                let upper = self.and(bit, reached[i]);
                reached.push(upper);
                reached[i] = self.or(reached[i], bit);
            }
        }
        reached.resize(n, FALSE);
        reached
    }

    /// `a` shifted up until its top bit is set, and by how much; a word of zeros stays one, and
    /// every bit of its count is set. `may(k)` is whether `a` can need a shift of `2^k`: where
    /// it cannot, saying so spares the search from finding out.
    pub fn normalize(&mut self, a: &[L], may: impl Fn(usize) -> L) -> (Bits, Bits) {
        let n = a.len();
        let mut word = a.to_vec();
        let mut count = vec![FALSE; stages(n)];
        for k in (0..count.len()).rev() {
            let by = 1 << k;
            let empty = self.any(&word[n - by..]) ^ 1;
            let shift = self.and(empty, may(k));
            count[k] = shift;
            let mut moved = vec![FALSE; by];
            moved.extend_from_slice(&word[..n - by]);
            word = self.mux(shift, &moved, &word);
        }
        (word, count)
    }

    /// `a`, shifted down by `by` bits where `c`.
    fn move_down(&mut self, c: L, a: &[L], by: usize) -> Bits {
        let mut moved = a[by..].to_vec();
        moved.resize(a.len(), FALSE);
        self.mux(c, &moved, a)
    }

    /// `a` shifted down by `by`, a number without a sign, and whether a set bit was lost.
    pub fn shift_out(&mut self, a: &[L], by: &[L]) -> (Bits, L) {
        let mut word = a.to_vec();
        let mut lost = FALSE;
        let (by, past) = by.split_at(stages(a.len()).min(by.len()));
        for (k, &shift) in by.iter().enumerate().rev() {
            let dropped = self.any(&word[..1 << k]);
            let dropped = self.and(shift, dropped);
            lost = self.or(lost, dropped);
            word = self.move_down(shift, &word, 1 << k);
        }
        let past = self.any(past);
        if past != FALSE {
            let rest = self.any(&word);
            let dropped = self.and(past, rest);
            lost = self.or(lost, dropped);
            word = word.iter().map(|&l| self.g.and(l, past ^ 1)).collect();
        }
        (word, lost)
    }

    /// The float `x` encodes. `may` is whether it can be a NaN, an infinity and a zero.
    pub fn unpack(&mut self, f: &F, x: &[L], may: (bool, bool, bool)) -> Un {
        let (t, e) = (&x[..f.p - 1], &x[f.p - 1..f.w - 1]);
        let low = self.any(e) ^ 1;
        let high = if may.0 || may.1 {
            self.g.and_all(e)
        } else {
            FALSE
        };
        let tail = self.any(t);
        let nan = if may.0 { self.and(high, tail) } else { FALSE };
        let inf = if may.1 {
            self.and(high, tail ^ 1)
        } else {
            FALSE
        };
        let zero = if may.2 {
            self.and(low, tail ^ 1)
        } else {
            FALSE
        };
        // The leading one of a normal number is there already, so nothing is shifted.
        let mut word = t.to_vec();
        word.push(low ^ 1);
        let (mut frac, mut count) = self.normalize(&word, |_| TRUE);
        frac.truncate(f.p - 1);
        if f.nought < 1 - ones(count.len()) {
            count.push(zero);
        }
        let small = self.sub(&Int::konst(1), &Int::unsigned(count));
        let w = Int::width(f.nought, f.top);
        let small = small.at(w);
        let mut exp = e.to_vec();
        exp.resize(w, FALSE);
        for (e, s) in exp.iter_mut().zip(small) {
            let s = self.g.and(low, s);
            *e = self.g.or(*e, s);
        }
        let exp = Int::new(
            exp,
            if zero == FALSE { f.least } else { f.nought },
            if high == FALSE { f.top - 1 } else { f.top },
        );
        Un {
            sign: x[f.w - 1],
            nan,
            inf,
            zero,
            exp,
            frac,
        }
    }

    /// The encoding of `x`, a NaN's being the canonical one.
    pub fn pack(&mut self, f: &F, x: &Un) -> Bits {
        let mut field = x.exp.at(f.eb);
        let mut word = x.sig();
        if x.exp.lo <= 0 {
            // Below the normal numbers the leading one is 1 − exp places down in the field's
            // least exponent.
            let nought = self.any(&x.exp.bits) ^ 1;
            let low = self.or(x.exp.sign(), nought);
            let by = self.sub(&Int::konst(1), &x.exp);
            for k in (0..stages(f.p)).rev() {
                let shift = self.and(low, by.bits[k]);
                word = self.move_down(shift, &word, 1 << k);
            }
            for l in &mut field {
                *l = self.g.and(*l, low ^ 1);
            }
        }
        word.truncate(f.p - 1);
        word.append(&mut field);
        word.push(x.sign);
        if x.nan != FALSE {
            let nan = Self::nan(f);
            word = self.mux(x.nan, &nan, &word);
        }
        word
    }

    /// The canonical NaN.
    pub fn nan(f: &F) -> Bits {
        let mut bits = vec![FALSE; f.w];
        bits[f.p - 2..f.w - 1].fill(TRUE);
        bits
    }
}
