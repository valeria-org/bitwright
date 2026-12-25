//! Rounding, once for every operation.
//!
//! An operation hands over a value with its leading one in a known place, so nothing here
//! looks for it. The bits a result cannot keep are the lowest ones, and below the normal
//! numbers more of them: which ones is a mask, decoded from the exponent. The kept bits stay
//! where they are, so a subnormal result is in the form the next operation reads, not one that
//! has to be normalized again.

use super::super::aig::{FALSE, L, TRUE};
use super::super::blast::Bits;
use super::form::{C, F, Int, Un};
use crate::fp::RoundingMode;

/// A value to round: `(−1)^sign · 1.frac… · 2^(exp − bias)`, where the bit after `frac` is
/// `guard` and `rest` is whether any bit after that is set.
pub(super) struct Value {
    pub sign: L,
    pub exp: Int,
    pub frac: Bits,
    pub guard: L,
    pub rest: L,
}

/// The results the operands decide without the value. At most one holds.
pub(super) struct Special {
    pub nan: L,
    pub inf: L,
    pub zero: L,
}

impl Value {
    /// The value whose bits below the leading one are `tail`, and `rest` after them.
    pub fn new(c: &mut C<'_>, f: &F, sign: L, exp: Int, tail: &[L], rest: L) -> Value {
        // The fraction and the guard bit.
        let mut word = vec![FALSE; f.p.saturating_sub(tail.len())];
        word.extend_from_slice(&tail[tail.len().saturating_sub(f.p)..]);
        let below = c.any(&tail[..tail.len().saturating_sub(f.p)]);
        Value {
            sign,
            exp,
            guard: word[0],
            rest: c.or(below, rest),
            frac: word.split_off(1),
        }
    }
}

/// What is left of a value without its cut bits.
struct Cut {
    frac: Bits,
    exp: Int,
    /// Nothing is.
    none: L,
}

impl C<'_> {
    /// `word`, whose leading one is its top bit or the one below, as the bits below the leading
    /// one, `p` of them, with whether any after them is set; and whether it is the top bit.
    pub fn two_places(&mut self, word: &[L], p: usize) -> (Bits, L, L) {
        let n = word.len();
        let top = word[n - 1];
        let at = |i: isize| usize::try_from(i).map_or(FALSE, |i| word[i]);
        let tail: Vec<(L, L)> = (0..p as isize)
            .map(|k| n as isize - 1 - p as isize + k)
            .map(|i| (at(i), at(i - 1)))
            .collect();
        let tail = (tail.into_iter())
            .map(|(high, low)| self.g.mux(top, high, low))
            .collect();
        // The first bit after them where the leading one is the lower bit; one more is after
        // them where it is the top one.
        let end = (n - 1).saturating_sub(p);
        let below = self.any(&word[..end.saturating_sub(1)]);
        let last = if end > 0 { word[end - 1] } else { FALSE };
        let last = self.and(top, last);
        (tail, self.g.or(below, last), top)
    }

    /// Whether to round the magnitude up.
    pub fn round_up(&mut self, rm: RoundingMode, sign: L, lowest: L, guard: L, rest: L) -> L {
        let inexact = self.or(guard, rest);
        match rm {
            RoundingMode::Rne => {
                let above = self.or(rest, lowest);
                self.and(guard, above)
            }
            RoundingMode::Rna => guard,
            RoundingMode::Rtp => self.and(sign ^ 1, inexact),
            RoundingMode::Rtn => self.and(sign, inexact),
            _ => FALSE,
        }
    }

    /// `x` without the bits `mask` has, rounded: `mask[i]` is whether bit `i` of the
    /// significand is cut, and implies those before it; the last one, of `p + 1`, is whether
    /// even the leading one is below half of the least that can be kept, the value with the
    /// exponent `least`.
    fn cut(&mut self, rm: RoundingMode, x: &Value, mask: &[L], least: i64) -> Cut {
        let mut word = x.frac.clone();
        word.push(TRUE);
        let p = word.len();
        // The place of the highest cut bit.
        let last: Bits = (0..p)
            .map(|i| self.g.and(mask[i], mask[i + 1] ^ 1))
            .collect();
        let pick = |c: &mut Self, at: &[L], of: &[L]| {
            let bits: Bits = at.iter().zip(of).map(|(&a, &b)| c.g.and(a, b)).collect();
            c.any(&bits)
        };
        let whole = mask[0] ^ 1;
        let up = match rm {
            RoundingMode::Rne | RoundingMode::Rna => {
                let guard = self.and(whole, x.guard);
                let inner = pick(self, &last, &word);
                let guard = self.or(guard, inner);
                let (mut lowest, mut rest) = (FALSE, FALSE);
                if rm == RoundingMode::Rne {
                    lowest = self.and(whole, word[0]);
                    let inner = pick(self, &last, &word[1..]);
                    lowest = self.or(lowest, inner);
                    rest = self.and(mask[0], x.guard);
                    let inner = pick(self, &mask[1..], &word);
                    rest = self.or(rest, inner);
                    rest = self.or(rest, x.rest);
                }
                self.round_up(rm, x.sign, lowest, guard, rest)
            }
            _ => {
                let inner = pick(self, mask, &word);
                let rest = self.or(inner, x.rest);
                self.round_up(rm, x.sign, FALSE, x.guard, rest)
            }
        };
        // Ones in the cut places carry an increment to the lowest kept one.
        let filled: Bits = (word.iter().zip(mask))
            .map(|(&l, &m)| self.g.or(l, m))
            .collect();
        let mut carry = up;
        let mut frac = Vec::with_capacity(p - 1);
        for (&l, &m) in filled[..p - 1].iter().zip(mask) {
            let sum = self.g.xor(l, carry);
            carry = self.and(l, carry);
            frac.push(self.g.and(sum, m ^ 1));
        }
        // What is far below the least value is rounded up to it.
        let exp = match rm {
            RoundingMode::Rtp | RoundingMode::Rtn => self.force(mask[p], least - 1, &x.exp),
            _ => x.exp.clone(),
        };
        Cut {
            frac,
            exp: self.add(&exp, &Int::konst(0), carry),
            none: self.and(mask[p - 1], up ^ 1),
        }
    }

    /// `x` rounded to `f`, or the result `special` says. `exact` is a promise that a value
    /// below the normal numbers has no bit to lose.
    pub fn round(
        &mut self,
        f: &F,
        rm: RoundingMode,
        x: Value,
        special: Special,
        exact: bool,
    ) -> Un {
        let mut mask = vec![FALSE; f.p + 1];
        if x.exp.lo <= 0 && !exact {
            // Bit i is cut where −exp ≥ i, that is ¬exp ≥ i − 1.
            let negative = x.exp.sign();
            let nought = self.any(&x.exp.bits) ^ 1;
            mask[0] = self.or(negative, nought);
            let n = x.exp.bits.len() - 1;
            let depth: Bits = (x.exp.bits[..n].iter())
                .map(|&l| self.g.and(negative, l ^ 1))
                .collect();
            let reached = self.reaches(&depth, f.p);
            mask[1] = negative;
            mask[2..].copy_from_slice(&reached[1..]);
        }
        let sign = x.sign;
        let cut = self.cut(rm, &x, &mask, f.least);
        self.finish(f, rm, sign, cut, special)
    }

    /// `x` rounded to an integral value.
    pub fn integral(&mut self, f: &F, rm: RoundingMode, x: &Un) -> Un {
        // The bits of the significand below the point, less one.
        let depth = self.sub(&Int::konst(f.bias + f.p as i64 - 2), &x.exp);
        let has = depth.sign() ^ 1;
        let n = depth.bits.len() - 1;
        let bits: Bits = (depth.bits[..n].iter())
            .map(|&l| self.g.and(has, l))
            .collect();
        let mut mask = self.reaches(&bits, f.p + 1);
        mask[0] = has;
        let value = Value {
            sign: x.sign,
            exp: x.number(f),
            frac: x.frac.clone(),
            guard: FALSE,
            rest: FALSE,
        };
        let cut = self.cut(rm, &value, &mask, f.bias);
        let special = Special {
            nan: x.nan,
            inf: x.inf,
            zero: x.zero,
        };
        self.finish(f, rm, x.sign, cut, special)
    }

    /// The form of what is left, which may be nothing or past the largest number.
    fn finish(&mut self, f: &F, rm: RoundingMode, sign: L, cut: Cut, special: Special) -> Un {
        let Special { nan, inf, zero } = special;
        let decided = self.any(&[nan, inf, zero]);
        let none = self.and(cut.none, decided ^ 1);
        let zero = self.or(zero, none);
        let past = if cut.exp.hi < f.top {
            FALSE
        } else {
            let (field, above) = cut.exp.bits.split_at(f.eb);
            let (sign, above) = above.split_last().expect("a signed exponent");
            let full = self.g.and_all(field);
            let above = self.any(above);
            let past = self.or(full, above);
            let past = self.and(past, sign ^ 1);
            self.and(past, decided ^ 1)
        };
        let infinite = match rm {
            RoundingMode::Rne | RoundingMode::Rna => TRUE,
            RoundingMode::Rtp => sign ^ 1,
            RoundingMode::Rtn => sign,
            _ => FALSE,
        };
        let largest = self.and(past, infinite ^ 1);
        let past = self.and(past, infinite);
        let inf = self.or(inf, past);
        let mut exp = cut.exp.within(f.least, f.top - 1);
        exp = self.force(largest, f.top - 1, &exp);
        exp = self.force(inf, f.top, &exp);
        exp = self.force(zero, f.nought, &exp);
        let number = self.or(inf, zero) ^ 1;
        let frac = (cut.frac.iter())
            .map(|&l| {
                let l = self.g.and(l, number);
                self.g.or(l, largest)
            })
            .collect();
        Un {
            sign,
            nan,
            inf,
            zero,
            exp,
            frac,
        }
    }
}
