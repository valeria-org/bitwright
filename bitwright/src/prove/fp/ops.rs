//! The operations on forms.

use super::super::aig::{FALSE, L, TRUE};
use super::super::blast::{self, Bits};
use super::super::lazy;
use super::form::{C, F, Int, Un, ordered};
use super::round::{Special, Value};
use crate::fp::RoundingMode;

/// An operand of a sum, of a significand as long as the other one's.
struct Term {
    sign: L,
    nan: L,
    inf: L,
    /// The leading one: there is none in a zero, whose exponent is not above any other's and
    /// whose fraction is 0.
    leading: L,
    exp: Int,
    frac: Bits,
}

impl Term {
    fn of(x: &Un) -> Term {
        Term {
            sign: x.sign,
            nan: x.nan,
            inf: x.inf,
            leading: x.zero ^ 1,
            exp: x.exp.clone(),
            frac: x.frac.clone(),
        }
    }
}

impl C<'_> {
    /// `x + y`; `exact` as for [`round`](Self::round).
    fn sum_of(&mut self, f: &F, rm: RoundingMode, x: &Term, y: &Term, exact: bool) -> Un {
        // The larger magnitude first, so a difference has its sign.
        let w = x.exp.bits.len().max(y.exp.bits.len());
        let (a, b) = (ordered(&x.frac, &x.exp, w), ordered(&y.frac, &y.exp, w));
        let swap = self.less(&a, &b);
        let sign = self.g.mux(swap, y.sign, x.sign);
        let exp = self.mux_int(swap, &y.exp, &x.exp);
        let small = self.mux_int(swap, &x.exp, &y.exp);
        // Two places below the larger one: an exact difference of neighbouring exponents needs
        // one, and one that loses its top bit rounds by the other.
        let pad = |frac: Bits, leading: L| {
            let mut word = vec![FALSE; 2];
            word.extend(frac);
            word.extend([leading, FALSE]);
            word
        };
        let either = self.or(x.leading, y.leading);
        let both = self.and(x.leading, y.leading);
        let frac = self.mux(swap, &y.frac, &x.frac);
        let large = pad(frac, either);
        let frac = self.mux(swap, &x.frac, &y.frac);
        let small_word = pad(frac, both);
        let distance = self.sub(&exp, &small);
        let distance = distance.within(0, i64::MAX);
        let n = distance.bits.len() - 1;
        let (aligned, lost) = self.shift_out(&small_word, &distance.bits[..n]);
        // What was lost of a subtrahend makes the difference less than it reads, by less
        // than one: one less, and something.
        let differ = self.g.xor(x.sign, y.sign);
        let addend: Bits = aligned.iter().map(|&l| self.g.xor(l, differ)).collect();
        let carry = self.and(differ, lost ^ 1);
        let total = self.sum(&large, &addend, carry);
        // Only a difference of exponents at most one apart loses more than one place.
        let near = self.any(&distance.bits[1..n.max(1)]) ^ 1;
        let near = self.and(near, differ);
        let (word, count) = self.normalize(&total, |k| match k {
            0 => TRUE,
            1 => differ,
            _ => near,
        });
        let (&leading, tail) = word.split_last().expect("a significand");
        let up = self.add(&exp, &Int::konst(1), FALSE);
        let exp = self.sub(&up, &Int::unsigned(count));
        let nothing = leading ^ 1;
        let cancelled = self.and(nothing, differ);
        let sign = self.g.mux(
            cancelled,
            if rm == RoundingMode::Rtn { TRUE } else { FALSE },
            sign,
        );
        // (An infinite product may have any exponent here.)
        let sign = self.g.mux(y.inf, y.sign, sign);
        let sign = self.g.mux(x.inf, x.sign, sign);
        let infinite = self.or(x.inf, y.inf);
        let clash = self.g.and_all(&[x.inf, y.inf, differ]);
        let nan = self.any(&[x.nan, y.nan, clash]);
        let special = Special {
            nan,
            inf: self.and(infinite, nan ^ 1),
            zero: self.g.and_all(&[nothing, nan ^ 1, infinite ^ 1]),
        };
        let value = Value::new(self, f, sign, exp, tail, lost);
        self.round(f, rm, value, special, exact)
    }

    pub fn add_floats(&mut self, f: &F, rm: RoundingMode, x: &Un, y: &Un) -> Un {
        // Every float is a multiple of the smallest subnormal.
        self.sum_of(f, rm, &Term::of(x), &Term::of(y), true)
    }

    /// The product of two significands and its exponent.
    fn product(&mut self, f: &F, x: &Un, y: &Un) -> (Bits, Int) {
        let wide = |x: &Un| {
            let mut sig = x.frac.clone();
            // (That of a zero is as good as any.)
            sig.push(TRUE);
            sig.resize(2 * f.p, FALSE);
            sig
        };
        let product = lazy::product(
            self.records.as_deref_mut(),
            self.g,
            &wide(x),
            &wide(y),
            blast::mul_carry_save,
        );
        let exp = self.add(&x.number(f), &y.number(f), TRUE);
        let exp = self.add(&exp, &Int::konst(-1 - f.bias), product[2 * f.p - 1]);
        (product, exp)
    }

    /// What the operands of a product say of it, and its sign.
    fn product_special(&mut self, x: &Un, y: &Un) -> (Special, L) {
        let zero = self.or(x.zero, y.zero);
        let inf = self.or(x.inf, y.inf);
        let clash = self.and(zero, inf);
        let nan = self.any(&[x.nan, y.nan, clash]);
        let special = Special {
            nan,
            inf: self.and(inf, nan ^ 1),
            zero: self.and(zero, nan ^ 1),
        };
        (special, self.g.xor(x.sign, y.sign))
    }

    pub fn mul_floats(&mut self, f: &F, rm: RoundingMode, x: &Un, y: &Un) -> Un {
        let (product, exp) = self.product(f, x, y);
        let (special, sign) = self.product_special(x, y);
        let (tail, rest, _) = self.two_places(&product, f.p);
        let value = Value::new(self, f, sign, exp, &tail, rest);
        self.round(f, rm, value, special, false)
    }

    /// The quotient of two significands to `p + 2` bits, and whether it is inexact.
    fn quotient(&mut self, f: &F, x: &Un, y: &Un) -> (Bits, L) {
        let p = f.p;
        let mut mx = x.frac.clone();
        mx.push(TRUE);
        let mut my = y.frac.clone();
        my.push(TRUE);
        let mut a = vec![FALSE; p + 1];
        a.extend_from_slice(&mx);
        if y.frac.iter().all(|&l| l == FALSE) {
            a.drain(..p - 1);
            return (a, FALSE);
        }
        if let Some(records) = self.records.as_deref_mut() {
            let mut b = my.clone();
            b.resize(a.len(), FALSE);
            if let Some((mut q, r)) = records.division(self.g, &a, &b) {
                q.truncate(p + 2);
                return (q, self.any(&r[..p]));
            }
        }
        // Restoring division: the remainder stays below the divisor, one bit more after its
        // shift.
        let mut not = blast::not(self.g, &my);
        not.push(TRUE);
        let mut rem = mx;
        rem.push(FALSE);
        let mut quotient = vec![FALSE; p + 2];
        for (k, q) in quotient.iter_mut().enumerate().rev() {
            if k != p + 1 {
                rem.pop();
                rem.insert(0, FALSE);
            }
            let (less, fits) = blast::add_carry(self.g, &rem, &not, TRUE);
            rem = self.mux(fits, &less, &rem);
            *q = fits;
        }
        (quotient, self.any(&rem[..p]))
    }

    pub fn div_floats(&mut self, f: &F, rm: RoundingMode, x: &Un, y: &Un) -> Un {
        let (quotient, rest) = self.quotient(f, x, y);
        let exp = self.sub(&x.number(f), &y.number(f));
        let (tail, below, top) = self.two_places(&quotient, f.p);
        let rest = self.or(below, rest);
        let exp = self.add(&exp, &Int::konst(f.bias - 1), top);
        let (zeros, infs) = (self.and(x.zero, y.zero), self.and(x.inf, y.inf));
        let nan = self.any(&[x.nan, y.nan, zeros, infs]);
        let (inf, zero) = (self.or(x.inf, y.zero), self.or(x.zero, y.inf));
        let special = Special {
            nan,
            inf: self.and(inf, nan ^ 1),
            zero: self.and(zero, nan ^ 1),
        };
        let sign = self.g.xor(x.sign, y.sign);
        let value = Value::new(self, f, sign, exp, &tail, rest);
        self.round(f, rm, value, special, false)
    }

    pub fn fma_floats(&mut self, f: &F, rm: RoundingMode, x: &Un, y: &Un, z: &Un) -> Un {
        // The exact product and the addend with a significand as long.
        let (product, exp) = self.product(f, x, y);
        let (special, sign) = self.product_special(x, y);
        let (tail, _, _) = self.two_places(&product, 2 * f.p - 1);
        let zero = self.or(x.zero, y.zero);
        let floor = exp.lo.min(f.nought);
        let product = Term {
            sign,
            nan: special.nan,
            inf: special.inf,
            leading: zero ^ 1,
            exp: self.force(zero, floor, &exp),
            frac: tail.iter().map(|&l| self.g.and(l, zero ^ 1)).collect(),
        };
        let mut addend = Term::of(z);
        addend.exp = self.force(z.zero, floor, &addend.exp);
        let mut frac = vec![FALSE; f.p];
        frac.append(&mut addend.frac);
        addend.frac = frac;
        self.sum_of(f, rm, &product, &addend, false)
    }

    /// The integer square root of `n`, of an even number of bits and with one of the top two
    /// set, and whether it is inexact.
    fn root(&mut self, n: &[L]) -> (Bits, L) {
        let half = n.len() / 2;
        let (low, high) = (n[n.len() - 2], n[n.len() - 1]);
        // The first digit is 1.
        let mut root = vec![TRUE];
        let mut rem = vec![self.and(high, low ^ 1), self.and(high, low)];
        for i in (0..half - 1).rev() {
            // At most twice the root: a bit more than the root has. Two bits come down.
            let mut next = vec![n[2 * i], n[2 * i + 1]];
            next.append(&mut rem);
            // Four times the root, and one.
            let mut trial = vec![TRUE, FALSE];
            trial.extend_from_slice(&root);
            trial.resize(next.len(), FALSE);
            let not = blast::not(self.g, &trial);
            let (less, fits) = blast::add_carry(self.g, &next, &not, TRUE);
            rem = self.mux(fits, &less, &next);
            rem.truncate(root.len() + 2);
            root.insert(0, fits);
        }
        let inexact = self.any(&rem);
        (root, inexact)
    }

    pub fn sqrt_float(&mut self, f: &F, rm: RoundingMode, x: &Un) -> Un {
        // With an odd exponent the significand counts double.
        let twice = self.add(&x.number(f), &Int::konst(f.bias), FALSE);
        let odd = twice.bits[0];
        let mut sig = x.frac.clone();
        sig.extend([TRUE, FALSE]);
        let mut double = vec![FALSE];
        double.extend_from_slice(&sig[..f.p]);
        let mut word = vec![FALSE; f.p + 1];
        word.append(&mut self.mux(odd, &double, &sig));
        let (root, rest) = self.root(&word);
        let exp = Int::new(twice.bits[1..].to_vec(), twice.lo >> 1, twice.hi >> 1);
        let negative = self.g.and_all(&[x.sign, x.zero ^ 1, x.nan ^ 1]);
        let special = Special {
            nan: self.or(x.nan, negative),
            inf: self.and(x.inf, x.sign ^ 1),
            zero: x.zero,
        };
        let value = Value::new(self, f, x.sign, exp, &root[..f.p], rest);
        self.round(f, rm, value, special, false)
    }

    /// `(a * b) mod 2m` for `a` and `b` below it, of `p + 1` bits; `not` is `¬2m` in one more.
    fn product_mod(&mut self, a: &[L], b: &[L], not: &[L]) -> Bits {
        let w = a.len();
        let wide = |x: &[L]| {
            let mut x = x.to_vec();
            x.resize(2 * w, FALSE);
            x
        };
        let product = blast::mul_carry_save(self.g, &wide(a), &wide(b));
        let mut rem = product[w..].to_vec();
        rem.push(FALSE);
        let (less, fits) = blast::add_carry(self.g, &rem, not, TRUE);
        rem = self.mux(fits, &less, &rem);
        for &bit in product[..w].iter().rev() {
            rem.pop();
            rem.insert(0, bit);
            let (less, fits) = blast::add_carry(self.g, &rem, not, TRUE);
            rem = self.mux(fits, &less, &rem);
        }
        rem.truncate(w);
        rem
    }

    /// `2x mod 2m`, for `x` below `2m`, both of `p + 1` bits.
    fn double_mod(&mut self, x: &[L], not: &[L]) -> Bits {
        let mut double = vec![FALSE];
        double.extend_from_slice(x);
        let (less, fits) = blast::add_carry(self.g, &double, not, TRUE);
        double = self.mux(fits, &less, &double);
        double.truncate(x.len());
        double
    }

    pub fn rem_floats(&mut self, f: &F, x: &Un, y: &Un) -> Un {
        let p = f.p;
        let w = p + 2;
        let sig = |x: &Un| {
            let mut sig = x.frac.clone();
            sig.push(TRUE);
            sig
        };
        let (mut mx, mut my) = (sig(x), sig(y));
        let mut two = vec![FALSE];
        two.extend_from_slice(&my);
        two.push(FALSE);
        let not = blast::not(self.g, &two);
        mx.push(FALSE);
        my.resize(w, FALSE);
        // With d = ex − ey not negative: mx · 2^d mod 2my.
        let (ex, ey) = (x.number(f), y.number(f));
        let distance = self.sub(&ex, &ey);
        let less = distance.sign();
        let d: Bits = (distance.bits[..distance.bits.len() - 1].iter())
            .map(|&l| self.g.and(l, less ^ 1))
            .collect();
        let most = distance.hi.max(0) as usize;
        let mut rem = if most > 2 * (d.len() + 1) * p {
            // 2^d mod 2my by squaring, from the top bit of d.
            let mut power = blast::small(p + 1, 1);
            for &bit in d.iter().rev() {
                power = self.product_mod(&power, &power, &not);
                let double = self.double_mod(&power, &not);
                power = self.mux(bit, &double, &power);
            }
            self.product_mod(&mx, &power, &not)
        } else {
            // A short range of exponents: a doubling for each is smaller.
            let left = self.reaches(&d, most + 1);
            let mut rem = mx.clone();
            for &more in &left[1..] {
                let double = self.double_mod(&rem, &not);
                rem = self.mux(more, &double, &rem);
            }
            rem
        };
        // To the nearest multiple of y, the even one of two.
        rem.push(FALSE);
        let odd = self.less(&rem, &my) ^ 1;
        let past = blast::sub(self.g, &rem, &my);
        let rem = self.mux(odd, &past, &rem);
        let mut twice = vec![FALSE];
        twice.extend_from_slice(&rem[..w - 1]);
        let (less_half, half) = self.order(&twice, &my);
        let tie = self.and(half, odd);
        let above = self.g.and(less_half ^ 1, half ^ 1);
        let down = self.or(above, tie);
        let back = blast::sub(self.g, &my, &rem);
        let near = self.mux(down, &back, &rem);
        // One exponent below y, x is the remainder unless it is above half of y; further
        // below it always is.
        let up = self.add(&ex, &Int::konst(1), FALSE);
        let width = up.bits.len().max(ey.bits.len());
        let adjacent = blast::eq(self.g, &up.at(width), &ey.at(width));
        mx.push(FALSE);
        let above = self.less(&my, &mx);
        let wraps = self.and(adjacent, above);
        let small = self.and(less, wraps ^ 1);
        let short = blast::sub(self.g, &two, &mx);
        let word = self.mux(less, &short, &near);
        let exp = self.mux_int(less, &ex, &ey);
        let flip = self.g.mux(less, TRUE, down);
        let sign = self.g.xor(x.sign, flip);
        // The remainder is a multiple of the smallest subnormal, and exact.
        let (word, count) = self.normalize(&word, |_| TRUE);
        let nothing = word[w - 1] ^ 1;
        let exp = self.add(&exp, &Int::konst(2), FALSE);
        let exp = self.sub(&exp, &Int::unsigned(count));
        let tail = word[2..w - 1].to_vec();
        let keep = self.or(small, y.inf);
        let exp = self.mux_int(keep, &x.exp, &exp);
        let tail = self.mux(keep, &x.frac, &tail);
        let cancelled = self.g.and_all(&[nothing, less ^ 1, y.inf ^ 1]);
        let zero = self.or(x.zero, cancelled);
        let keep = self.or(keep, zero);
        let sign = self.g.mux(keep, x.sign, sign);
        let nan = self.any(&[x.nan, y.nan, x.inf, y.zero]);
        let special = Special {
            nan,
            inf: FALSE,
            zero: self.and(zero, nan ^ 1),
        };
        let exp = exp.within(f.least, f.top - 1);
        let value = Value::new(self, f, sign, exp, &tail, FALSE);
        self.round(f, RoundingMode::Rne, value, special, true)
    }

    /// `a < b`, a NaN's place not said, with `−0 < +0`.
    fn below(&mut self, x: &Un, y: &Un) -> L {
        let (less, equal) = self.compare(x, y);
        let more = self.and(less ^ 1, equal ^ 1);
        self.signed(x.sign, y.sign, less, more)
    }

    /// Whether one float is before another, by their signs and magnitudes.
    pub fn signed(&mut self, a: L, b: L, less: L, more: L) -> L {
        let positive = self.g.and_all(&[a ^ 1, b ^ 1, less]);
        let negative = self.g.and_all(&[a, b, more]);
        let apart = self.and(a, b ^ 1);
        self.any(&[positive, negative, apart])
    }

    pub fn min_floats(&mut self, x: &Un, y: &Un, max: bool) -> Un {
        let other = if max {
            self.below(x, y)
        } else {
            self.below(y, x)
        };
        let other = self.and(other, y.nan ^ 1);
        let other = self.or(other, x.nan);
        self.select(other, y, x)
    }

    /// `c ? x : y`.
    pub fn select(&mut self, c: L, x: &Un, y: &Un) -> Un {
        Un {
            sign: self.g.mux(c, x.sign, y.sign),
            nan: self.g.mux(c, x.nan, y.nan),
            inf: self.g.mux(c, x.inf, y.inf),
            zero: self.g.mux(c, x.zero, y.zero),
            exp: self.mux_int(c, &x.exp, &y.exp),
            frac: self.mux(c, &x.frac, &y.frac),
        }
    }

    /// `x < y`, or `x ≤ y`, or `x = y` as floats.
    pub fn relation(&mut self, x: &Un, y: &Un, less: bool, equal: bool) -> L {
        let (below, same) = self.compare(x, y);
        // The zeros are one number.
        let zeros = self.and(x.zero, y.zero);
        let alike = self.g.xnor(x.sign, y.sign);
        let alike = self.or(alike, zeros);
        let mut holds = FALSE;
        if equal {
            holds = self.and(same, alike);
        }
        if less {
            let more = self.and(below ^ 1, same ^ 1);
            let before = self.signed(x.sign, y.sign, below, more);
            let before = self.and(before, zeros ^ 1);
            holds = self.or(holds, before);
        }
        self.g.and_all(&[holds, x.nan ^ 1, y.nan ^ 1])
    }

    pub fn convert_float(&mut self, from: &F, to: &F, rm: RoundingMode, x: &Un) -> Un {
        let shift = to.bias - from.bias;
        let exp = self.add(&x.number(from), &Int::konst(shift), FALSE);
        let special = Special {
            nan: x.nan,
            inf: x.inf,
            zero: x.zero,
        };
        // Whether the smallest number of the one is a multiple of that of the other.
        let exact = from.least + shift >= to.least;
        let value = Value::new(self, to, x.sign, exp, &x.frac, FALSE);
        self.round(to, rm, value, special, exact)
    }

    pub fn float_of_int(&mut self, f: &F, rm: RoundingMode, v: &[L], signed: bool) -> Un {
        let n = v.len();
        let sign = if signed { v[n - 1] } else { FALSE };
        let flipped: Bits = v.iter().map(|&l| self.g.xor(l, sign)).collect();
        let magnitude = self.increment(&flipped, sign);
        let (word, count) = if n > 1 {
            self.normalize(&magnitude, |_| TRUE)
        } else {
            (magnitude, vec![FALSE])
        };
        let top = f.bias + n as i64 - 1;
        let exp = self.sub(&Int::konst(top), &Int::unsigned(count));
        let special = Special {
            nan: FALSE,
            inf: FALSE,
            zero: word[n - 1] ^ 1,
        };
        let exp = exp.within(f.bias, top);
        // (The value of a zero has its sign bit clear.)
        let value = Value::new(self, f, sign, exp, &word[..n - 1], FALSE);
        self.round(f, rm, value, special, false)
    }

    /// `x` as an integer of `n` bits, the nearest one there is, and 0 for a NaN.
    pub fn int_of_float(
        &mut self,
        f: &F,
        rm: RoundingMode,
        x: &Un,
        n: usize,
        signed: bool,
    ) -> Bits {
        // The leading one at the top of the integer, and bits below the point for the rest.
        let below = f.p.saturating_sub(n).max(1);
        let mut word = vec![FALSE; n + below - f.p];
        word.extend(x.sig());
        let down = self.sub(&Int::konst(f.bias + n as i64 - 1), &x.exp);
        let huge = self.or(down.sign(), x.inf);
        let (word, lost) = self.shift_out(&word, &down.bits[..down.bits.len() - 1]);
        let (fraction, whole) = word.split_at(below);
        let (&guard, rest) = fraction.split_last().expect("a place below the point");
        let rest = self.any(rest);
        let rest = self.or(rest, lost);
        let up = self.round_up(rm, x.sign, whole[0], guard, rest);
        if !signed {
            let mut wide = whole.to_vec();
            wide.push(FALSE);
            let mut value = self.increment(&wide, up);
            let carry = value.pop().expect("a carry");
            let full = self.or(huge, carry);
            // Everything below 0 is nearest to it.
            let none = self.or(x.sign, x.nan) ^ 1;
            return (value.into_iter())
                .map(|l| {
                    let l = self.g.or(l, full);
                    self.g.and(l, none)
                })
                .collect();
        }
        // −(whole + up) is ¬whole + ¬up.
        let flipped: Bits = whole.iter().map(|&l| self.g.xor(l, x.sign)).collect();
        let carry = self.g.xor(up, x.sign);
        let value = self.increment(&flipped, carry);
        let above = self.and(value[n - 1], x.sign ^ 1);
        let full = self.any(&[huge, whole[n - 1], above]);
        let mut nearest = vec![x.sign ^ 1; n];
        nearest[n - 1] = x.sign;
        let value = self.mux(full, &nearest, &value);
        value.iter().map(|&l| self.g.and(l, x.nan ^ 1)).collect()
    }
}
