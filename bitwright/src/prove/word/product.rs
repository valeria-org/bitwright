//! Prove high halves of products assembled from half-width digits.
//!
//! Let B = 2^h, so a word has modulus B². Expand the reference
//! product P by writing each operand as lo + B·hi, with signed or
//! unsigned hi according to its extension. Subtract B² times the
//! proposed high word, keeping powers of B symbolic. It suffices that
//! the remainder consists of at most one low digit at each of B⁰ and
//! B¹. Then 0 ≤ remainder < B² and the upper words agree modulo B².

use super::{Context, OpCode};
use crate::engine::{Allowance, Budget};
use OpCode::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Digit {
    Low(u32),
    High(u32, bool),
}

#[derive(Clone, Copy)]
struct Range(i128, i128);

impl Range {
    fn product(self, y: Self) -> Self {
        let v = [self.0 * y.0, self.0 * y.1, self.1 * y.0, self.1 * y.1];
        Self(*v.iter().min().unwrap(), *v.iter().max().unwrap())
    }
}

struct Expansion<'a> {
    cx: &'a Context,
    operands: [u32; 2],
    half: u16,
    // power of B, digit, optional second factor, signed coefficient
    terms: BTreeMap<(u8, Digit, Option<Digit>), i16>,
}

impl Expansion<'_> {
    fn base(&self) -> i128 {
        1i128 << self.half
    }
    fn range(&self, digit: Digit) -> Range {
        let base = self.base();
        if matches!(digit, Digit::High(_, true)) {
            Range(-base / 2, base / 2 - 1)
        } else {
            Range(0, base - 1)
        }
    }

    fn record(&mut self, power: u8, x: Digit, y: Option<Digit>, coeff: i16) {
        let key = match y {
            Some(y) if y < x => (power, y, Some(x)),
            _ => (power, x, y),
        };
        // At most two terms per visited node plus the four reference terms.
        *self.terms.entry(key).or_default() += coeff;
    }

    fn shift(&self, id: u32) -> Option<(u32, bool)> {
        let n = self.cx.node(id);
        match n.op {
            LShr | AShr if self.cx.const_val(n.b)?.to_u64()? == u64::from(self.half) => {
                Some((n.a, n.op == AShr))
            }
            Zext | Sext => {
                let t = self.cx.node(n.a);
                (t.op == Extract
                    && t.width == self.half
                    && t.b == u32::from(self.half)
                    && self.cx.wid(t.a) == 2 * self.half)
                    .then_some((t.a, n.op == Sext))
            }
            _ => None,
        }
    }

    fn digit(&self, id: u32) -> Option<Digit> {
        let n = self.cx.node(id);
        if n.op == And {
            for (x, k) in [(n.a, n.b), (n.b, n.a)] {
                if self.cx.const_val(k).and_then(|v| v.to_u128()) == Some((self.base() - 1) as u128)
                {
                    return Some(Digit::Low(x));
                }
            }
        }
        if n.op == Zext {
            let t = self.cx.node(n.a);
            if t.op == Extract
                && t.width == self.half
                && t.b == 0
                && self.cx.wid(t.a) == 2 * self.half
            {
                return Some(Digit::Low(t.a));
            }
        }
        let (x, signed) = self.shift(id)?;
        self.operands.contains(&x).then_some(Digit::High(x, signed))
    }

    /// Read B^power times an expression. At power two the top-level
    /// arithmetic can wrap freely modulo B⁴. Below a shift, establish
    /// that every intermediate agrees with its integer interpretation.
    fn read(&mut self, id: u32, power: u8, signed: bool, coeff: i16) -> Option<Range> {
        let n = self.cx.node(id);
        let value = if let Some(d) = self.digit(id) {
            self.record(power, d, None, coeff);
            self.range(d)
        } else if n.op == Mul {
            let x = self.digit(n.a)?;
            let y = self.digit(n.b)?;
            let (a, b) = (self.range(x), self.range(y));
            // An unsigned multiply cannot read negative signed digits as
            // integers when the result feeds another shift.
            if power < 2 && !signed && (a.0 < 0 || b.0 < 0) {
                return None;
            }
            self.record(power, x, Some(y), coeff);
            a.product(b)
        } else if matches!(n.op, Add | Sub) {
            let a = self.read(n.a, power, signed, coeff)?;
            let b = self.read(n.b, power, signed, if n.op == Sub { -coeff } else { coeff })?;
            if power == 2 {
                return Some(Range(0, 0));
            }
            if n.op == Add {
                Range(a.0.checked_add(b.0)?, a.1.checked_add(b.1)?)
            } else {
                Range(a.0.checked_sub(b.1)?, a.1.checked_sub(b.0)?)
            }
        } else {
            let (x, arithmetic) = self.shift(id)?;
            // B·floor(x/B) = x − low(x), also for a negative signed x.
            let k = power.checked_sub(1)?;
            let r = self.read(x, k, arithmetic, coeff)?;
            self.record(k, Digit::Low(x), None, -coeff);
            Range(r.0 >> self.half, r.1 >> self.half)
        };
        let modulus = self.base() * self.base();
        let lower = if signed { -modulus / 2 } else { 0 };
        (power == 2 || value.0 >= lower && value.1 < lower + modulus).then_some(value)
    }

    fn check(mut self, signs: [bool; 2], candidate: u32) -> Option<()> {
        let [x, y] = self.operands;
        for (i, u) in [Digit::Low(x), Digit::High(x, signs[0])]
            .into_iter()
            .enumerate()
        {
            for (j, v) in [Digit::Low(y), Digit::High(y, signs[1])]
                .into_iter()
                .enumerate()
            {
                self.record((i + j) as u8, u, Some(v), 1);
            }
        }
        self.read(candidate, 2, false, -1)?;
        let mut used = [false; 2];
        for ((power, digit, factor), c) in self.terms {
            if c == 0 {
                continue;
            }
            if c != 1 || factor.is_some() || !matches!(digit, Digit::Low(_)) {
                return None;
            }
            let occupied = used.get_mut(usize::from(power))?;
            if *occupied {
                return None;
            }
            *occupied = true;
        }
        Some(())
    }
}

fn reference(cx: &Context, id: u32) -> Option<([u32; 2], [bool; 2])> {
    let n = cx.node(id);
    if n.op == UMulHi {
        return Some(([n.a, n.b], [false, false]));
    }
    if n.op != Extract || n.b != u32::from(n.width) {
        return None;
    }
    let product = cx.node(n.a);
    if product.op != Mul || product.width != 2 * n.width {
        return None;
    }
    let a = cx.node(product.a);
    let b = cx.node(product.b);
    if !matches!(a.op, Zext | Sext)
        || !matches!(b.op, Zext | Sext)
        || cx.wid(a.a) != n.width
        || cx.wid(b.a) != n.width
    {
        return None;
    }
    Some(([a.a, b.a], [a.op == Sext, b.op == Sext]))
}

pub(super) fn same(cx: &Context, id: u32, allowance: &mut Allowance) -> bool {
    const COST: u64 = 2048;
    let n = cx.node(id);
    let meta = cx.meta[id as usize];
    if !matches!(n.op, Eq | Ne)
        || meta.tree > 128
        || meta.height > 20
        || allowance.remaining().pass_work < COST
    {
        return false;
    }
    let width = cx.wid(n.a);
    // Each digit product and the full word modulus must fit in i128.
    if !(2..=126).contains(&width) || !width.is_multiple_of(2) {
        return false;
    }
    for (spec, candidate) in [(n.a, n.b), (n.b, n.a)] {
        if let Some((operands, signs)) = reference(cx, spec) {
            allowance.spend(&Budget::ZERO.with_pass_work(COST));
            let trial = Expansion {
                cx,
                operands,
                half: width / 2,
                terms: BTreeMap::new(),
            };
            return trial.check(signs, candidate).is_some();
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinOp, BitVec, CmpOp, Error, Expr, Width};

    fn extend(cx: &mut Context, x: Expr, to: Width, signed: bool) -> Result<Expr, Error> {
        if signed {
            cx.sext(x, to)
        } else {
            cx.zext(x, to)
        }
    }
    fn shift(signed: bool) -> BinOp {
        if signed { BinOp::AShr } else { BinOp::LShr }
    }

    #[test]
    fn digit_products_require_exact_carries() -> Result<(), Error> {
        for bits in [4, 8, 32, 64, 126, 128] {
            for (sx, sy) in [(false, false), (false, true), (true, false), (true, true)] {
                let mut cx = Context::new();
                let (w, wide) = (Width::new(bits)?, Width::new(2 * bits)?);
                let x = cx.symbol("x", w)?;
                let y = cx.symbol("y", w)?;
                let xx = extend(&mut cx, x, wide, sx)?;
                let yy = extend(&mut cx, y, wide, sy)?;
                let full = cx.mul(xx, yy)?;
                let reference = cx.extract(full, bits, w)?;
                let count = cx.constant(&BitVec::wrapping_from_u64(w, u64::from(bits / 2)))?;
                let mask =
                    cx.constant(&BitVec::wrapping_from_u64(w, u64::MAX >> (64 - bits / 2)))?;
                let a = cx.bin(BinOp::And, x, mask)?;
                let b = cx.bin(BinOp::And, y, mask)?;
                let u = cx.bin(shift(sx), x, count)?;
                let v = cx.bin(shift(sy), y, count)?;
                let ab = cx.mul(b, a)?;
                let ub = cx.mul(u, b)?;
                let av = cx.mul(a, v)?;
                let high = cx.mul(v, u)?;
                let low_carry = cx.bin(BinOp::LShr, ab, count)?;
                let mid = cx.add(ub, low_carry)?;
                let rem = cx.bin(BinOp::And, mask, mid)?;
                let rest = cx.add(av, rem)?;
                let next = cx.bin(shift(sy), rest, count)?;
                let sum = cx.add(next, high)?;
                for wrong in [false, true] {
                    let carry = cx.bin(shift(sx ^ wrong), mid, count)?;
                    let candidate = cx.add(carry, sum)?;
                    let cmp = cx.cmp(CmpOp::Ne, candidate, reference)?;
                    let mut fuel = Allowance::new(Budget::UNLIMITED);
                    assert_eq!(
                        same(&cx, cmp.index(), &mut fuel),
                        !wrong && bits <= 126,
                        "{bits} {sx} {sy} {wrong}"
                    );
                    assert!(!same(&cx, cmp.index(), &mut Allowance::new(Budget::ZERO)));
                    if !sx && !sy {
                        let top = cx.bin(BinOp::UMulHi, x, y)?;
                        let eq = cx.cmp(CmpOp::Eq, top, candidate)?;
                        assert_eq!(same(&cx, eq.index(), &mut fuel), !wrong && bits <= 126);
                    }
                    if bits == 4 {
                        let mut counterexample = false;
                        for i in 0..256 {
                            let env = [
                                ("x".into(), BitVec::wrapping_from_u64(w, i)),
                                ("y".into(), BitVec::wrapping_from_u64(w, i >> 4)),
                            ];
                            counterexample |= !cx.eval(&[cmp], &env[..])?[0].is_zero();
                        }
                        assert_eq!(counterexample, wrong);
                    }
                }
            }
        }
        Ok(())
    }
}
