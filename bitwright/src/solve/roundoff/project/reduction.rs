//! Upper bounds for a scaled index after rounded range reduction.
//!
//! Given a bounded nonnegative input y and finite constants b >= 0,
//! c > 0, form q by converting round(round(y+b)/c) to an integer.
//! In range, q is at least (y+b-e_add)/c - e_div - 1 in every mode.
//! Thus r = round(y-round(q*c)) is at most
//! c-b + e_add + c*e_div + e_mul + e_sub.
//! For -r the bound uses b in place of c-b when the quotient cast
//! rounds down, and b+c in other modes. In both directions a separate
//! nonnegative guard on the chosen residual is required to bound an index
//! obtained by scaling, rounding, integer conversion and extension.
//! Every floating point and integer conversion must stay in range.

use super::super::{Mag, bias, literal, opposite, small};
use super::{Context, Counter, FpFormat, FpOp, Links, Meter, OpCode, cast};
use crate::RoundingMode;

fn positive_part(a: Mag, b: Mag) -> Mag {
    if a <= b {
        return Mag::ZERO;
    }
    if b == Mag::ZERO {
        return a;
    }
    // Truncating the subtrahend toward zero rounds the difference up.
    let shifted = b.sig.checked_shr((a.top - b.top) as u32).unwrap_or(0);
    Mag::normalize(u128::from(a.sig - shifted), a.top - 63)
}

// A full spacing unit covers directed and nearest rounding, including
// the subnormal grid. Restrict exact magnitudes to a safe finite range.
fn error(f: FpFormat, x: Mag) -> Option<Mag> {
    if x == Mag::ZERO {
        return Some(x);
    }
    if x > Mag::power(bias(f)) {
        return None;
    }
    Some(Mag::power(x.top.max(1 - bias(f)) + 1 - f.sb() as i32))
}

fn nonnegative(cx: &Context, id: u32, f: FpFormat) -> Option<Mag> {
    let (neg, m) = literal(cx, id, f)?;
    (!neg || m == Mag::ZERO).then_some(m)
}

fn pairs(cx: &Context, id: u32) -> [(u32, u32); 2] {
    let n = cx.node(id);
    [(n.a, n.b), (n.b, n.a)]
}

mod aliases;

struct Reduction<'a> {
    cx: &'a Context,
    atoms: &'a [(u32, bool)],
    links: Option<&'a Links>,
}

impl Reduction<'_> {
    // A typed FP alias may identify distinct NaN bit patterns. Follow
    // such definitions only within the given numeric interpretation.
    fn resolve(&self, id: u32, f: FpFormat) -> Option<u32> {
        match self.links {
            Some(links) => links.resolve(self.cx, id, f),
            None => Some(id),
        }
    }

    // Both signed zeros compare identically. Sign reversal and adding zero
    // preserve a numerical value up to sign, even at infinities and NaNs.
    fn base(&self, mut id: u32, f: FpFormat) -> Option<(u32, bool)> {
        let cx = self.cx;
        let mut flip = false;
        for _ in 0..4 {
            id = self.resolve(id, f)?;
            if let Some(x) = opposite(cx, id, f) {
                id = x;
                flip = !flip;
            } else if cx.node(id).op == OpCode::FAdd
                && cx.fp_desc(id).is_some_and(|d| d.format == f)
                && let Some((x, _)) = pairs(cx, id)
                    .into_iter()
                    .find(|&(_, k)| nonnegative(cx, k, f) == Some(Mag::ZERO))
            {
                id = x;
            } else {
                break;
            }
        }
        Some((id, flip))
    }

    // Decode nonnegative constant bounds. Only after finiteness is proved
    // may a negated comparison be reversed without admitting a NaN.
    fn bounds(&self, id: u32, f: FpFormat, finite: bool) -> Option<Option<Mag>> {
        let cx = self.cx;
        let (target, neg) = self.base(id, f)?;
        let mut lo = false;
        let mut hi = None::<Mag>;
        for &(i, pos) in self.atoms {
            if !pos && !finite {
                continue;
            }
            let Some(d) = cx.fp_desc(i) else {
                continue;
            };
            if d.format != f || !matches!(d.op, FpOp::Le | FpOp::Lt) {
                continue;
            }
            let n = cx.node(i);
            for (x, k, upper) in [(n.a, n.b, pos), (n.b, n.a, !pos)] {
                let Some((negative, m)) = literal(cx, k, f) else {
                    continue;
                };
                let Some((root, sign)) = self.base(x, f) else {
                    continue;
                };
                let reverse = sign != neg;
                if root != target || negative != reverse && m != Mag::ZERO {
                    continue;
                }
                if upper != reverse {
                    hi = Some(hi.map_or(m, |v| v.min(m)));
                } else {
                    lo = true;
                }
            }
        }
        lo.then_some(hi)
    }
}

fn scaled(cx: &Context, id: u32, f: FpFormat) -> Option<(u32, Mag)> {
    let n = cx.node(id);
    match n.op {
        OpCode::FMul if cx.fp_desc(id)?.format == f => pairs(cx, id)
            .into_iter()
            .find_map(|(x, k)| Some((x, nonnegative(cx, k, f)?))),
        OpCode::FAdd if n.a == n.b && cx.fp_desc(id)?.format == f => Some((n.a, Mag::power(1))),
        _ => Some((id, Mag::power(0))),
    }
}

struct Cast {
    value: u32,
    f: FpFormat,
    signed: bool,
    width: u16,
    mode: RoundingMode,
    guard: Option<(u32, bool)>,
}
impl Cast {
    fn parse(cx: &Context, id: u32) -> Option<Self> {
        let n = cx.node(id);
        let (raw, guard) = if n.op == OpCode::Select {
            if matches!(cx.node(n.b).op, OpCode::FToS | OpCode::FToU) {
                (n.b, Some((n.a, true)))
            } else {
                (n.c, Some((n.a, false)))
            }
        } else {
            (id, None)
        };
        let d = cx.fp_desc(raw)?;
        let (signed, mode) = match d.op {
            FpOp::ToSInt(m, _) => (true, m),
            FpOp::ToUInt(m, _) => (false, m),
            _ => return None,
        };
        small(d.format).then_some(Self {
            value: cx.node(raw).a,
            f: d.format,
            signed,
            width: cx.wid(raw),
            mode,
            guard,
        })
    }

    fn accepts(&self, cx: &Context, max: Mag) -> Option<()> {
        // A representable integer power of two encloses the input and
        // every rounded image. Require an exact conversion back to FP
        // and a clear sign bit even for an unsigned result.
        let f = self.f;
        let p = (max.top + 1).max(0);
        if p > bias(f) || p > f.sb() as i32 || p + 1 >= i32::from(self.width) {
            return None;
        }
        if let Some((gate, yes)) = self.guard {
            let high = i64::from(p + bias(f)) << (f.sb() - 1);
            if cast::interval_gate(cx, gate, (self.value, f), high)? != yes {
                return None;
            }
        }
        Some(())
    }
}

impl Reduction<'_> {
    fn residual(&self, source: u32, f: FpFormat) -> Option<Mag> {
        let cx = self.cx;
        let (r, flipped) = self.base(source, f)?;
        if cx.node(r).op != OpCode::FAdd || cx.fp_desc(r)?.format != f {
            return None;
        }
        // Either term could have a flipped sign. Only the complete
        // reduction pattern supplies an upper bound.
        for (y, negative) in pairs(cx, r) {
            if let Some(product) = opposite(cx, negative, f)
                && let Some(upper) = self.reduce(y, product, f, flipped)
            {
                self.bounds(source, f, true)?;
                return Some(upper);
            }
        }
        None
    }

    fn reduce(&self, y: u32, product: u32, f: FpFormat, flipped: bool) -> Option<Mag> {
        let cx = self.cx;
        let product = self.resolve(product, f)?;
        let (converted, c) = scaled(cx, product, f)?;
        let converted = self.resolve(converted, f)?;
        let back = cx.fp_desc(converted)?;
        if c == Mag::ZERO || back.format != f {
            return None;
        }
        let cast = Cast::parse(cx, cx.node(converted).a)?;
        if cast.f != f
            || !matches!(
                (cast.signed, back.op),
                (true, FpOp::FromSInt(_)) | (false, FpOp::FromUInt(_))
            )
        {
            return None;
        }
        let value = self.resolve(cast.value, f)?;
        let div = cx.node(value);
        if div.op != OpCode::FDiv
            || cx.fp_desc(value)?.format != f
            || nonnegative(cx, div.b, f)? != c
        {
            return None;
        }
        let numerator = self.resolve(div.a, f)?;
        let b = if numerator == y {
            Mag::ZERO
        } else {
            if cx.node(numerator).op != OpCode::FAdd || cx.fp_desc(numerator)?.format != f {
                return None;
            }
            let (_, offset) = pairs(cx, numerator)
                .into_iter()
                .find(|&(input, _)| input == y)?;
            nonnegative(cx, offset, f)?
        };
        let max = self.bounds(y, f, false)??;
        let sum = max.add(b);
        let e_add = error(f, sum)?;
        // The numerator fits 127 bits. Round the fixed-point quotient up
        // before recovering its binary scale. The positive divisor is exact.
        let numerator = sum.add(e_add);
        let quotient = if numerator == Mag::ZERO {
            Mag::ZERO
        } else {
            let units = (u128::from(numerator.sig) << 63).div_ceil(u128::from(c.sig));
            Mag::normalize(units, numerator.top - c.top - 63)
        };
        let e_div = error(f, quotient)?;
        let rounded = quotient.add(e_div);
        cast.accepts(cx, rounded)?;
        let prod = rounded.add(Mag::power(0)).mul(c);
        let e_mul = error(f, prod)?;
        let e_sub = error(f, max.add(prod).add(e_mul))?;
        // When the nonnegative quotient is truncated or rounded down,
        // the integer is at most the rounded quotient. Otherwise add
        // one full integer unit before multiplying by the period.
        let offset = if !flipped {
            positive_part(c, b)
        } else if matches!(cast.mode, RoundingMode::Rtz | RoundingMode::Rtn) {
            b
        } else {
            b.add(c)
        };
        Some(offset.add(e_add).add(e_div.mul(c)).add(e_mul).add(e_sub))
    }

    fn index(&self, id: u32) -> Option<u128> {
        let cx = self.cx;
        let n = cx.node(id);
        let (mut integer, stride) = match n.op {
            OpCode::Mul => pairs(cx, id)
                .into_iter()
                .find_map(|(x, k)| Some((x, cx.const_val(k)?.to_u64()?)))?,
            OpCode::Shl => (
                n.a,
                1u64.checked_shl(cx.const_val(n.b)?.to_u64()?.try_into().ok()?)?,
            ),
            _ => (id, 1),
        };
        let n = cx.node(integer);
        if matches!(n.op, OpCode::Zext | OpCode::Sext) {
            integer = n.a;
        }
        let cast = Cast::parse(cx, integer)?;
        let (r, scale) = scaled(cx, self.resolve(cast.value, cast.f)?, cast.f)?;
        let magnitude = self.residual(r, cast.f)?.mul(scale);
        let result = magnitude.add(error(cast.f, magnitude)?);
        cast.accepts(cx, result)?;
        let floor = if result.top < 0 {
            0
        } else {
            result.sig >> (63 - result.top)
        };
        let ceil = floor + u64::from(!matches!(cast.mode, RoundingMode::Rtz | RoundingMode::Rtn));
        Some(u128::from(ceil) * u128::from(stride))
    }
}

pub(super) fn through_links(
    cx: &Context,
    atoms: &[(u32, bool)],
    links: &Links,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    aliases::conflict(
        &Reduction {
            cx,
            atoms,
            links: Some(links),
        },
        meter,
    )
}

pub(super) fn conflict(cx: &Context, atoms: &[(u32, bool)], meter: &mut Meter<'_>) -> Option<bool> {
    const REDUCE: u128 = (1 << OpCode::FDiv as u8) | (1 << OpCode::FAdd as u8);
    const CAST: u128 = (1 << OpCode::FToS as u8) | (1 << OpCode::FToU as u8);
    if atoms.len() > 32 {
        return Some(false);
    }
    let direct = Reduction {
        cx,
        atoms,
        links: None,
    };
    let mut remaining = 4u8;
    for &(id, pos) in atoms {
        let n = cx.node(id);
        if !matches!(n.op, OpCode::Ult | OpCode::Ule) || cx.wid(n.a) > 64 {
            continue;
        }
        let (k, expr) = if pos { (n.a, n.b) } else { (n.b, n.a) };
        let ops = cx.meta[expr as usize].ops;
        if ops & REDUCE != REDUCE || ops & CAST == 0 {
            continue;
        }
        let Some(limit) = cx.const_val(k).and_then(|v| v.to_u64()) else {
            continue;
        };
        remaining = remaining.checked_sub(1)?;
        meter.visit().ok()?;
        meter
            .charge(Counter::PassWork, 256 + 32 * atoms.len() as u64)
            .ok()?;
        // A strict upper bound by an unsigned constant also excludes
        // wraparound of the final byte offset.
        if direct.index(expr).is_some_and(|v| v < u128::from(limit)) {
            meter.deadline_now().ok()?;
            return Some(true);
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BitVec, CmpOpExt, Error, Width, prove};

    #[test]
    fn spacing_covers_the_subnormal_grid_and_declines_overflow() -> Result<(), Error> {
        let f = FpFormat::new(4, 5)?;
        let unit = Mag::power(-10);
        assert_eq!(error(f, Mag::ZERO), Some(Mag::ZERO));
        assert_eq!(error(f, Mag::power(-32)), Some(unit));
        assert_eq!(error(f, Mag::power(-6)), Some(unit));
        assert_eq!(error(f, Mag::power(7)), Some(Mag::power(3)));
        assert_eq!(error(f, Mag::power(7).add(unit)), None);
        let one = Mag::power(0);
        assert_eq!(positive_part(one, one), Mag::ZERO);
        assert_eq!(positive_part(one, Mag::power(-1)), Mag::power(-1));
        assert_eq!(positive_part(one, Mag::power(-64)), one);
        Ok(())
    }

    #[test]
    fn reduced_index_requires_ordered_input_and_nonnegative_result() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let y = cx.symbol("y", f.width())?;
        let zero = cx.constant(&BitVec::from_f32(-0.0))?;
        let cap = cx.constant(&BitVec::from_f32(32.0))?;
        let b = cx.constant(&BitVec::from_f32(1.5))?;
        let c = cx.constant(&BitVec::from_f32(3.0))?;
        let d = cx.constant(&BitVec::from_f32(2.0))?;
        let lo = cx.fp(FpOp::Le, f, &[zero, y])?;
        let hi = cx.fp(FpOp::Le, f, &[y, cap])?;
        let below = cx.fp(FpOp::Lt, f, &[y, zero])?;
        let above = cx.fp(FpOp::Lt, f, &[cap, y])?;
        let maybe_nan = cx.not(below)?;
        let maybe_nan_hi = cx.not(above)?;
        let limit = cx.constant_u64(Width::W32, 8)?;
        let at_two = cx.constant_u64(Width::W32, 2)?;
        let minus_one = cx.constant_u64(Width::W16, 0xffff)?;
        for mode in RoundingMode::ALL {
            let sum = cx.fp(FpOp::Add(mode), f, &[b, y])?;
            let u = cx.fp(FpOp::Div(mode), f, &[sum, c])?;
            for signed in [false, true] {
                let (cast, back) = if signed {
                    (FpOp::ToSInt(mode, Width::W16), FpOp::FromSInt(mode))
                } else {
                    (FpOp::ToUInt(mode, Width::W16), FpOp::FromUInt(mode))
                };
                let q = cx.fp(cast, f, &[u])?;
                let q = cx.fp(back, f, &[q])?;
                let p = cx.fp(FpOp::Mul(mode), f, &[q, c])?;
                let r = cx.fp_sub(f, mode, y, p)?;
                let neg = cx.fp(FpOp::Lt, f, &[r, zero])?;
                let guard = cx.not(neg)?;
                let z = cx.fp(FpOp::Mul(mode), f, &[r, d])?;
                let raw = cx.fp(cast, f, &[z])?;
                let ext = cx.sext(raw, Width::W32)?;
                let goal = cx.cmp(CmpOpExt::Ule, limit, ext)?;
                let boundary = cx.cmp(CmpOpExt::Ule, at_two, ext)?;
                let wrong = cx.select(neg, raw, minus_one)?;
                let wrong = cx.sext(wrong, Width::W32)?;
                let other = cx.cmp(CmpOpExt::Ule, limit, wrong)?;
                let check = |roots: &[_], cfg: &mut prove::Config| {
                    super::super::conflict(&cx, roots, cfg, None)
                };
                let roots = [lo, hi, guard, goal];
                let mut cfg = prove::Config::default();
                let start = cfg.simplify_budget;
                assert!(check(&roots, &mut cfg));
                let work = start.pass_work - cfg.simplify_budget.pass_work;
                assert!(work <= 1024);
                cfg.simplify_budget = start.with_pass_work(work - 1);
                assert!(!check(&roots, &mut cfg));
                for miss in [
                    [maybe_nan, maybe_nan_hi, guard, goal],
                    [lo, hi, neg, goal],
                    [lo, hi, guard, boundary],
                    [lo, hi, guard, other],
                ] {
                    assert!(!check(&miss, &mut prove::Config::default()));
                }
                assert!(!check(&[hi, guard, goal], &mut prove::Config::default()));
                assert!(!check(&[lo, guard, goal], &mut prove::Config::default()));
            }
        }
        Ok(())
    }
}
