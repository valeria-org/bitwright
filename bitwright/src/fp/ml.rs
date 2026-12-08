//! Mixed-precision ML floating-point and quantization verification helpers:
//!
//! - Exact zero-double-rounding OCP FP8 E4M3FN conversions (`e4m3fn_to_fp`, `fp_to_e4m3fn`,
//!   both concrete and symbolic) supporting all five IEEE rounding modes and both saturating and
//!   non-saturating overflow policies.
//! - Zero-widening exact ULP distance (`ulp_distance_expr`, `within_ulps`, `verify_within_ulps`),
//!   exact real-valued absolute and relative error predicates (`within_abs_error`,
//!   `within_rel_error`), and FMA contraction checks (`fma_vs_unfused_within_ulps`,
//!   `fma_exact_equal`).
//! - Affine integer quantization verification ([`QuantScheme`]: symmetric and asymmetric
//!   `i8`/`u8`/`i4`/`u4` quantization, dequantization, round-trip exactness, and error bounds).

use crate::error::{Error, WidthError};
use crate::expr::{Context, Expr};
use crate::ops::{BinOp, CmpOpExt};
use crate::{BitVec, Width};

use super::{FpCmpOp, FpFormat, FpOp, FpTest, RoundingMode};

/// Overflow policy when converting to OCP FP8 E4M3FN (which has no infinities and maximum finite
/// magnitude `448.0 = 0x7e`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum E4m3Overflow {
    /// Non-saturating: overflow away from zero produces NaN (`0x7f`), while rounding toward zero
    /// (`RTZ`, `RTN` for positive, `RTP` for negative) rounds finite overflows to `±448.0`.
    Nan,
    /// Saturating: any overflow (including `±∞`) clamps to `±448.0` (`0x7e` / `0xfe`); only NaN
    /// inputs produce NaN (`0x7f`).
    Saturate,
}

/// How special floating-point values (`NaN`, `±∞`) are handled by error/ULP predicates.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum SpecialPolicy {
    /// IEEE-style: NaNs never satisfy the predicate; `±∞` match only identical-sign `±∞`.
    Strict,
    /// Require both operands to be finite; any NaN or `±∞` fails the predicate.
    FiniteOnly,
    /// NaN matches NaN, `+∞` matches `+∞`, and `-∞` matches `-∞`.
    MatchSpecials,
}

/// Returns the 8-bit OCP FP8 E4M3FN encoding of `±448.0` (`0x7e` or `0xfe`).
pub fn e4m3fn_max_finite(negative: bool) -> BitVec {
    BitVec::wrapping_from_u64(Width::W8, if negative { 0xfe } else { 0x7e })
}

/// Returns the 8-bit OCP FP8 E4M3FN NaN encoding (`0x7f` or `0xff`).
pub fn e4m3fn_nan(negative: bool) -> BitVec {
    BitVec::wrapping_from_u64(Width::W8, if negative { 0xff } else { 0x7f })
}

/// Concrete check whether an 8-bit OCP FP8 E4M3FN value is NaN (`(x & 0x7f) == 0x7f`).
pub fn e4m3fn_is_nan_val(x: &BitVec) -> Result<bool, WidthError> {
    if x.width() != Width::W8 {
        return Err(WidthError::Mismatch {
            left: 8,
            right: x.width().bits(),
        });
    }
    Ok((x.to_u64().unwrap_or(0) & 0x7f) == 0x7f)
}

/// Symbolic 1-bit predicate testing whether an 8-bit OCP FP8 E4M3FN expression is NaN.
pub fn e4m3fn_is_nan(cx: &mut Context, x: Expr) -> Result<Expr, Error> {
    let w = cx.width(x)?;
    if w != Width::W8 {
        return Err(WidthError::Mismatch {
            left: 8,
            right: w.bits(),
        }
        .into());
    }
    let mask = cx.constant_u64(Width::W8, 0x7f)?;
    let mag = cx.and(x, mask)?;
    cx.eq(mag, mask)
}

fn fp_pow2(fmt: FpFormat, exp: i32) -> BitVec {
    let bias = (1i64 << (fmt.eb() - 1)) - 1;
    let biased = (bias + i64::from(exp)) as u64;
    let w = fmt.width();
    let e_bv = BitVec::wrapping_from_u64(w, biased);
    let sh = BitVec::wrapping_from_u64(w, u64::from(fmt.sb() - 1));
    BitVec::bin_unchecked(BinOp::Shl, &e_bv, &sh)
}

/// Concrete exact conversion from 8-bit OCP FP8 E4M3FN to any IEEE [`FpFormat`] `to` under
/// rounding mode `rm` (zero double-rounding).
pub fn e4m3fn_to_fp_val(x: &BitVec, to: FpFormat, rm: RoundingMode) -> Result<BitVec, WidthError> {
    if x.width() != Width::W8 {
        return Err(WidthError::Mismatch {
            left: 8,
            right: x.width().bits(),
        });
    }
    let byte = x.to_u64().unwrap() as u8;
    let mag = byte & 0x7f;
    if mag == 0x7f {
        return Ok(to.nan());
    }
    // Every finite OCP E4M3FN value is 100% exactly representable in F16 (`eb = 5, sb = 11`).
    let f16_val = if mag < 0x78 {
        FpFormat::F8_E4M3_IEEE.convert(FpFormat::F16, rm, x)?
    } else {
        // `exp == 15` (`256..=448`): halve exponent (`byte - 0x08` -> `128..=224` in IEEE E4M3),
        // convert losslessly to F16, and multiply by 2.0 (exact exponent +1).
        let halved = BitVec::wrapping_from_u64(Width::W8, u64::from(byte - 0x08));
        let half_f16 = FpFormat::F8_E4M3_IEEE.convert(FpFormat::F16, RoundingMode::Rne, &halved)?;
        let two_f16 = fp_pow2(FpFormat::F16, 1);
        FpFormat::F16.mul(RoundingMode::Rne, &half_f16, &two_f16)?
    };
    if to == FpFormat::F16 {
        Ok(f16_val)
    } else {
        FpFormat::F16.convert(to, rm, &f16_val)
    }
}

/// Symbolic exact conversion from 8-bit OCP FP8 E4M3FN to any IEEE [`FpFormat`] `to` under
/// rounding mode `rm` (zero double-rounding).
pub fn e4m3fn_to_fp(
    cx: &mut Context,
    x: Expr,
    to: FpFormat,
    rm: RoundingMode,
) -> Result<Expr, Error> {
    let w = cx.width(x)?;
    if w != Width::W8 {
        return Err(WidthError::Mismatch {
            left: 8,
            right: w.bits(),
        }
        .into());
    }
    let mask7f = cx.constant_u64(Width::W8, 0x7f)?;
    let mag = cx.and(x, mask7f)?;
    let is_nan = cx.eq(mag, mask7f)?;
    let k78 = cx.constant_u64(Width::W8, 0x78)?;
    let is_high = cx.uge(mag, k78)?;

    let k08 = cx.constant_u64(Width::W8, 0x08)?;
    let halved = cx.sub(x, k08)?;

    // Convert directly into `to` when `to` losslessly represents all `128..=448` (`eb >= 5, sb >= 4`),
    // otherwise go through exact `F16` once so narrow targets (like `F8_E5M2`) round only once.
    if to.eb() >= 5 && to.sb() >= 4 {
        let low_conv = cx.fp(FpOp::Convert { to, rm }, FpFormat::F8_E4M3_IEEE, &[x])?;
        let half_conv = cx.fp(
            FpOp::Convert {
                to,
                rm: RoundingMode::Rne,
            },
            FpFormat::F8_E4M3_IEEE,
            &[halved],
        )?;
        let two = cx.constant(&fp_pow2(to, 1))?;
        let high_conv = cx.fp(FpOp::Mul(RoundingMode::Rne), to, &[half_conv, two])?;
        let nan = cx.constant(&to.nan())?;
        let fin = cx.select(is_high, high_conv, low_conv)?;
        cx.select(is_nan, nan, fin)
    } else {
        let low_f16 = cx.fp(
            FpOp::Convert {
                to: FpFormat::F16,
                rm: RoundingMode::Rne,
            },
            FpFormat::F8_E4M3_IEEE,
            &[x],
        )?;
        let half_f16 = cx.fp(
            FpOp::Convert {
                to: FpFormat::F16,
                rm: RoundingMode::Rne,
            },
            FpFormat::F8_E4M3_IEEE,
            &[halved],
        )?;
        let two_f16 = cx.constant(&fp_pow2(FpFormat::F16, 1))?;
        let high_f16 = cx.fp(
            FpOp::Mul(RoundingMode::Rne),
            FpFormat::F16,
            &[half_f16, two_f16],
        )?;
        let nan_f16 = cx.constant(&FpFormat::F16.nan())?;
        let f16_exact = cx.select(is_high, high_f16, low_f16)?;
        let f16_val = cx.select(is_nan, nan_f16, f16_exact)?;
        cx.fp(FpOp::Convert { to, rm }, FpFormat::F16, &[f16_val])
    }
}

/// Concrete exact zero-double-rounding conversion from any IEEE [`FpFormat`] `from` to 8-bit
/// OCP FP8 E4M3FN under rounding mode `rm` and [`E4m3Overflow`] policy.
pub fn fp_to_e4m3fn_val(
    x: &BitVec,
    from: FpFormat,
    rm: RoundingMode,
    overflow: E4m3Overflow,
) -> Result<BitVec, WidthError> {
    from.check(x)?;
    let sign = x.msb();
    if from.test(FpTest::Nan, x)? {
        return Ok(e4m3fn_nan(false));
    }
    if from.test(FpTest::Infinite, x)? {
        return Ok(match overflow {
            E4m3Overflow::Nan => e4m3fn_nan(false),
            E4m3Overflow::Saturate => e4m3fn_max_finite(sign),
        });
    }
    if from.eb() < 4 {
        // Every finite value has magnitude < 16 < 128: bit-identical to IEEE `(4, 4)`.
        return from.convert(FpFormat::F8_E4M3_IEEE, rm, x);
    }
    let abs_x = BitVec::bin_unchecked(BinOp::And, x, &BitVec::smax(from.width()));
    let c128 = fp_pow2(from, 7);
    if from.cmp(FpCmpOp::Lt, &abs_x, &c128)? {
        return from.convert(FpFormat::F8_E4M3_IEEE, rm, x);
    }
    // `|x| >= 128.0` and finite: `x * 0.5` is 100% exact (pure exponent -1 on normal).
    let half = fp_pow2(from, -1);
    let x_half = from.mul(rm, x, &half)?;
    let h = from.convert(FpFormat::F8_E4M3_IEEE, rm, &x_half)?;
    let h_byte = h.to_u64().unwrap() as u8;
    let h_mag = h_byte & 0x7f;
    if h_mag < 0x77 {
        Ok(BitVec::wrapping_from_u64(
            Width::W8,
            u64::from(h_byte + 0x08),
        ))
    } else {
        let clamp = matches!(overflow, E4m3Overflow::Saturate)
            || matches!(rm, RoundingMode::Rtz)
            || (matches!(rm, RoundingMode::Rtn) && !sign)
            || (matches!(rm, RoundingMode::Rtp) && sign);
        if clamp {
            Ok(e4m3fn_max_finite(sign))
        } else {
            Ok(e4m3fn_nan(false))
        }
    }
}

/// Symbolic exact zero-double-rounding conversion from any IEEE [`FpFormat`] `from` to 8-bit
/// OCP FP8 E4M3FN under rounding mode `rm` and [`E4m3Overflow`] policy.
pub fn fp_to_e4m3fn(
    cx: &mut Context,
    x: Expr,
    from: FpFormat,
    rm: RoundingMode,
    overflow: E4m3Overflow,
) -> Result<Expr, Error> {
    let fw = cx.width(x)?;
    if fw != from.width() {
        return Err(WidthError::Mismatch {
            left: from.width().bits(),
            right: fw.bits(),
        }
        .into());
    }
    let sign_bit = cx.extract(x, fw.bits() - 1, Width::W1)?;
    let is_nan = cx.fp_test(from, FpTest::Nan, x)?;
    let is_inf = cx.fp_test(from, FpTest::Infinite, x)?;
    let nan8 = cx.constant_u64(Width::W8, 0x7f)?;
    let pos_max8 = cx.constant_u64(Width::W8, 0x7e)?;
    let neg_max8 = cx.constant_u64(Width::W8, 0xfe)?;
    let signed_max8 = cx.select(sign_bit, neg_max8, pos_max8)?;
    let inf_res = match overflow {
        E4m3Overflow::Nan => nan8,
        E4m3Overflow::Saturate => signed_max8,
    };

    let direct = cx.fp(
        FpOp::Convert {
            to: FpFormat::F8_E4M3_IEEE,
            rm,
        },
        from,
        &[x],
    )?;

    let fin_res = if from.eb() < 4 {
        direct
    } else {
        let smax = cx.constant(&BitVec::smax(fw))?;
        let abs_x = cx.and(x, smax)?;
        let c128 = cx.constant(&fp_pow2(from, 7))?;
        let below_128 = cx.fp_cmp(from, FpCmpOp::Lt, abs_x, c128)?;

        let half = cx.constant(&fp_pow2(from, -1))?;
        let x_half = cx.fp(FpOp::Mul(rm), from, &[x, half])?;
        let h = cx.fp(
            FpOp::Convert {
                to: FpFormat::F8_E4M3_IEEE,
                rm,
            },
            from,
            &[x_half],
        )?;
        let mask7f = cx.constant_u64(Width::W8, 0x7f)?;
        let h_mag = cx.and(h, mask7f)?;
        let k77 = cx.constant_u64(Width::W8, 0x77)?;
        let in_range = cx.ult(h_mag, k77)?;
        let k08 = cx.constant_u64(Width::W8, 0x08)?;
        let bumped = cx.add(h, k08)?;

        let ovf_res = match (overflow, rm) {
            (E4m3Overflow::Saturate, _) | (_, RoundingMode::Rtz) => signed_max8,
            (E4m3Overflow::Nan, RoundingMode::Rne | RoundingMode::Rna) => nan8,
            (E4m3Overflow::Nan, RoundingMode::Rtn) => cx.select(sign_bit, nan8, pos_max8)?,
            (E4m3Overflow::Nan, RoundingMode::Rtp) => cx.select(sign_bit, neg_max8, nan8)?,
        };
        let high_res = cx.select(in_range, bumped, ovf_res)?;
        cx.select(below_128, direct, high_res)?
    };

    let non_nan = cx.select(is_inf, inf_res, fin_res)?;
    cx.select(is_nan, nan8, non_nan)
}

/// Builds the zero-widening `W`-bit unsigned ULP distance expression between two finite encodings
/// `a` and `b` of format `fmt` (`+0` and `-0` map to `0`).
///
/// Meaning is defined when both `a` and `b` are finite (see [`within_ulps`] for special-value
/// handling).
pub fn ulp_distance_expr(cx: &mut Context, fmt: FpFormat, a: Expr, b: Expr) -> Result<Expr, Error> {
    let w = fmt.width();
    for x in [a, b] {
        let xw = cx.width(x)?;
        if xw != w {
            return Err(WidthError::Mismatch {
                left: w.bits(),
                right: xw.bits(),
            }
            .into());
        }
    }
    let smax = cx.constant(&BitVec::smax(w))?;
    let zero = cx.zero(w)?;
    let ord = |cx: &mut Context, x: Expr| -> Result<Expr, Error> {
        let mag = cx.and(x, smax)?;
        let neg = cx.slt(x, zero)?;
        let neg_mag = cx.neg(mag)?;
        cx.select(neg, neg_mag, mag)
    };
    let oa = ord(cx, a)?;
    let ob = ord(cx, b)?;
    let a_lt_b = cx.slt(oa, ob)?;
    let ba = cx.sub(ob, oa)?;
    let ab = cx.sub(oa, ob)?;
    cx.select(a_lt_b, ba, ab)
}

fn apply_special_policy(
    cx: &mut Context,
    fmt: FpFormat,
    a: Expr,
    b: Expr,
    finite_ok: Expr,
    policy: SpecialPolicy,
) -> Result<Expr, Error> {
    let a_nan = cx.fp_test(fmt, FpTest::Nan, a)?;
    let b_nan = cx.fp_test(fmt, FpTest::Nan, b)?;
    let a_inf = cx.fp_test(fmt, FpTest::Infinite, a)?;
    let b_inf = cx.fp_test(fmt, FpTest::Infinite, b)?;
    let a_spec = cx.or(a_nan, a_inf)?;
    let b_spec = cx.or(b_nan, b_inf)?;
    let any_spec = cx.or(a_spec, b_spec)?;
    let both_fin = cx.not(any_spec)?;
    let fin_branch = cx.and(both_fin, finite_ok)?;
    match policy {
        SpecialPolicy::FiniteOnly => Ok(fin_branch),
        SpecialPolicy::Strict => {
            let both_inf = cx.and(a_inf, b_inf)?;
            let same_bits = cx.eq(a, b)?;
            let inf_match = cx.and(both_inf, same_bits)?;
            cx.or(fin_branch, inf_match)
        }
        SpecialPolicy::MatchSpecials => {
            let both_nan = cx.and(a_nan, b_nan)?;
            let both_inf = cx.and(a_inf, b_inf)?;
            let same_bits = cx.eq(a, b)?;
            let inf_match = cx.and(both_inf, same_bits)?;
            let spec_ok = cx.or(both_nan, inf_match)?;
            cx.or(fin_branch, spec_ok)
        }
    }
}

/// 1-bit predicate checking whether `a` and `b` in format `fmt` agree within `max_ulps` ULPs
/// under `policy` (`+0.0` and `-0.0` have distance `0`).
pub fn within_ulps(
    cx: &mut Context,
    fmt: FpFormat,
    a: Expr,
    b: Expr,
    max_ulps: u64,
    policy: SpecialPolicy,
) -> Result<Expr, Error> {
    let w = fmt.width();
    let dist = ulp_distance_expr(cx, fmt, a, b)?;
    let finite_ok = if w.bits() < 64 && max_ulps >= ((1u64 << w.bits()) - 1) {
        cx.bool(true)?
    } else {
        let lim = cx.constant(&BitVec::wrapping_from_u64(w, max_ulps))?;
        cx.ule(dist, lim)?
    };
    apply_special_policy(cx, fmt, a, b, finite_ok, policy)
}

/// Proves or refutes whether `a` and `b` agree within `max_ulps` ULPs under `policy` and
/// optional `assumptions`.
#[cfg(feature = "prove")]
#[allow(clippy::too_many_arguments)]
pub fn verify_within_ulps(
    cx: &mut Context,
    fmt: FpFormat,
    a: Expr,
    b: Expr,
    max_ulps: u64,
    policy: SpecialPolicy,
    assumptions: Option<&crate::Assumptions>,
    cfg: &crate::prove::Config,
) -> Result<crate::prove::Outcome, Error> {
    let pred = within_ulps(cx, fmt, a, b, max_ulps, policy)?;
    crate::prove::valid_under(cx, pred, assumptions, cfg)
}

/// Exact real-valued absolute-error predicate `|a - b| <= tol` for a representable non-negative
/// finite tolerance `tol` in `fmt`.
///
/// Uses directed rounding toward $+\infty$ (`Rtp`) on `max(a, b) - min(a, b)`: since `tol` is
/// representable in `fmt`, $\text{Rtp}(x - y) \le \text{tol} \iff x - y \le \text{tol}$ holds
/// identically over $\mathbb{R}$ with zero widening.
pub fn within_abs_error(
    cx: &mut Context,
    fmt: FpFormat,
    a: Expr,
    b: Expr,
    tol: &BitVec,
    policy: SpecialPolicy,
) -> Result<Expr, Error> {
    fmt.check(tol)?;
    if fmt.test(FpTest::Nan, tol)?
        || fmt.test(FpTest::Infinite, tol)?
        || (tol.msb() && !fmt.test(FpTest::Zero, tol)?)
    {
        return Err(Error::Unsupported(
            "absolute error tolerance must be a finite non-negative float".into(),
        ));
    }
    let w = fmt.width();
    for x in [a, b] {
        let xw = cx.width(x)?;
        if xw != w {
            return Err(WidthError::Mismatch {
                left: w.bits(),
                right: xw.bits(),
            }
            .into());
        }
    }
    let a_lt_b = cx.fp_cmp(fmt, FpCmpOp::Lt, a, b)?;
    let hi = cx.select(a_lt_b, b, a)?;
    let lo = cx.select(a_lt_b, a, b)?;
    let neg_lo = cx.fp_neg(fmt, lo)?;
    let diff_up = cx.fp(FpOp::Add(RoundingMode::Rtp), fmt, &[hi, neg_lo])?;
    let tol_e = cx.constant(tol)?;
    let finite_ok = cx.fp_cmp(fmt, FpCmpOp::Le, diff_up, tol_e)?;
    apply_special_policy(cx, fmt, a, b, finite_ok, policy)
}

/// Exact real-valued relative-error predicate `|actual - expected| <= rel_tol * |expected|`.
///
/// Widens to an exact product format (`F64` for formats up to `F32`, `F128` for `F64`) so
/// `rel_tol * |expected|` has zero rounding error, then checks `Rtp(|actual - expected|) <= rhs`
/// (exact over $\mathbb{R}$).
pub fn within_rel_error(
    cx: &mut Context,
    fmt: FpFormat,
    actual: Expr,
    expected: Expr,
    rel_tol: &BitVec,
    policy: SpecialPolicy,
) -> Result<Expr, Error> {
    fmt.check(rel_tol)?;
    if fmt.test(FpTest::Nan, rel_tol)?
        || fmt.test(FpTest::Infinite, rel_tol)?
        || (rel_tol.msb() && !fmt.test(FpTest::Zero, rel_tol)?)
    {
        return Err(Error::Unsupported(
            "relative error tolerance must be a finite non-negative float".into(),
        ));
    }
    let w = fmt.width();
    for x in [actual, expected] {
        let xw = cx.width(x)?;
        if xw != w {
            return Err(WidthError::Mismatch {
                left: w.bits(),
                right: xw.bits(),
            }
            .into());
        }
    }
    let wide = if fmt.eb() <= 8 && fmt.sb() <= 24 {
        FpFormat::F64
    } else if fmt.eb() <= 11 && fmt.sb() <= 53 {
        FpFormat::F128
    } else {
        fmt
    };
    let (aw, ew, tol_w) = if wide != fmt {
        let aw = cx.fp(
            FpOp::Convert {
                to: wide,
                rm: RoundingMode::Rne,
            },
            fmt,
            &[actual],
        )?;
        let ew = cx.fp(
            FpOp::Convert {
                to: wide,
                rm: RoundingMode::Rne,
            },
            fmt,
            &[expected],
        )?;
        let tol_bv = fmt.convert(wide, RoundingMode::Rne, rel_tol)?;
        let tol_w = cx.constant(&tol_bv)?;
        (aw, ew, tol_w)
    } else {
        (actual, expected, cx.constant(rel_tol)?)
    };
    let a_lt_e = cx.fp_cmp(wide, FpCmpOp::Lt, aw, ew)?;
    let hi = cx.select(a_lt_e, ew, aw)?;
    let lo = cx.select(a_lt_e, aw, ew)?;
    let neg_lo = cx.fp_neg(wide, lo)?;
    let diff_up = cx.fp(FpOp::Add(RoundingMode::Rtp), wide, &[hi, neg_lo])?;
    let abs_e = cx.fp_abs(wide, ew)?;
    let rhs = cx.fp(FpOp::Mul(RoundingMode::Rtn), wide, &[tol_w, abs_e])?;
    let finite_ok = cx.fp_cmp(wide, FpCmpOp::Le, diff_up, rhs)?;
    apply_special_policy(cx, fmt, actual, expected, finite_ok, policy)
}

/// 1-bit predicate checking whether `fma(a, b, c)` agrees with unfused `add(mul(a, b), c)`
/// within `max_ulps` ULPs under `policy`.
#[allow(clippy::too_many_arguments)]
pub fn fma_vs_unfused_within_ulps(
    cx: &mut Context,
    fmt: FpFormat,
    rm: RoundingMode,
    a: Expr,
    b: Expr,
    c: Expr,
    max_ulps: u64,
    policy: SpecialPolicy,
) -> Result<Expr, Error> {
    let fused = cx.fp(FpOp::Fma(rm), fmt, &[a, b, c])?;
    let prod = cx.fp(FpOp::Mul(rm), fmt, &[a, b])?;
    let unfused = cx.fp(FpOp::Add(rm), fmt, &[prod, c])?;
    within_ulps(cx, fmt, fused, unfused, max_ulps, policy)
}

/// 1-bit predicate checking whether `fma(a, b, c)` is exactly equal (0 ULPs) to unfused
/// `add(mul(a, b), c)` under `policy`.
pub fn fma_exact_equal(
    cx: &mut Context,
    fmt: FpFormat,
    rm: RoundingMode,
    a: Expr,
    b: Expr,
    c: Expr,
    policy: SpecialPolicy,
) -> Result<Expr, Error> {
    fma_vs_unfused_within_ulps(cx, fmt, rm, a, b, c, 0, policy)
}

/// Affine uniform integer quantization parameters (`q = clamp(round(x / scale) + zp, qmin, qmax)`,
/// `dequant(q) = scale * (q - zp)`), covering symmetric and asymmetric `i8`/`u8`/`i4`/`u4`
/// (and arbitrary `1..=512`-bit) schemes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantScheme {
    /// Floating-point format of unquantized activations/weights.
    pub float_format: FpFormat,
    /// Quantized integer bit width (e.g. [`Width::W8`], [`Width::W4`]).
    pub int_width: Width,
    /// Whether quantized values are signed two's complement (`true`: `i8`/`i4`) or unsigned
    /// (`false`: `u8`/`u4`).
    pub signed: bool,
    /// Strictly positive finite quantization scale in [`float_format`](Self::float_format).
    pub scale: BitVec,
    /// Integer zero-point of width [`int_width`](Self::int_width).
    pub zero_point: BitVec,
    /// Rounding mode used during quantization (typically [`RoundingMode::Rne`] or
    /// [`RoundingMode::Rna`]).
    pub rm: RoundingMode,
}

impl QuantScheme {
    /// Symmetric quantization (`zero_point = 0`).
    pub fn symmetric(
        float_format: FpFormat,
        int_width: Width,
        signed: bool,
        scale: BitVec,
        rm: RoundingMode,
    ) -> Result<Self, Error> {
        Self::asymmetric(
            float_format,
            int_width,
            signed,
            scale,
            BitVec::zero(int_width),
            rm,
        )
    }

    /// Asymmetric quantization with explicit `zero_point`.
    pub fn asymmetric(
        float_format: FpFormat,
        int_width: Width,
        signed: bool,
        scale: BitVec,
        zero_point: BitVec,
        rm: RoundingMode,
    ) -> Result<Self, Error> {
        float_format.check(&scale)?;
        if zero_point.width() != int_width {
            return Err(WidthError::Mismatch {
                left: int_width.bits(),
                right: zero_point.width().bits(),
            }
            .into());
        }
        if float_format.test(FpTest::Nan, &scale)?
            || float_format.test(FpTest::Infinite, &scale)?
            || float_format.test(FpTest::Zero, &scale)?
            || scale.msb()
        {
            return Err(Error::Unsupported(
                "quantization scale must be strictly positive and finite".into(),
            ));
        }
        Ok(QuantScheme {
            float_format,
            int_width,
            signed,
            scale,
            zero_point,
            rm,
        })
    }

    /// Quantizes floating-point expression `x` into a saturating `int_width`-bit integer:
    /// `clamp(round(x / scale) + zero_point, qmin, qmax)`.
    pub fn quantize(&self, cx: &mut Context, x: Expr) -> Result<Expr, Error> {
        let f = self.float_format;
        let xw = cx.width(x)?;
        if xw != f.width() {
            return Err(WidthError::Mismatch {
                left: f.width().bits(),
                right: xw.bits(),
            }
            .into());
        }
        let scale_e = cx.constant(&self.scale)?;
        let scaled = cx.fp(FpOp::Div(self.rm), f, &[x, scale_e])?;
        let rounded = cx.fp(FpOp::RoundToIntegral(self.rm), f, &[scaled])?;
        let shifted = if self.zero_point.is_zero() {
            rounded
        } else {
            let zp_fp = if self.signed {
                f.from_sint(RoundingMode::Rne, &self.zero_point)
            } else {
                f.from_uint(RoundingMode::Rne, &self.zero_point)
            };
            let zp_e = cx.constant(&zp_fp)?;
            cx.fp(FpOp::Add(self.rm), f, &[rounded, zp_e])?
        };
        let to_op = if self.signed {
            FpOp::ToSInt(self.rm, self.int_width)
        } else {
            FpOp::ToUInt(self.rm, self.int_width)
        };
        cx.fp(to_op, f, &[shifted])
    }

    /// Dequantizes an `int_width`-bit integer `q` back to [`float_format`](Self::float_format):
    /// `scale * (q - zero_point)`.
    pub fn dequantize(&self, cx: &mut Context, q: Expr) -> Result<Expr, Error> {
        let qw = cx.width(q)?;
        if qw != self.int_width {
            return Err(WidthError::Mismatch {
                left: self.int_width.bits(),
                right: qw.bits(),
            }
            .into());
        }
        let f = self.float_format;
        let from_op = if self.signed {
            FpOp::FromSInt(RoundingMode::Rne)
        } else {
            FpOp::FromUInt(RoundingMode::Rne)
        };
        let qf = cx.fp(from_op, f, &[q])?;
        let shifted = if self.zero_point.is_zero() {
            qf
        } else {
            let zp_fp = if self.signed {
                f.from_sint(RoundingMode::Rne, &self.zero_point)
            } else {
                f.from_uint(RoundingMode::Rne, &self.zero_point)
            };
            let neg_zp = cx.constant(&f.neg(&zp_fp)?)?;
            cx.fp(FpOp::Add(RoundingMode::Rne), f, &[qf, neg_zp])?
        };
        let scale_e = cx.constant(&self.scale)?;
        cx.fp(FpOp::Mul(self.rm), f, &[shifted, scale_e])
    }

    /// 1-bit predicate checking exact integer round-trip: `quantize(dequantize(q)) == q`.
    pub fn quant_roundtrip_exact(&self, cx: &mut Context, q: Expr) -> Result<Expr, Error> {
        let deq = self.dequantize(cx, q)?;
        let req = self.quantize(cx, deq)?;
        cx.cmp(CmpOpExt::Eq, req, q)
    }

    /// 1-bit predicate checking `|dequantize(quantize(x)) - x| <= tol` under `policy`.
    pub fn quant_error_within(
        &self,
        cx: &mut Context,
        x: Expr,
        tol: &BitVec,
        policy: SpecialPolicy,
    ) -> Result<Expr, Error> {
        let q = self.quantize(cx, x)?;
        let deq = self.dequantize(cx, q)?;
        within_abs_error(cx, self.float_format, deq, x, tol, policy)
    }
}

/// Verifies that a mixed-precision lowered expression agrees with a reference expression in
/// `target_fmt` within `max_ulps` ULPs under `policy` and optional `assumptions`.
#[cfg(feature = "prove")]
#[allow(clippy::too_many_arguments)]
pub fn verify_mixed_precision(
    cx: &mut Context,
    target_fmt: FpFormat,
    ref_expr: Expr,
    lowered_expr: Expr,
    max_ulps: u64,
    policy: SpecialPolicy,
    assumptions: Option<&crate::Assumptions>,
    cfg: &crate::prove::Config,
) -> Result<crate::prove::Outcome, Error> {
    verify_within_ulps(
        cx,
        target_fmt,
        ref_expr,
        lowered_expr,
        max_ulps,
        policy,
        assumptions,
        cfg,
    )
}
