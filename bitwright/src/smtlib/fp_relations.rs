//! Relations between a rounded value and a conversion through an integer.
//! Keep SMT-LIB's unspecified result on the other side of a guarded conversion.
use super::{BitVec, Context, Error, Expr, FpCmpOp, FpFormat, FpOp};
use crate::View;

pub(super) fn compare(
    cx: &mut Context,
    f: FpFormat,
    op: FpCmpOp,
    a: Expr,
    b: Expr,
) -> Result<Expr, Error> {
    // When emax + 1 >= p, rounding a finite input to an integer never
    // overflows the format. Only numeric equality identifies the two zeros.
    if op == FpCmpOp::Eq && 1u32 << (f.eb() - 1) >= f.sb() {
        for (x, y) in [(a, b), (b, a)] {
            if let Some(eq) = round_trip(cx, f, x, y)? {
                return Ok(eq);
            }
        }
    }
    cx.fp_cmp(f, op, a, b)
}

fn round_trip(
    cx: &mut Context,
    f: FpFormat,
    rounded: Expr,
    converted: Expr,
) -> Result<Option<Expr>, Error> {
    let View::Fp {
        op: FpOp::RoundToIntegral(rm),
        format,
        args,
    } = cx.view(rounded)?
    else {
        return Ok(None);
    };
    let input = args.as_slice()[0];
    let View::Fp {
        op: cast,
        format: target,
        args,
    } = cx.view(converted)?
    else {
        return Ok(None);
    };
    if format != f || target != f {
        return Ok(None);
    }
    let (signed, back) = match cast {
        FpOp::FromSInt(m) => (true, m),
        FpOp::FromUInt(m) => (false, m),
        _ => return Ok(None),
    };
    let bits = args.as_slice()[0];
    let width = cx.width(bits)?;
    let forward = if signed {
        FpOp::ToSInt(rm, width)
    } else {
        FpOp::ToUInt(rm, width)
    };
    let matches = |e| {
        Ok::<_, Error>(matches!(cx.view(e)?,
        View::Fp {op, format, args}
        if op == forward && format == f && args.as_slice() == [input]))
    };

    let other = match cx.view(bits)? {
        View::Select { cond, then, els } if matches(then)? => Some((cond, true, els)),
        View::Select { cond, then, els } if matches(els)? => Some((cond, false, then)),
        _ if matches(bits)? => None,
        _ => return Ok(None),
    };

    // The primitive integer conversion saturates. In range, the rounded
    // integer is exactly representable, so converting back is exact.
    // Outside the range the primitive returns an endpoint, whose image
    // can coincide with the rounded float, even if it is an infinity.
    // Monotonicity therefore makes numeric equality equivalent to these
    // two comparisons. A NaN makes both the equality and the test false.
    let (lo, hi) = if signed {
        (
            f.from_sint(back, &BitVec::smin(width)),
            f.from_sint(back, &BitVec::smax(width)),
        )
    } else {
        (f.zero(false), f.from_uint(back, &BitVec::ones(width)))
    };
    let lo = cx.constant(&lo)?;
    let hi = cx.constant(&hi)?;
    let lower = cx.fp_cmp(f, FpCmpOp::Le, lo, rounded)?;
    let upper = cx.fp_cmp(f, FpCmpOp::Le, rounded, hi)?;
    let eq = cx.and(lower, upper)?;
    if let Some((cond, first, alt)) = other {
        let v = cx.fp(cast, f, &[alt])?;
        let alt = cx.fp_cmp(f, FpCmpOp::Eq, rounded, v)?;
        Ok(Some(if first {
            cx.select(cond, eq, alt)?
        } else {
            cx.select(cond, alt, eq)?
        }))
    } else {
        Ok(Some(eq))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{RoundingMode, SymbolKey, Width};

    #[test]
    fn rounded_equality_matches_saturation_and_both_select_branches() -> Result<(), Error> {
        for (eb, sb) in [(2, 2), (3, 4), (4, 2)] {
            let f = FpFormat::new(eb, sb)?;
            for signed in [false, true] {
                for n in [1, 3, 5, 8, 16] {
                    let w = Width::new(n)?;
                    let mut cx = Context::new();
                    let x = cx.symbol("x", f.width())?;
                    let alt = cx.symbol("alt", w)?;
                    let cond = cx.symbol("cond", Width::W1)?;
                    for rm in RoundingMode::ALL {
                        let rounded = cx.fp(FpOp::RoundToIntegral(rm), f, &[x])?;
                        let cast = if signed {
                            FpOp::ToSInt(rm, w)
                        } else {
                            FpOp::ToUInt(rm, w)
                        };
                        let raw = cx.fp(cast, f, &[x])?;
                        let t = cx.select(cond, raw, alt)?;
                        let u = cx.select(cond, alt, raw)?;
                        for back in RoundingMode::ALL {
                            let op = if signed {
                                FpOp::FromSInt(back)
                            } else {
                                FpOp::FromUInt(back)
                            };
                            let mut terms = Vec::new();
                            for source in [raw, t, u] {
                                let converted = cx.fp(op, f, &[source])?;
                                let result = compare(&mut cx, f, FpCmpOp::Eq, converted, rounded)?;
                                assert_ne!(result, cx.fp_cmp(f, FpCmpOp::Eq, converted, rounded)?);
                                terms.push(result);
                            }
                            for i in 0..1 << f.width().bits() {
                                let a = BitVec::wrapping_from_u64(f.width(), i);
                                let b = BitVec::wrapping_from_u64(w, i ^ 0x15);
                                let p = i & 1 == 0;
                                let env = [
                                    (SymbolKey::from("x"), a),
                                    (SymbolKey::from("alt"), b),
                                    (SymbolKey::from("cond"), BitVec::from_bool(p)),
                                ];
                                let actual = cx.eval(&terms, &env[..])?;
                                let integer = if signed {
                                    f.to_sint(rm, &a, w)?
                                } else {
                                    f.to_uint(rm, &a, w)?
                                };
                                let round = f.round_to_integral(rm, &a)?;
                                for (result, chosen) in actual.iter().zip([
                                    integer,
                                    if p { integer } else { b },
                                    if p { b } else { integer },
                                ]) {
                                    let y = if signed {
                                        f.from_sint(back, &chosen)
                                    } else {
                                        f.from_uint(back, &chosen)
                                    };
                                    assert_eq!(
                                        *result,
                                        BitVec::from_bool(f.cmp(FpCmpOp::Eq, &round, &y)?),
                                        "{f:?} {w:?} {signed} {rm:?} {back:?} {a:?}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
