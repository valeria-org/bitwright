//! Two mandatory comparisons can disagree only if their magnitudes
//! differ. Negating the exact difference swaps up and down rounding
//! and preserves the other three modes. This holds for overflow and
//! gradual underflow too. Both zero signs compare identically. Invalid
//! operations yield NaNs on both sides, so all ordered comparisons are
//! false. No equality of the actual NaN payloads is inferred.

use super::{BitVec, Context, Counter, FpFormat, FpOp, IdMap, Meter, OpCode};
use crate::RoundingMode;

fn dual(mode: RoundingMode) -> RoundingMode {
    match mode {
        RoundingMode::Rtp => RoundingMode::Rtn,
        RoundingMode::Rtn => RoundingMode::Rtp,
        other => other,
    }
}

// Decode abs(a - b) only through an exact magnitude mask and sign flip.
// Use one ordering of the operands, swapping the rounding direction
// whenever their order is reversed.
fn difference(cx: &Context, id: u32, f: FpFormat) -> Option<(u32, u32, RoundingMode)> {
    let n = cx.node(id);
    if n.op != OpCode::And {
        return None;
    }
    let mask = BitVec::smax(f.width());
    let (_, sum) = [(n.a, n.b), (n.b, n.a)]
        .into_iter()
        .find(|&(m, _)| cx.const_val(m).as_ref() == Some(&mask))?;
    let desc = cx.fp_desc(sum)?;
    let FpOp::Add(mode) = desc.op else {
        return None;
    };
    if desc.format != f {
        return None;
    }
    let add = cx.node(sum);
    for (a, negated) in [(add.a, add.b), (add.b, add.a)] {
        if let Some(b) = super::super::opposite(cx, negated, f) {
            return Some(if a <= b {
                (a, b, mode)
            } else {
                (b, a, dual(mode))
            });
        }
    }
    None
}

pub(super) fn conflict(cx: &Context, atoms: &[(u32, bool)], meter: &mut Meter<'_>) -> Option<bool> {
    let mut polarity = IdMap::default();
    for &(id, positive) in atoms {
        let Some(d) = cx.fp_desc(id) else { continue };
        if !matches!(d.op, FpOp::Lt | FpOp::Le | FpOp::Eq) || !super::super::small(d.format) {
            continue;
        }
        let n = cx.node(id);
        for (x, y, reversed) in [(n.a, n.b, false), (n.b, n.a, true)] {
            if cx.node(x).op != OpCode::And {
                continue;
            }
            meter.charge(Counter::PassWork, 16).ok()?;
            if let Some(diff) = difference(cx, x, d.format) {
                let key = (d.format, d.op, reversed && d.op != FpOp::Eq, diff, y);
                if polarity
                    .insert(key, positive)
                    .is_some_and(|p| p != positive)
                {
                    return Some(true);
                }
            }
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, prove};

    #[test]
    fn reversed_differences_require_dual_rounding_and_the_same_comparison() -> Result<(), Error> {
        let f = FpFormat::F32;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let k = cx.symbol("k", f.width())?;
        let z = cx.symbol("z", f.width())?;
        let check = |cx: &Context, a, b| {
            super::super::conflict(cx, &[a, b], &mut prove::Config::default(), None)
        };
        for a in RoundingMode::ALL {
            let lhs = cx.fp_sub(f, a, x, y)?;
            let l = cx.fp_abs(f, lhs)?;
            for b in RoundingMode::ALL {
                let rhs = cx.fp_sub(f, b, y, x)?;
                let r = cx.fp_abs(f, rhs)?;
                let matches = match a {
                    RoundingMode::Rtp => b == RoundingMode::Rtn,
                    RoundingMode::Rtn => b == RoundingMode::Rtp,
                    _ => a == b,
                };
                for op in [FpOp::Lt, FpOp::Le, FpOp::Eq] {
                    let p = cx.fp(op, f, &[l, k])?;
                    let q = cx.fp(op, f, &[r, k])?;
                    let nq = cx.not(q)?;
                    assert_eq!(check(&cx, p, nq), matches);
                    let other = cx.fp(op, f, &[r, z])?;
                    let other = cx.not(other)?;
                    assert!(!check(&cx, p, other));
                    assert!(!check(&cx, p, q));
                }
                let p = cx.fp(FpOp::Lt, f, &[k, l])?;
                let q = cx.fp(FpOp::Lt, f, &[k, r])?;
                let nq = cx.not(q)?;
                assert_eq!(check(&cx, p, nq), matches);
                // Raw subtraction and a reversed comparison are distinct.
                for term in [[k, rhs], [r, k]] {
                    let different = cx.fp(FpOp::Lt, f, &term)?;
                    let negated = cx.not(different)?;
                    assert!(!check(&cx, p, negated));
                }
                let mut cfg = prove::Config {
                    simplify_budget: crate::engine::Budget::default().with_pass_work(32),
                    ..Default::default()
                };
                assert!(!super::super::conflict(&cx, &[p, nq], &mut cfg, None));
            }
        }
        Ok(())
    }
}
