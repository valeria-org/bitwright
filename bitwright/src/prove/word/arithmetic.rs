//! Small exact arithmetic checks before a search. Premises are used only
//! as top-level assertions and remain in any core returned to the caller.

use super::{Context, OpCode, bit};
use crate::engine::{Allowance, Budget};
use crate::{BinOp, BitVec, CmpOp};

/// Whether the two operands of this comparison are identical because
/// (x / d) * d + (x % d) = x. Signed MIN / -1 works modulo the width.
/// At d = 0 the multiple vanishes and the remainder is x.
pub(super) fn reconstructed(cx: &Context, id: u32, allowance: &mut Allowance) -> bool {
    use OpCode::*;
    let n = cx.node(id);
    let ops = cx.meta[id as usize].ops;
    if n.op.as_cmp().is_none()
        || ops & (bit(URem) | bit(SRem)) == 0
        || allowance.remaining().pass_work < 16
    {
        return false;
    }
    allowance.spend(&Budget::ZERO.with_pass_work(16));
    for (x, sum) in [(n.a, n.b), (n.b, n.a)] {
        let s = cx.node(sum);
        if s.op != Add {
            continue;
        }
        for (product, rem) in [(s.a, s.b), (s.b, s.a)] {
            let r = cx.node(rem);
            if r.a == x
                && let Some(q) = cx.product_quotient(product)
                && q.a == x
                && q.b == r.b
                && matches!((q.op, r.op), (UDiv, URem) | (SDiv, SRem))
            {
                return true;
            }
        }
    }
    false
}

fn nonzero(cx: &Context, i: u32, d: u32) -> bool {
    let n = cx.node(i);
    match n.op {
        OpCode::Ne => [(n.a, n.b), (n.b, n.a)]
            .iter()
            .any(|&(x, k)| x == d && cx.const_val(k).is_some_and(|v| v.is_zero())),
        OpCode::Ult => n.b == d,
        OpCode::Ule | OpCode::Eq => {
            n.b == d && cx.const_val(n.a).is_some_and(|v| !v.is_zero())
                || n.op == OpCode::Eq && n.a == d && cx.const_val(n.b).is_some_and(|v| !v.is_zero())
        }
        _ => false,
    }
}

/// An inclusive unsigned upper bound from a single conjunct, or from the
/// count itself if it is constant.
fn upper(cx: &Context, x: u32, ids: &[u32]) -> (BitVec, Option<usize>) {
    if let Some(k) = cx.const_val(x) {
        return (k, None);
    }
    let mut best = (BitVec::ones(cx.width_of(x)), None);
    for (i, &id) in ids.iter().enumerate() {
        let n = cx.node(id);
        let k = match n.op {
            OpCode::Ult | OpCode::Ule | OpCode::Eq if n.a == x => n.b,
            OpCode::Eq if n.b == x => n.a,
            _ => continue,
        };
        let Some(mut bound) = cx.const_val(k) else {
            continue;
        };
        if n.op == OpCode::Ult {
            if bound.is_zero() {
                continue;
            }
            bound = BitVec::bin_unchecked(BinOp::Sub, &bound, &BitVec::one(bound.width()));
        }
        if BitVec::cmp_unchecked(CmpOp::Ult, &bound, &best.0) {
            best = (bound, Some(i));
        }
    }
    best
}

/// Repeated shifts saturate at the width, whereas the sum of their
/// counts is modular. Only collapse them after ruling out count overflow.
fn shifts(cx: &Context, left: u32, right: u32, ids: &[u32]) -> Option<Vec<usize>> {
    let (a, b) = (cx.node(left), cx.node(right));
    if a.op != b.op || !matches!(a.op, OpCode::Shl | OpCode::LShr | OpCode::AShr) {
        return None;
    }
    let (inner, sum) = (cx.node(a.a), cx.node(b.b));
    if inner.op != a.op
        || inner.a != b.a
        || sum.op != OpCode::Add
        || ![(sum.a, sum.b), (sum.b, sum.a)].contains(&(inner.b, a.b))
    {
        return None;
    }
    // Testing a sum against either addend is also an unsigned overflow check.
    for (i, &id) in ids.iter().enumerate() {
        let n = cx.node(id);
        if matches!(n.op, OpCode::Ule | OpCode::Ult) && n.b == b.b && (n.a == sum.a || n.a == sum.b)
        {
            return Some(vec![i]);
        }
    }
    let (x, i) = upper(cx, sum.a, ids);
    let (y, j) = upper(cx, sum.b, ids);
    let max = BitVec::bin_unchecked(BinOp::Add, &x, &y);
    BitVec::cmp_unchecked(CmpOp::Ule, &x, &max).then(|| i.into_iter().chain(j).collect())
}

pub(super) fn conflict(
    cx: &Context,
    ops: u128,
    units: &[u32],
    external: &[u32],
    allowance: &mut Allowance,
) -> Option<Vec<usize>> {
    use OpCode::*;
    let count = units.len() + external.len();
    let shift = ops & bit(Add) != 0 && ops & (bit(Shl) | bit(LShr) | bit(AShr)) != 0;
    let rem = ops & (bit(URem) | bit(SRem)) != 0;
    if !(2..=16).contains(&count) || !shift && !rem {
        return None;
    }
    let ids: Vec<_> = units.iter().chain(external).copied().collect();
    for (k, &id) in ids.iter().enumerate() {
        let n = cx.node(id);
        if !matches!(n.op, Ne | Ult | Slt | Ule) {
            continue;
        }
        let work = 8 + 6 * count as u64;
        if allowance.remaining().pass_work < work {
            return None;
        }
        allowance.spend(&Budget::ZERO.with_pass_work(work));
        if rem && n.op == Ule {
            // d <= urem(x,d) is possible exactly when d is zero.
            let r = cx.node(n.b);
            if r.op == URem
                && r.b == n.a
                && let Some(i) = ids.iter().position(|&p| nonzero(cx, p, n.a))
            {
                return Some(vec![i.min(k), i.max(k)]);
            }
        }
        if n.op == Ule {
            continue;
        }
        if rem && reconstructed(cx, id, allowance) {
            return Some(vec![k]);
        }
        if shift
            && let Some(mut core) =
                shifts(cx, n.a, n.b, &ids).or_else(|| shifts(cx, n.b, n.a, &ids))
        {
            core.push(k);
            core.sort_unstable();
            core.dedup();
            return Some(core);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, Expr, Width, prove::Config};

    fn check_core(cx: &mut Context, assertions: &[Expr], want: bool) -> Result<(), Error> {
        let ids = assertions.iter().map(|e| e.index()).collect::<Vec<_>>();
        let ops = ids.iter().fold(0, |ops, &i| ops | cx.meta[i as usize].ops);
        let mut fuel = Allowance::new(Budget::UNLIMITED);
        let core = conflict(cx, ops, &ids[..1], &ids[1..], &mut fuel);
        assert_eq!(core.is_some(), want, "{ids:?}");
        let mut valid = false;
        let w = Width::new(3)?;
        for i in 0..512u64 {
            let at = |s: u32| BitVec::wrapping_from_u64(w, i >> s);
            let env = [
                ("x".into(), at(0)),
                ("a".into(), at(3)),
                ("b".into(), at(6)),
            ];
            let values = cx.eval(assertions, &env[..])?;
            valid |= values.iter().all(|v| !v.is_zero());
            if let Some(core) = &core {
                assert!(core.iter().any(|&j| values[j].is_zero()));
            }
        }
        assert_eq!(valid, !want);
        assert!(conflict(cx, ops, &ids, &[], &mut Allowance::new(Budget::ZERO)).is_none());
        Ok(())
    }

    #[test]
    fn shifts_need_nonwrapping_counts() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::new(3)?;
        let (x, a, b) = (cx.symbol("x", w)?, cx.symbol("a", w)?, cx.symbol("b", w)?);
        let sum = cx.add(b, a)?;
        let four = cx.constant(&BitVec::wrapping_from_u64(w, 4))?;
        let le = cx.cmp(CmpOp::Ule, a, four)?;
        let lt = cx.cmp(CmpOp::Ult, b, four)?;
        let wraps = cx.cmp(CmpOp::Ule, b, four)?;
        let check = cx.cmp(CmpOp::Ule, b, sum)?;
        for op in [BinOp::Shl, BinOp::LShr, BinOp::AShr] {
            let inner = cx.bin(op, x, a)?;
            let nested = cx.bin(op, inner, b)?;
            let single = cx.bin(op, x, sum)?;
            let bad = cx.cmp(CmpOp::Ne, nested, single)?;
            check_core(&mut cx, &[bad, le, lt], true)?;
            check_core(&mut cx, &[check, bad], true)?;
            check_core(&mut cx, &[le, bad, wraps], false)?;
            check_core(&mut cx, &[lt, bad], false)?;
        }
        Ok(())
    }

    #[test]
    fn signed_and_unsigned_reconstruction_including_exceptional_divisors() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::new(3)?;
        let (x, a) = (cx.symbol("x", w)?, cx.symbol("a", w)?);
        let zero = cx.constant(&BitVec::zero(w))?;
        let nz = cx.cmp(CmpOp::Ne, a, zero)?;
        let z = cx.cmp(CmpOp::Eq, a, zero)?;
        let rem = cx.bin(BinOp::URem, x, a)?;
        let big = cx.cmp(CmpOp::Ule, a, rem)?;
        check_core(&mut cx, &[big, nz], true)?;
        check_core(&mut cx, &[z, big], false)?;
        for div in [BinOp::UDiv, BinOp::SDiv] {
            let q = cx.bin(div, x, a)?;
            let product = cx.mul(q, a)?;
            for op in [BinOp::URem, BinOp::SRem] {
                let r = cx.bin(op, x, a)?;
                let sum = cx.add(product, r)?;
                let bad = cx.cmp(CmpOp::Ne, x, sum)?;
                let want = (div == BinOp::UDiv) == (op == BinOp::URem);
                check_core(&mut cx, &[bad, nz], want)?;
                if want {
                    check_core(&mut cx, &[z, bad], true)?;
                }
            }
        }
        Ok(())
    }

    #[test]
    fn compare_polynomial_identities_across_widths_and_polarities() -> Result<(), Error> {
        for bits in [3, 32, 127, 512] {
            let mut cx = Context::new();
            let w = Width::new(bits)?;
            let (x, a, b) = (cx.symbol("x", w)?, cx.symbol("a", w)?, cx.symbol("b", w)?);
            let sum = cx.add(a, b)?;
            let lhs = cx.mul(sum, x)?;
            let ax = cx.mul(a, x)?;
            let bx = cx.mul(b, x)?;
            let rhs = cx.add(ax, bx)?;
            let cfg = Config::default();
            let mut fuel = Allowance::new(Budget::UNLIMITED);
            for op in [
                CmpOp::Eq,
                CmpOp::Ne,
                CmpOp::Ule,
                CmpOp::Ult,
                CmpOp::Slt,
                CmpOp::Sle,
            ] {
                let want = matches!(op, CmpOp::Eq | CmpOp::Ule | CmpOp::Sle);
                let cmp = cx.cmp(op, lhs, rhs)?;
                let neg = cx.not(cmp)?;
                for (p, value) in [(cmp, want), (neg, !want)] {
                    let result = super::super::constant(&mut cx, p.index(), &cfg, &mut fuel, None)?;
                    assert_eq!(result, Some(value), "{op:?} at {bits}");
                }
            }
            let other = cx.sub(ax, bx)?;
            let diff = cx.cmp(CmpOp::Ne, lhs, other)?;
            assert!(!crate::engine::pass::polynomial_identity(
                &cx,
                diff.index(),
                &mut fuel
            ));
        }
        Ok(())
    }
}
