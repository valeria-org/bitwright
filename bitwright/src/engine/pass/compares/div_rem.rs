//! Two observations of a dividend. With the same divisor, its quotient
//! and remainder determine it: q*d + r = x modulo 2^W. This also covers
//! division by zero (r = x) and signed MIN / -1.
use super::{BitVec, CmpOp, Context, Fin, OpCode, Runner, Step, Stop, UnOp, finish_word};

pub(super) fn possible(ops: u128) -> bool {
    use crate::engine::dispatch::bit;
    const UNSIGNED: u128 = bit(OpCode::UDiv) | bit(OpCode::URem);
    const SIGNED: u128 = bit(OpCode::SDiv) | bit(OpCode::SRem);
    ops & UNSIGNED == UNSIGNED || ops & SIGNED == SIGNED
}

/// Signed remainders are insensitive to the divisor's sign.
pub(in crate::engine::pass) fn same_divisor(cx: &Context, signed: bool, d: u32, e: u32) -> bool {
    if d == e {
        return true;
    }
    // A previous rule can strip a negation from a signed remainder.
    if !signed {
        return false;
    }
    let (a, b) = (cx.node(d), cx.node(e));
    (a.op == OpCode::Neg && a.a == e)
        || (b.op == OpCode::Neg && b.a == d)
        || matches!((cx.const_val(d),cx.const_val(e)),(Some(x),Some(y))
            if BitVec::un_unchecked(UnOp::Neg, &x) == y)
}

/// A difference is zero exactly when its operands agree. A widening
/// extension preserves that zero test, even when it copies the sign bit.
fn difference(cx: &Context, id: u32) -> Option<(u32, u32)> {
    let mut n = cx.node(id);
    if matches!(n.op, OpCode::Zext | OpCode::Sext) {
        n = cx.node(n.a);
    }
    matches!(n.op, OpCode::Sub | OpCode::Xor).then_some((n.a, n.b))
}

/// A low-cost normal form of an equality or disequality. Equal extensions
/// are injective, and a difference vanishes exactly for equal operands.
/// Sort only to compare unordered pairs; ordering comparisons need both
/// directions as separate premises before using this result.
fn operands(cx: &Context, mut x: u32, mut y: u32) -> (u32, u32) {
    for _ in 0..2 {
        let (a, b) = (cx.node(x), cx.node(y));
        if matches!(a.op, OpCode::Zext | OpCode::Sext) && a.op == b.op && cx.wid(a.a) == cx.wid(b.a)
        {
            (x, y) = (a.a, b.a);
        } else if cx.const_val(y).is_some_and(|v| v.is_zero())
            && let Some(pair) = difference(cx, x)
        {
            (x, y) = pair;
        } else if cx.const_val(x).is_some_and(|v| v.is_zero())
            && let Some(pair) = difference(cx, y)
        {
            // Opposite order bounds can give a synthetic 0 == x-y.
            (x, y) = pair;
        } else {
            break;
        }
    }
    (x.min(y), x.max(y))
}

/// Each pair compares like projections, possibly in opposite orders.
fn dividends(cx: &Context, p: (u32, u32), q: (u32, u32)) -> Option<(u32, u32)> {
    let (p, q) = if matches!(cx.node(p.0).op, OpCode::URem | OpCode::SRem) {
        (q, p)
    } else {
        (p, q)
    };
    let (a, b) = (cx.node(p.0), cx.node(p.1));
    let rem = match a.op {
        OpCode::UDiv => OpCode::URem,
        OpCode::SDiv => OpCode::SRem,
        _ => return None,
    };
    if b.op != a.op || a.b != b.b {
        return None;
    }
    let (u, v) = (cx.node(q.0), cx.node(q.1));
    if u.op != rem || v.op != rem || !((a.a == u.a && b.a == v.a) || (a.a == v.a && b.a == u.a)) {
        return None;
    }
    let signed = rem == OpCode::SRem;
    (same_divisor(cx, signed, a.b, u.b) && same_divisor(cx, signed, a.b, v.b)).then_some((a.a, b.a))
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let (a, b) = (cx.node(n.a), cx.node(n.b));
    let (op, pair) = match n.op {
        OpCode::And if a.op == OpCode::Eq && b.op == OpCode::Eq => (
            CmpOp::Eq,
            dividends(cx, operands(cx, a.a, a.b), operands(cx, b.a, b.b)),
        ),
        OpCode::Or if a.op == OpCode::Ne && b.op == OpCode::Ne => (
            CmpOp::Ne,
            dividends(cx, operands(cx, a.a, a.b), operands(cx, b.a, b.b)),
        ),
        OpCode::Eq | OpCode::Ne => {
            let pair = if a.op == OpCode::Concat && b.op == OpCode::Concat {
                dividends(cx, (a.a, b.a), (a.b, b.b))
            } else if a.op == OpCode::Or && cx.const_val(n.b).is_some_and(|v| v.is_zero()) {
                difference(cx, a.a)
                    .zip(difference(cx, a.b))
                    .and_then(|(x, y)| dividends(cx, x, y))
            } else {
                return Ok(None);
            };
            (
                if n.op == OpCode::Eq {
                    CmpOp::Eq
                } else {
                    CmpOp::Ne
                },
                pair,
            )
        }
        _ => return Ok(None),
    };
    let Some((x, y)) = pair else { return Ok(None) };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| cx.c_cmp(op, x, y))?;
    finish_word(r, cx, id, e, before, &[x, y], Fin::FINAL, false).map(Some)
}

/// Counterexample clauses may observe the projections separately. Check
/// them before the prover lifts any one of them into a local assumption.
/// A miss (including exhaustion) leaves all original clauses in place.
#[cfg(feature = "prove")]
pub(crate) fn conflict(
    cx: &Context,
    ops: u128,
    units: &[u32],
    external: &[u32],
    allowance: &mut crate::engine::Allowance,
) -> Option<Vec<usize>> {
    if units.len() + external.len() < 3 || !possible(ops) {
        return None;
    }
    let limit = (allowance.remaining().pass_work / 8).min(512);
    let mut left = limit;
    let all = || units.iter().chain(external).copied().enumerate();
    // A premise may retain its conjunction as one input assertion.
    // In that case the conjunction's own index justifies the equality.
    let relation = |id| {
        let n = cx.node(id);
        if n.op == OpCode::And {
            let (a, b) = (cx.node(n.a), cx.node(n.b));
            if matches!(a.op, OpCode::Ule | OpCode::Sle) && a.op == b.op && a.a == b.b && a.b == b.a
            {
                return crate::expr::Node::new(OpCode::Eq, 1, a.a, a.b, 0);
            }
        }
        n
    };
    // Equality can also be stated as two opposite weak bounds in
    // the same order. Keep the index of the second bound for the core.
    let companion = |i, n: crate::expr::Node, left: &mut u64| {
        if n.op == OpCode::Eq {
            return Some(i);
        }
        if matches!(n.op, OpCode::Ule | OpCode::Sle) {
            for (j, t) in all() {
                *left = left.checked_sub(1)?;
                let t = cx.node(t);
                if n.op == t.op && n.a == t.b && n.b == t.a {
                    return Some(j);
                }
            }
        }
        None
    };
    let found = (|| {
        for (i, q) in all() {
            left = left.checked_sub(1)?;
            let q = relation(q);
            if !matches!(q.op, OpCode::Eq | OpCode::Ule | OpCode::Sle) {
                continue;
            }
            let pair = operands(cx, q.a, q.b);
            let (a, b) = (cx.node(pair.0), cx.node(pair.1));
            if !matches!(a.op, OpCode::UDiv | OpCode::SDiv) || b.op != a.op || b.b != a.b {
                continue;
            }
            let Some(other) = companion(i, q, &mut left) else {
                continue;
            };
            let target = operands(cx, a.a, b.a);
            let (mut rem, mut unequal) = (None, None);
            for (j, t) in all() {
                left = left.checked_sub(1)?;
                let t = relation(t);
                match t.op {
                    OpCode::Eq | OpCode::Ule | OpCode::Sle
                        if rem.is_none()
                            && dividends(cx, pair, operands(cx, t.a, t.b)).is_some() =>
                    {
                        rem = companion(j, t, &mut left).map(|k| (j, k));
                    }
                    // Either strict order also contradicts equality.
                    OpCode::Ne | OpCode::Ult | OpCode::Slt if operands(cx, t.a, t.b) == target => {
                        unequal = Some(j)
                    }
                    _ => {}
                }
                if let (Some((r, s)), Some(u)) = (rem, unequal) {
                    let mut core = vec![i, other, r, s, u];
                    core.sort_unstable();
                    core.dedup();
                    return Some(core);
                }
            }
        }
        None
    })();
    allowance.spend(&crate::engine::Budget::ZERO.with_pass_work(limit - left));
    found
}
