//! Rank in the subset order. A strict subset has strictly fewer set bits.
//! Counts must be observed in full. Signed order agrees only for nonnegative counts.
use super::super::{bitwise, order};
use super::{BinOp, BitVec, CmpOp, Context, Counter, Fin, OpCode, Runner, Step, Stop, finish_word};

fn subset(r: &mut Runner<'_, '_>, cx: &Context, x: u32, y: u32) -> Result<bool, Stop> {
    let mut left = order::SUBMASK_STEPS;
    let yes = order::submask(cx, x, 0, y, 0, cx.wid(x), &mut left);
    r.meter
        .charge(Counter::PassWork, u64::from(order::SUBMASK_STEPS - left))?;
    Ok(yes)
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    op: CmpOp,
    x: u32,
    y: u32,
) -> Result<Option<Step>, Stop> {
    if cx.wid(x) != cx.wid(y) {
        return Ok(None);
    }
    // Popcnt and the lossless extensions accepted by the caller never exceed
    // the operand width. For widths one and two the sign bit can be set.
    let op = match op {
        CmpOp::Slt | CmpOp::Sle if cx.wid(cx.node(id).a) < 3 => return Ok(None),
        CmpOp::Slt => CmpOp::Ult,
        CmpOp::Sle => CmpOp::Ule,
        op => op,
    };
    let (xy, yx) = if subset(r, cx, x, y)? {
        (true, false)
    } else if subset(r, cx, y, x)? {
        (false, true)
    } else {
        bitwise::inclusion(r, cx, x, y)?
    };
    if !xy && !yx {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let cmp = match op {
        CmpOp::Ule if xy => None,
        CmpOp::Ult if yx => None,
        CmpOp::Ule | CmpOp::Eq => Some(CmpOp::Eq),
        CmpOp::Ult | CmpOp::Ne => Some(CmpOp::Ne),
        _ => return Ok(None),
    };
    let Some(cmp) = cmp else {
        if r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id))) {
            return Ok(None);
        }
        let e = super::bool_const(r, cx, op == CmpOp::Ule)?;
        return finish_word(r, cx, id, e, before, &[], Fin::FINAL, false).map(Some);
    };
    // Test equality of the sets, eliminating common operations when their
    // symmetric difference is just a XOR b (meet vs join) or a AND b (XOR vs join).
    let (a, b) = (cx.node(x), cx.node(y));
    let (a, b) = if a.op == OpCode::Or { (b, a) } else { (a, b) };
    let (e, atoms) = if b.op == OpCode::Or
        && matches!(a.op, OpCode::And | OpCode::Xor)
        && ((a.a == b.a && a.b == b.b) || (a.a == b.b && a.b == b.a))
    {
        let e = r.build(cx, |cx| {
            if a.op == OpCode::And {
                return cx.c_cmp(cmp, a.a, a.b);
            }
            let common = cx.c_bin(BinOp::And, a.a, a.b)?;
            let zero = cx.mk_const(&BitVec::zero(cx.width_of(common)))?;
            cx.c_cmp(cmp, common, zero)
        })?;
        (e, [a.a, a.b])
    } else {
        (r.build(cx, |cx| cx.c_cmp(cmp, x, y))?, [x, y])
    };
    finish_word(r, cx, id, e, before, &atoms, Fin::FINAL, false).map(Some)
}
