//! Synthesize one masked adder from independently computed fields. The
//! lane boundaries come from the extracts or masks, so fields can have
//! different widths, directions and operations.

use super::{
    BinOp, BitVec, Context, Counter, Fin, OpCode, PassKind, Runner, Step, Stop, UnOp, finish,
};
use crate::facts::known::{
    bv_and, bv_not, bv_or, bv_shl, bv_xor, leading_zeros, low_mask, trailing_zeros,
};

#[derive(Clone, Copy)]
enum Field {
    Copy(u32),
    Both(OpCode, u32, u32),
}

fn concat_field(cx: &Context, id: u32, off: u16, width: u16) -> Option<Field> {
    let node = cx.node(id);
    let aligned = |v| {
        let p = cx.node(v);
        (p.op == OpCode::Extract && p.b == u32::from(off) && cx.wid(p.a) == width).then_some(p.a)
    };
    if let Some(src) = aligned(id) {
        // A truncation of the full sum is equivalent only at offset zero.
        let op = cx.node(src);
        if off == 0 && matches!(op.op, OpCode::Add | OpCode::Sub) {
            return Some(Field::Both(op.op, op.a, op.b));
        }
        return Some(Field::Copy(src));
    }
    if !matches!(node.op, OpCode::Add | OpCode::Sub | OpCode::Xor) {
        return None;
    }
    Some(Field::Both(node.op, aligned(node.a)?, aligned(node.b)?))
}

/// A mask on the output alone cannot prevent an incoming carry or borrow.
/// Require each operand to retain the entire field and clear all lower bits.
fn masked_field(cx: &Context, id: u32) -> Option<(Field, u16, u16)> {
    let masked = |v| {
        let p = cx.node(v);
        if p.op != OpCode::And {
            return None;
        }
        cx.const_val(p.b)
            .map(|k| (p.a, k))
            .or_else(|| cx.const_val(p.a).map(|k| (p.b, k)))
    };
    let (inner, m) = masked(id)?;
    let op = cx.node(inner);
    if !matches!(op.op, OpCode::Add | OpCode::Sub) || m.is_zero() {
        return None;
    }
    let off = trailing_zeros(&m);
    let end = u32::from(cx.wid(id)) - leading_zeros(&m);
    let prefix = low_mask(m.width(), end);
    if m != bv_shl(&low_mask(m.width(), end - off), off) {
        return None;
    }
    let source = |v| match masked(v) {
        Some((base, k)) if bv_and(&prefix, &k) == m => Some(base),
        _ if off == 0 => Some(v),
        _ => None,
    };
    Some((
        Field::Both(op.op, source(op.a)?, source(op.b)?),
        off as u16,
        (end - off) as u16,
    ))
}

pub(super) fn pack(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let concat = node.op == OpCode::Concat;
    if !concat {
        // Most ORs are unrelated. Don't scan a chain unless both arms can
        // be masked sums, with at least one more OR below.
        let arm = |id| {
            let p = cx.node(id);
            p.op == OpCode::Or
                || (p.op == OpCode::And
                    && cx.is_const(p.b)
                    && matches!(cx.node(p.a).op, OpCode::Add | OpCode::Sub))
        };
        if node.op != OpCode::Or
            || !arm(node.a)
            || !arm(node.b)
            || (cx.node(node.a).op != OpCode::Or && cx.node(node.b).op != OpCode::Or)
        {
            return Ok(None);
        }
    }
    let w = cx.width_of(n);
    let mut stack = vec![(n, 0u16)];
    let mut fields = Vec::new();
    let mut sources = Vec::new();
    let mut branches = 0;
    while let Some((id, base)) = stack.pop() {
        r.meter.charge(Counter::PassWork, 1)?;
        let p = cx.node(id);
        if p.op == node.op {
            branches += 1;
            // Concat is bounded by the register width. OR can be an
            // arbitrarily deep shared DAG, so limit its expansion.
            if !concat && branches >= 64 {
                return Ok(None);
            }
            let step = if concat { cx.wid(p.b) } else { 0 };
            stack.push((p.a, base + step));
            stack.push((p.b, base));
            continue;
        }
        let piece = if concat {
            concat_field(cx, id, base, w.bits()).map(|f| (f, base, cx.wid(id)))
        } else {
            masked_field(cx, id)
        };
        let Some((field, off, len)) = piece else {
            return Ok(None);
        };
        let (a, b) = match field {
            Field::Copy(v) => (v, v),
            Field::Both(_, a, b) => (a, b),
        };
        for v in [a, b] {
            if !sources.contains(&v) {
                if sources.len() == 2 {
                    return Ok(None);
                }
                sources.push(v);
            }
        }
        fields.push((field, off, len));
    }
    let &[x, y] = sources.as_slice() else {
        return Ok(None);
    };
    if fields.len() < 3 {
        return Ok(None);
    }
    let zero = BitVec::zero(w);
    let mut occupied = zero;
    let (mut h_x, mut h_y) = (zero, zero);
    let (mut inv_x, mut inv_y, mut carry) = (zero, zero, zero);
    let mut low = zero;
    for (field, off, len) in fields {
        r.meter
            .charge(Counter::PassWork, u64::from(w.bits().div_ceil(64)))?;
        let one = |k: u16| bv_shl(&BitVec::one(w), u32::from(k));
        let mask = bv_shl(&low_mask(w, u32::from(len)), u32::from(off));
        if !bv_and(&occupied, &mask).is_zero() {
            return Ok(None);
        }
        occupied = bv_or(&occupied, &mask);
        match field {
            Field::Copy(src) => {
                let h = if src == x { &mut h_x } else { &mut h_y };
                *h = bv_or(h, &mask);
            }
            Field::Both(op, a, b) => {
                if a == b {
                    return Ok(None);
                }
                let top = if op == OpCode::Xor {
                    mask
                } else {
                    one(off + len - 1)
                };
                h_x = bv_or(&h_x, &top);
                h_y = bv_or(&h_y, &top);
                low = bv_or(&low, &bv_xor(&mask, &top));
                if op == OpCode::Sub {
                    let inv = if b == x { &mut inv_x } else { &mut inv_y };
                    *inv = bv_or(inv, &mask);
                    carry = bv_or(&carry, &one(off));
                }
            }
        }
    }
    // A subtracted input is complemented only inside that field, and
    // receives one unit at its low bit. With both high bits cleared, even
    // (2^(len-1)-1)*2 + 1 fits, so no carry can reach the next field.
    // XOR restores the omitted bits. Copies and XORs skip the adder.
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let with_mask = |cx: &mut Context, op, v, k: &BitVec| {
            let c = cx.mk_const(k)?;
            cx.c_bin(op, v, c)
        };
        if inv_y.is_ones() {
            // All fields compute x-y. Forcing the high bit of x kills
            // borrow and saves the separate +1 at every lane start.
            let a = with_mask(cx, BinOp::Or, x, &h_x)?;
            let b = with_mask(cx, BinOp::And, y, &low)?;
            let d = cx.c_bin(BinOp::Sub, a, b)?;
            let ny = cx.c_un(UnOp::Not, y)?;
            let xy = cx.c_bin(BinOp::Xor, x, ny)?;
            let fix = with_mask(cx, BinOp::And, xy, &h_x)?;
            return cx.c_bin(BinOp::Xor, d, fix);
        }
        let a = if inv_x.is_zero() {
            x
        } else {
            with_mask(cx, BinOp::Xor, x, &inv_x)?
        };
        let b = if inv_y.is_zero() {
            y
        } else {
            with_mask(cx, BinOp::Xor, y, &inv_y)?
        };
        let hi = if h_x == h_y {
            let xy = cx.c_bin(BinOp::Xor, a, b)?;
            with_mask(cx, BinOp::And, xy, &h_x)?
        } else if low.is_zero() && carry.is_zero() && h_y == bv_not(&h_x) {
            let xy = cx.c_bin(BinOp::Xor, a, b)?;
            let chosen = with_mask(cx, BinOp::And, xy, &h_x)?;
            return cx.c_bin(BinOp::Xor, b, chosen);
        } else {
            let ax = with_mask(cx, BinOp::And, a, &h_x)?;
            let by = with_mask(cx, BinOp::And, b, &h_y)?;
            cx.c_bin(BinOp::Xor, ax, by)?
        };
        if low.is_zero() && carry.is_zero() {
            return Ok(hi);
        }
        let al = with_mask(cx, BinOp::And, a, &low)?;
        let bl = with_mask(cx, BinOp::And, b, &low)?;
        let sum = cx.c_bin(BinOp::Add, al, bl)?;
        let sum = if carry.is_zero() {
            sum
        } else {
            with_mask(cx, BinOp::Add, sum, &carry)?
        };
        cx.c_bin(BinOp::Xor, sum, hi)
    })?;
    finish(
        r,
        cx,
        if concat {
            PassKind::Casts
        } else {
            PassKind::Bitwise
        },
        n,
        e,
        before,
        &sources,
        Fin::FINAL,
    )
    .map(Some)
}
