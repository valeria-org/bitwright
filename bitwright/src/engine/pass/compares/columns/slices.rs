//! Cancel equal contributions to a sum observed modulo 2^k. For a field
//! starting at bit d we prove equality through bit d+k-1, including every
//! column that can carry into the field.
use super::{Context, OpCode, bit};

/// A zero-extended low field can be written with a mask or a cast.
/// An unmasked word is a field of its entire width.
fn low(cx: &Context, id: u32) -> (u32, u16) {
    let n = cx.node(id);
    match n.op {
        OpCode::Extract if n.b == 0 => (n.a, n.width),
        OpCode::Zext => (n.a, cx.wid(n.a)),
        OpCode::And => {
            if let Some(c) = cx.const_val(n.b)
                && let Some(width) = super::super::low_mask_bits(&c)
            {
                return (n.a, width);
            }
            (id, n.width)
        }
        _ => (id, n.width),
    }
}

fn field(cx: &Context, id: u32, width: u16) -> Option<(u32, u32)> {
    let n = cx.node(id);
    let d = match n.op {
        OpCode::Extract => n.b,
        OpCode::LShr => u32::try_from(cx.const_val(n.b)?.to_u64()?).ok()?,
        _ => return None,
    };
    let source_width = u32::from(cx.wid(n.a));
    let end = d.checked_add(u32::from(width))?;
    (d > 0 && end <= source_width.min(64)).then_some((n.a, end))
}

pub(super) struct Cancellation {
    pub sources: [u32; 2],
    pub bits: u32,
    pub rest: [u32; 2],
    pub width: u16,
}

/// For subtraction the position of the equal field must match on both
/// sides. Cancelling the minuends leaves negated words, which are equal
/// exactly when the original words are equal in the same residue ring.
pub(super) fn pair(cx: &Context, a: u32, b: u32) -> Option<Cancellation> {
    let (a, width) = low(cx, a);
    let (b, other) = low(cx, b);
    let (x, y) = (cx.node(a), cx.node(b));
    if width != other || !matches!(x.op, OpCode::Add | OpCode::Sub) || x.op != y.op {
        return None;
    }
    for (i, (p, u)) in [(x.a, x.b), (x.b, x.a)].into_iter().enumerate() {
        let Some((s, bits)) = field(cx, p, width) else {
            continue;
        };
        for (j, (q, v)) in [(y.a, y.b), (y.b, y.a)].into_iter().enumerate() {
            if i != j && x.op == OpCode::Sub {
                continue;
            }
            if let Some((t, end)) = field(cx, q, width)
                && bits == end
                && cx.wid(s) == cx.wid(t)
            {
                let mut sources = [s, t];
                if cx.meta[s as usize].ops & bit(OpCode::Mul) == 0
                    || !matches!(cx.node(s).op, OpCode::Add | OpCode::Sub)
                {
                    sources.swap(0, 1);
                }
                return Some(Cancellation {
                    sources,
                    bits,
                    rest: [u, v],
                    width,
                });
            }
        }
    }
    None
}

/// Share a shifted column already used under Boolean operations. For
/// t = (x << d) + c and 2^d dividing k, x*k = (t-c)*(k >> d). No
/// information about high bits discarded by the shift is needed.
pub(super) fn shifted(cx: &Context, x: u32, k: u64, cuts: &[u32]) -> Option<(u32, u32, u64)> {
    if cuts.is_empty() || k == 0 || k & 1 != 0 || cx.is_const(x) {
        return None;
    }
    for &id in cuts {
        let t = cx.node(id);
        if t.op == OpCode::Add && cx.is_const(t.b) {
            let shift = cx.node(t.a);
            if shift.op == OpCode::Shl
                && shift.a == x
                && let Some(d) = cx.const_val(shift.b).and_then(|v| v.to_u64())
                && d <= u64::from(k.trailing_zeros())
            {
                return Some((id, t.b, k >> d));
            }
        }
    }
    None
}
