//! Arithmetic on the low bits of a word. A masked limb wraps at the
//! width of its mask, even when the underlying sum has bits above it.
use super::{
    BinOp, BitVec, CmpOp, Context, Fin, OpCode, PassKind, Runner, Step, Stop, UnOp, finish,
};
use crate::facts::known::{bv_and, low_mask, trailing_zeros};

/// The word observed modulo 2^k, and k. Only low fields are closed under
/// addition and subtraction without an extra carry from the discarded bits.
fn field(cx: &Context, id: u32) -> Option<(u32, u16)> {
    let v = cx.node(id);
    match v.op {
        OpCode::Extract if v.b == 0 => Some((v.a, v.width)),
        OpCode::And => {
            let (x, m) = if let Some(m) = cx.const_val(v.b) {
                (v.a, m)
            } else {
                (v.b, cx.const_val(v.a)?)
            };
            Some((x, super::low_mask_bits(&m)?))
        }
        _ => None,
    }
}

/// For nonzero d in the field, (x+d) mod 2^k < x iff x > mask-d.
/// For a conditional +1 or -1 the carry or borrow is just the incoming
/// flag AND a test of the appropriate endpoint. The strict comparison
/// in the opposite direction must also be false when the flag is clear.
fn wrap(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let Some((a, ka)) = field(cx, node.a) else {
        return Ok(None);
    };
    let Some((b, kb)) = field(cx, node.b) else {
        return Ok(None);
    };
    if ka != kb {
        return Ok(None);
    }
    for (sum, base, read, lhs) in [(a, b, node.b, true), (b, a, node.a, false)] {
        let v = cx.node(sum);
        let sub = v.op == OpCode::Sub;
        let delta = match v.op {
            OpCode::Add | OpCode::Sub if v.a == base => v.b,
            OpCode::Add if v.b == base => v.a,
            _ => continue,
        };
        let w = cx.width_of(read);
        let mask = low_mask(w, u32::from(ka));
        let before = cx.len() as u32;
        let non_strict = node.op == OpCode::Ule;
        let (e, stops) = if let Some(mut d) = cx.const_val(delta) {
            if sub {
                d = BitVec::un_unchecked(UnOp::Neg, &d);
            }
            if d.width() != w {
                d = d.trunc(w).expect("a low field is narrower than its base");
            }
            let d = bv_and(&d, &mask);
            let e = if d.is_zero() {
                super::bool_const(r, cx, non_strict)?
            } else {
                let bound = super::sub(&mask, &d);
                let k = r.build(cx, |cx| cx.mk_const(&bound))?;
                r.build(cx, |cx| {
                    // A nonzero displacement cannot leave the field equal.
                    if lhs {
                        cx.c_cmp(CmpOp::Ult, k, read)
                    } else {
                        cx.c_cmp(CmpOp::Ule, read, k)
                    }
                })?
            };
            (e, vec![read])
        } else {
            let z = cx.node(delta);
            if !matches!(z.op, OpCode::Zext | OpCode::Sext) || cx.wid(z.a) != 1 {
                continue;
            }
            let dec = sub ^ (z.op == OpCode::Sext);
            let limit = if dec { BitVec::zero(w) } else { mask };
            let op = if lhs ^ non_strict ^ dec {
                CmpOp::Eq
            } else {
                CmpOp::Ne
            };
            let k = r.build(cx, |cx| cx.mk_const(&limit))?;
            let endpoint = r.build(cx, |cx| cx.c_cmp(op, read, k))?;
            let flag = r.build(cx, |cx| cx.c_bin(BinOp::And, z.a, endpoint))?;
            let e = if non_strict {
                r.build(cx, |cx| cx.c_un(UnOp::Not, flag))?
            } else {
                flag
            };
            (e, vec![read, z.a])
        };
        return finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL).map(Some);
    }
    Ok(None)
}

/// A necessary low-bit congruence of two *equal* words. For matching
/// multiplication by c we may only cancel c modulo 2^(w-v2(c)).
fn required(cx: &Context, a: u32, b: u32) -> (u32, u32, u16) {
    if let (Some((x, k)), Some((y, l))) = (field(cx, a), field(cx, b))
        && k == l
        && cx.wid(x) == cx.wid(y)
    {
        return (x, y, k);
    }
    let (x, y) = (cx.node(a), cx.node(b));
    if x.op == OpCode::Mul && y.op == OpCode::Mul {
        for (u, c) in [(x.a, x.b), (x.b, x.a)] {
            if let Some(k) = cx.const_val(c) {
                let v = if y.a == c {
                    y.b
                } else if y.b == c {
                    y.a
                } else {
                    continue;
                };
                return (u, v, x.width.saturating_sub(trailing_zeros(&k) as u16));
            }
        }
    }
    (a, b, cx.wid(a))
}

/// Given equality of the guard's operands, prove equality of two
/// consumers. The consumer walk supplies only a sufficient condition,
/// so it is never used backwards to infer facts about the guard.
fn implies(cx: &Context, guard: u32, a: u32, b: u32) -> bool {
    let g = cx.node(guard);
    let (x, y, have) = required(cx, g.a, g.b);
    let (p, q, need) = super::peel_congruence(cx, a, b);
    have >= need && ((x == p && y == q) || (x == q && y == p))
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let result = match node.op {
        OpCode::Ult | OpCode::Ule => return wrap(r, cx, n),
        OpCode::Eq | OpCode::Ne => {
            let (a, b) = (cx.node(node.a), cx.node(node.b));
            if !matches!(a.op, OpCode::RotL | OpCode::RotR)
                || !matches!(b.op, OpCode::RotL | OpCode::RotR)
                || a.a != b.a
                || !a.width.is_power_of_two()
            {
                return Ok(None);
            }
            // Rotation by a count on a W-bit word reads just log2(W)
            // low bits for power-of-two W. Negating the count reverses
            // direction in this quotient. Differing counts say nothing
            // about equality, since the payload could be periodic.
            let count = if a.op == b.op {
                b.b
            } else {
                r.build(cx, |cx| cx.c_un(UnOp::Neg, b.b))?
            };
            let bits = a.width.trailing_zeros() as u16;
            if a.b != count && !super::super::poly::equal_mod(r, cx, a.b, count, bits)? {
                return Ok(None);
            }
            super::bool_const(r, cx, node.op == OpCode::Eq)?
        }
        OpCode::Select => {
            let g = cx.node(node.a);
            if !matches!(g.op, OpCode::Eq | OpCode::Ne) || !implies(cx, node.a, node.b, node.c) {
                return Ok(None);
            }
            // On the equality branch either value is correct. Keep the
            // value selected on the other branch, where the guard says less.
            if g.op == OpCode::Eq { node.c } else { node.b }
        }
        OpCode::And | OpCode::Or if node.width == 1 => {
            let eq = if node.op == OpCode::And {
                OpCode::Eq
            } else {
                OpCode::Ne
            };
            let mut answer = None;
            for (g, t) in [(node.a, node.b), (node.b, node.a)] {
                let target = cx.node(t);
                if cx.node(g).op == eq && target.op == eq && implies(cx, g, target.a, target.b) {
                    answer = Some(g);
                    break;
                }
            }
            let Some(answer) = answer else {
                return Ok(None);
            };
            answer
        }
        _ => return Ok(None),
    };
    finish(
        r,
        cx,
        PassKind::Compares,
        n,
        result,
        cx.len() as u32,
        &[result],
        Fin::FINAL,
    )
    .map(Some)
}
