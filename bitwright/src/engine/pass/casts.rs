//! The casts pass: an `extract<lo, n>(x)` (a `trunc` when `lo = 0`) is pushed into `x`:
//!
//! - through `+ − * neg` when `lo = 0` (the low bits of a sum, difference or product depend
//!   only on the low bits of its operands), and through `& | ^ ~` and `select` for any `lo`;
//! - through shifts by a constant (an arithmetic shift fills with the sign bit), zero and
//!   sign extensions, and `concat`, by re-indexing (or becoming the constant 0, or the
//!   extension of the part that remains); across the seam of a `concat` only in an arm of a
//!   `select` (the limbs on either side of it; elsewhere the slice of the joined word is
//!   what the limb passes read);
//! - above bit `lo` through `a + a` (the bits one lower), and through `+ − *` where an operand's
//!   low `lo` bits are known zero (nothing carries in from below).
//!
//! The narrowing is computed for the whole region below the extract (bounded), and replaces the
//! node only when that region gets strictly smaller: `trunc(zext(x) + zext(y))` becomes
//! `x + y`, while `trunc(a + b)` over opaque operands stays as it is. Where it reaches a node
//! whose slice something else already reads, it uses that slice: narrowing the node again
//! would build it a second time, which pays for neither reader while the other holds it.
//!
//! A `concat` of two values that are neighbouring slices of one bitwise value once the upper
//! one is pushed into it (`concat(hi(a) | hi(b), lo(a | b))`) is the slice that covers both.
//!
//! The other way, `select(c, F(a), F(b))` is `F(select(c, a, b))` where the two arms are the
//! same operations over operands that differ in a pair or two, and doing them once makes the
//! DAG smaller: a register read limb by limb, each limb through its own `select`, is the limbs
//! of the selected register.

use super::{Fin, PassKind, Runner, Step, Stop, finish};
use crate::BitVec;
use crate::engine::budget::Counter;
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::ops::{BinOp, UnOp};

/// The most extract pushes per narrowing.
const MAX_PUSHES: u32 = 128;

struct Narrow {
    /// Results per (node, lo, n).
    memo: IdMap<(u32, u16, u16), u32>,
    /// Nodes where narrowing stopped (the region's atoms).
    stops: Vec<u32>,
    pushes: u32,
    /// What the facts a push relied on contribute to the node's finality.
    fin: Fin,
    /// The extract the narrowing is of (its own node), where a slice some other node already
    /// reads is used as it is (see [`live_slice`]).
    own: Option<u32>,
    /// Whether a slice met whole is pushed into its operand like one asked for (see
    /// [`spelled`]).
    whole: bool,
    /// How many `select`s the narrowing is in an arm of.
    arms: u32,
}

/// The node `extract<lo, n>(x)` where it exists and something live reads it, other than
/// `own`: a narrowing that reaches `x` uses it, where pushing on would build the slice a
/// second time (the low half of a word two limbs read, each of which alone frees nothing by
/// narrowing it).
fn live_slice(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    own: u32,
    x: u32,
    lo: u16,
    n: u16,
) -> Result<Option<u32>, Stop> {
    if matches!(
        cx.node(x).op,
        OpCode::Extract | OpCode::Zext | OpCode::Sext | OpCode::Concat | OpCode::Const
    ) {
        return Ok(None);
    }
    let Some(e) = cx.find(&crate::expr::Node::new(
        OpCode::Extract,
        n,
        x,
        u32::from(lo),
        0,
    )) else {
        return Ok(None);
    };
    if e == own {
        return Ok(None);
    }
    super::refresh_uses(r, cx)?;
    Ok(is_live(r, e).then_some(e))
}

fn is_live(r: &Runner<'_, '_>, id: u32) -> bool {
    !r.life.dead.contains(id) && r.life.live.uses(id).is_some_and(|u| u > 0)
}

/// Whether the low `lo` bits of `i` are known zero (so a sum or product with it carries
/// nothing into the bits above), and what that relied on.
fn low_zero(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    i: u32,
    lo: u16,
) -> Result<(bool, Fin), Stop> {
    let w = cx.wid(i);
    if lo == 0 {
        return Ok((true, Fin::FINAL));
    }
    if w <= 64 {
        let (k, fin) = super::known_words(r, cx, i)?;
        let need = if lo >= 64 { u64::MAX } else { (1u64 << lo) - 1 };
        return Ok((k.is_some_and(|[zero, _]| zero & need == need), fin));
    }
    let (k, fin) = super::known(r, cx, i)?;
    let need = crate::facts::known::low_mask(
        crate::Width::new(w).map_err(|e| Stop::Error(e.into()))?,
        u32::from(lo),
    );
    Ok((
        k.is_some_and(|k| crate::facts::known::bv_and(&k.known_zero(), &need) == need),
        fin,
    ))
}

/// The carry into bit `lo` of `a + b` (of `a − b`, as `a + ~b + 1`, when `sub`), when the
/// operands' known bits below `lo` decide it, and what that relied on. From the carry into bit
/// 0 up, each bit's carry out is the majority of its two operand bits and its carry in, known
/// when two of the three are known and agree: a bit known zero in both stops any carry, one
/// known one in both makes one, and a known carry passes a bit known to differ.
fn carry_in(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    lo: u16,
    sub: bool,
) -> Result<(Option<bool>, Fin), Stop> {
    let (ka, fa) = super::known(r, cx, a)?;
    let (kb, fb) = super::known(r, cx, b)?;
    let fin = fa.and(fb);
    let (Some(ka), Some(kb)) = (ka, kb) else {
        return Ok((None, fin));
    };
    let bit = |k: &crate::facts::KnownBits, j: u16, flip: bool| {
        if k.known_one().bit(j) == Some(true) {
            Some(!flip)
        } else if k.known_zero().bit(j) == Some(true) {
            Some(flip)
        } else {
            None
        }
    };
    let mut c = Some(sub);
    for j in 0..lo {
        let (x, y) = (bit(&ka, j, false), bit(&kb, j, sub));
        c = match (x, y, c) {
            (Some(p), Some(q), _) | (Some(p), _, Some(q)) | (_, Some(p), Some(q)) if p == q => {
                Some(p)
            }
            _ => None,
        };
    }
    Ok((c, fin))
}

/// Whether `a + b` is provably free of unsigned overflow at their width (`umax(a) + umax(b) < 2^W`).
fn add_no_uoverflow(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
) -> Result<(bool, Fin), Stop> {
    let (fa, fina) = super::facts(r, cx, a)?;
    let (fb, finb) = super::facts(r, cx, b)?;
    let fin = fina.and(finb);
    let (Some(fa), Some(fb)) = (fa, fb) else {
        return Ok((false, fin));
    };
    let hi_a = fa.urange().hi();
    let hi_b = fb.urange().hi();
    let sum = BitVec::bin_unchecked(BinOp::Add, &hi_a, &hi_b);
    let nuw = BitVec::cmp_unchecked(crate::CmpOp::Ule, &hi_a, &sum);
    Ok((nuw, fin))
}

/// Whether `a - b` is provably free of unsigned borrow at their width (`umin(a) >=u umax(b)`).
fn sub_no_uborrow(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
) -> Result<(bool, Fin), Stop> {
    let (fa, fina) = super::facts(r, cx, a)?;
    let (fb, finb) = super::facts(r, cx, b)?;
    let fin = fina.and(finb);
    let (Some(fa), Some(fb)) = (fa, fb) else {
        return Ok((false, fin));
    };
    let lo_a = fa.urange().lo();
    let hi_b = fb.urange().hi();
    let no_borrow = BitVec::cmp_unchecked(crate::CmpOp::Ule, &hi_b, &lo_a);
    Ok((no_borrow, fin))
}

/// Computes `zext<target_w>(x)` by pushing `zext` through width-preserving / no-unsigned-overflow
/// operations up to `depth` and within `budget` visited nodes, recording boundary atoms in `stops`.
fn widen_nuw_zext(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    target_w: crate::Width,
    depth: u8,
    budget: &mut u8,
    stops: &mut Vec<u32>,
) -> Result<(u32, Fin), Stop> {
    r.meter.charge(Counter::PassWork, 1)?;
    if let Some(c) = cx.const_val(x) {
        let zc = c.zext(target_w).map_err(|e| Stop::Error(e.into()))?;
        return Ok((r.build(cx, |cx| cx.mk_const(&zc))?, Fin::FINAL));
    }
    if depth == 0 || *budget == 0 {
        stops.push(x);
        return Ok((r.build(cx, |cx| cx.c_zext(x, target_w.bits()))?, Fin::FINAL));
    }
    *budget -= 1;
    let node = cx.node(x);
    let nw = node.width;
    match node.op {
        OpCode::Zext => {
            stops.push(node.a);
            Ok((
                r.build(cx, |cx| cx.c_zext(node.a, target_w.bits()))?,
                Fin::FINAL,
            ))
        }
        OpCode::And | OpCode::Or | OpCode::Xor => {
            let (wa, fa) = widen_nuw_zext(r, cx, node.a, target_w, depth - 1, budget, stops)?;
            let (wb, fb) = widen_nuw_zext(r, cx, node.b, target_w, depth - 1, budget, stops)?;
            let bin = node.op.as_bin().unwrap();
            let e = r.build(cx, |cx| cx.c_bin(bin, wa, wb))?;
            Ok((e, fa.and(fb)))
        }
        OpCode::Shl if cx.const_val(node.b).and_then(|v| v.to_u64()).is_some() => {
            let s = cx.const_val(node.b).and_then(|v| v.to_u64()).unwrap();
            if s >= u64::from(nw) {
                return Ok((
                    r.build(cx, |cx| cx.mk_const(&BitVec::zero(target_w)))?,
                    Fin::FINAL,
                ));
            }
            let s32 = s as u32;
            let (kb_opt, kfin) = super::known(r, cx, node.a)?;
            let w_in = cx.width_of(node.a);
            let keep = crate::facts::known::low_mask(w_in, u32::from(nw) - s32);
            let top = crate::facts::known::bv_not(&keep);
            if kb_opt.is_some_and(|kb| crate::facts::known::bv_and(&kb.known_zero(), &top) == top) {
                let (wa, fa) = widen_nuw_zext(r, cx, node.a, target_w, depth - 1, budget, stops)?;
                let e = r.build(cx, |cx| {
                    let sc = cx.mk_const(&BitVec::wrapping_from_u64(target_w, s))?;
                    cx.c_bin(BinOp::Shl, wa, sc)
                })?;
                Ok((e, kfin.and(fa)))
            } else {
                stops.push(x);
                Ok((
                    r.build(cx, |cx| cx.c_zext(x, target_w.bits()))?,
                    kfin.unchanged(),
                ))
            }
        }
        OpCode::LShr if cx.const_val(node.b).and_then(|v| v.to_u64()).is_some() => {
            let s = cx.const_val(node.b).and_then(|v| v.to_u64()).unwrap();
            if s >= u64::from(nw) {
                return Ok((
                    r.build(cx, |cx| cx.mk_const(&BitVec::zero(target_w)))?,
                    Fin::FINAL,
                ));
            }
            let (wa, fa) = widen_nuw_zext(r, cx, node.a, target_w, depth - 1, budget, stops)?;
            let e = r.build(cx, |cx| {
                let sc = cx.mk_const(&BitVec::wrapping_from_u64(target_w, s))?;
                cx.c_bin(BinOp::LShr, wa, sc)
            })?;
            Ok((e, fa))
        }
        OpCode::Add => {
            let (nuw, fn_) = add_no_uoverflow(r, cx, node.a, node.b)?;
            if nuw {
                let (wa, fa) = widen_nuw_zext(r, cx, node.a, target_w, depth - 1, budget, stops)?;
                let (wb, fb) = widen_nuw_zext(r, cx, node.b, target_w, depth - 1, budget, stops)?;
                let e = r.build(cx, |cx| cx.c_bin(BinOp::Add, wa, wb))?;
                Ok((e, fn_.and(fa).and(fb)))
            } else {
                stops.push(x);
                Ok((
                    r.build(cx, |cx| cx.c_zext(x, target_w.bits()))?,
                    fn_.unchanged(),
                ))
            }
        }
        OpCode::Sub => {
            let (nob, fn_) = sub_no_uborrow(r, cx, node.a, node.b)?;
            if nob {
                let (wa, fa) = widen_nuw_zext(r, cx, node.a, target_w, depth - 1, budget, stops)?;
                let (wb, fb) = widen_nuw_zext(r, cx, node.b, target_w, depth - 1, budget, stops)?;
                let e = r.build(cx, |cx| cx.c_bin(BinOp::Sub, wa, wb))?;
                Ok((e, fn_.and(fa).and(fb)))
            } else {
                stops.push(x);
                Ok((
                    r.build(cx, |cx| cx.c_zext(x, target_w.bits()))?,
                    fn_.unchanged(),
                ))
            }
        }
        _ => {
            stops.push(x);
            Ok((r.build(cx, |cx| cx.c_zext(x, target_w.bits()))?, Fin::FINAL))
        }
    }
}

/// Computes `x >>u sh` while folding no-loss shifts `(a << k) >>u sh` and `(a >>u k) >>u sh`.
fn lshr_nuw_operand(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    sh: u32,
    w: crate::Width,
    stops: &mut Vec<u32>,
) -> Result<(u32, Fin), Stop> {
    if let Some(c) = cx.const_val(x) {
        let shifted = crate::facts::known::bv_lshr(&c, sh);
        return Ok((r.build(cx, |cx| cx.mk_const(&shifted))?, Fin::FINAL));
    }
    let node = cx.node(x);
    let wb = u32::from(w.bits());
    let mut fallthrough_fin = Fin::FINAL;
    if node.op == OpCode::Shl
        && let Some(k) = cx.const_val(node.b).and_then(|v| v.to_u64())
        && k > 0
        && k < u64::from(wb)
    {
        let k32 = k as u32;
        let (kb_opt, kfin) = super::known(r, cx, node.a)?;
        let keep = crate::facts::known::low_mask(w, wb - k32);
        let top = crate::facts::known::bv_not(&keep);
        if kb_opt.is_some_and(|kb| crate::facts::known::bv_and(&kb.known_zero(), &top) == top) {
            stops.push(node.a);
            if k32 == sh {
                return Ok((node.a, kfin));
            } else if k32 > sh {
                let d = u64::from(k32 - sh);
                let e = r.build(cx, |cx| {
                    let dc = cx.mk_const(&BitVec::wrapping_from_u64(w, d))?;
                    cx.c_bin(BinOp::Shl, node.a, dc)
                })?;
                return Ok((e, kfin));
            } else {
                let d = u64::from(sh - k32);
                let e = r.build(cx, |cx| {
                    let dc = cx.mk_const(&BitVec::wrapping_from_u64(w, d))?;
                    cx.c_bin(BinOp::LShr, node.a, dc)
                })?;
                return Ok((e, kfin));
            }
        }
        fallthrough_fin = kfin.unchanged();
    } else if node.op == OpCode::LShr
        && let Some(k) = cx.const_val(node.b).and_then(|v| v.to_u64())
    {
        let total = k.saturating_add(u64::from(sh));
        if total >= u64::from(wb) {
            return Ok((r.build(cx, |cx| cx.mk_const(&BitVec::zero(w)))?, Fin::FINAL));
        }
        stops.push(node.a);
        let e = r.build(cx, |cx| {
            let tc = cx.mk_const(&BitVec::wrapping_from_u64(w, total))?;
            cx.c_bin(BinOp::LShr, node.a, tc)
        })?;
        return Ok((e, Fin::FINAL));
    }
    stops.push(x);
    let e = r.build(cx, |cx| {
        let sc = cx.mk_const(&BitVec::wrapping_from_u64(w, u64::from(sh)))?;
        cx.c_bin(BinOp::LShr, x, sc)
    })?;
    Ok((e, fallthrough_fin))
}

/// `x` read whole by a caller that compares spellings ([`spelled`]): a slice is pushed into
/// its operand like one asked for, and the operands of the operators a slice passes through
/// at any bit (`& | ^ ~`, extensions) are read the same way. `None` for anything else.
fn respelled(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    st: &mut Narrow,
    x: u32,
) -> Result<Option<u32>, Stop> {
    let node = cx.node(x);
    let w = node.width;
    let bin = match node.op {
        OpCode::And => Some(BinOp::And),
        OpCode::Or => Some(BinOp::Or),
        OpCode::Xor => Some(BinOp::Xor),
        _ => None,
    };
    if bin.is_none()
        && !matches!(
            node.op,
            OpCode::Extract | OpCode::Not | OpCode::Zext | OpCode::Sext
        )
    {
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, 1)?;
    st.pushes += 1;
    if st.pushes > MAX_PUSHES {
        return Ok(None);
    }
    let v = match (node.op, bin) {
        (OpCode::Extract, _) => narrow(r, cx, st, node.a, node.b as u16, w)?,
        (_, Some(op)) => {
            let a = narrow(r, cx, st, node.a, 0, w)?;
            let b = narrow(r, cx, st, node.b, 0, w)?;
            r.build(cx, |cx| cx.c_bin(op, a, b))?
        }
        (OpCode::Not, _) => {
            let a = narrow(r, cx, st, node.a, 0, w)?;
            r.build(cx, |cx| cx.c_un(UnOp::Not, a))?
        }
        _ => {
            let wa = cx.wid(node.a);
            let a = narrow(r, cx, st, node.a, 0, wa)?;
            let sext = node.op == OpCode::Sext;
            r.build(cx, |cx| {
                if sext {
                    cx.c_sext(a, w)
                } else {
                    cx.c_zext(a, w)
                }
            })?
        }
    };
    Ok(Some(v))
}

/// The width `x` is a sum of zero extensions from (of sums and differences of them, at most
/// `depth` deep): `zext(a) + zext(b)` of two values of one width.
pub(super) fn zext_sum(cx: &Context, x: u32, depth: u32) -> Option<u16> {
    let node = cx.node(x);
    match node.op {
        OpCode::Zext => Some(cx.wid(node.a)),
        OpCode::Add | OpCode::Sub if depth > 0 => {
            let (a, b) = (
                zext_sum(cx, node.a, depth - 1)?,
                zext_sum(cx, node.b, depth - 1)?,
            );
            (a == b).then_some(a)
        }
        _ => None,
    }
}

/// The sum `a + b` at the operands' own width where `x` is `zext(a) + zext(b)`, the sum of
/// the two with its carry out, and that sum is a node something live reads: the word the
/// limbs beside the carry are of.
#[cfg(feature = "prove")]
pub(super) fn live_word(r: &mut Runner<'_, '_>, cx: &Context, x: u32) -> Result<Option<u32>, Stop> {
    let node = cx.node(x);
    let (a, b) = (cx.node(node.a), cx.node(node.b));
    if node.op != OpCode::Add
        || a.op != OpCode::Zext
        || b.op != OpCode::Zext
        || cx.wid(a.a) != cx.wid(b.a)
    {
        return Ok(None);
    }
    let m = cx.wid(a.a);
    let find = |p: u32, q: u32| cx.find(&crate::expr::Node::new(OpCode::Add, m, p, q, 0));
    let Some(e) = find(a.a, b.a).or_else(|| find(b.a, a.a)) else {
        return Ok(None);
    };
    super::refresh_uses(r, cx)?;
    Ok(is_live(r, e).then_some(e))
}

/// A constant mask and the other operand of a bitwise operation.
fn masked_word(cx: &Context, x: u32, op: OpCode) -> Option<(u32, BitVec)> {
    let node = cx.node(x);
    if node.op != op {
        return None;
    }
    cx.const_val(node.b)
        .map(|k| (node.a, k))
        .or_else(|| cx.const_val(node.a).map(|k| (node.b, k)))
}

/// Recover a lane of a packed add/subtract. It suffices to check this lane
/// and the single bit immediately below it. A pair of zeroes kills carry
/// into the lane, and 1 minus 0 kills borrow. The correction at the high
/// bit restores the two omitted input bits (and removes the forced 1 for
/// subtraction). This works with irregularly spaced barriers too.
fn packed_lane(cx: &Context, root: u32, lo: u16, len: u16) -> Option<(BinOp, u32, u32)> {
    use crate::facts::known::{bv_and, bv_not, bv_shl, low_mask};
    let top = cx.node(root);
    if top.op != OpCode::Xor || len < 2 {
        return None;
    }
    let (sum, fix) = if matches!(cx.node(top.a).op, OpCode::Add | OpCode::Sub) {
        (cx.node(top.a), top.b)
    } else {
        (cx.node(top.b), top.a)
    };
    let sub = sum.op == OpCode::Sub;
    if !sub && sum.op != OpCode::Add {
        return None;
    }
    let (x, mx) = masked_word(cx, sum.a, if sub { OpCode::Or } else { OpCode::And })?;
    let (y, my) = masked_word(cx, sum.b, OpCode::And)?;
    let (xy, high) = masked_word(cx, fix, OpCode::And)?;
    let width = cx.width_of(root);
    let lane = bv_shl(&low_mask(width, len.into()), lo.into());
    let body = bv_shl(&low_mask(width, u32::from(len - 1)), lo.into());
    let sign = bv_and(&lane, &bv_not(&body));
    if bv_and(&high, &lane) != sign
        || bv_and(&my, &lane) != body
        || bv_and(&mx, &lane) != if sub { sign } else { body }
        || (lo > 0 && (mx.bit(lo - 1) != Some(sub) || my.bit(lo - 1) != Some(false)))
    {
        return None;
    }
    let unnot = |v| {
        let p = cx.node(v);
        if p.op == OpCode::Not {
            (p.a, true)
        } else {
            (v, false)
        }
    };
    let (v, inv) = unnot(xy);
    let xor = cx.node(v);
    if xor.op != OpCode::Xor {
        return None;
    }
    let (a, ia) = unnot(xor.a);
    let (b, ib) = unnot(xor.b);
    let (px, ix) = unnot(x);
    let (py, iy) = unnot(y);
    if (inv ^ ia ^ ib ^ ix ^ iy) != sub || !((a == px && b == py) || (a == py && b == px)) {
        return None;
    }
    Some((if sub { BinOp::Sub } else { BinOp::Add }, x, y))
}

/// A multiplication by a sparse constant copies a short word into
/// disjoint fields. A slice contained in one copy reads that word directly.
/// Check every earlier copy too, since an overlap there could carry in.
fn broadcast_slice(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    st: &mut Narrow,
    x: u32,
    lo: u16,
    n: u16,
) -> Result<Option<u32>, Stop> {
    let Some((src, k)) = masked_word(cx, x, OpCode::Mul) else {
        return Ok(None);
    };
    if k.is_zero() {
        return Ok(None);
    }
    let first = crate::facts::known::trailing_zeros(&k) as u16;
    if lo + n <= first {
        let z = r.build(cx, |cx| cx.mk_const(&BitVec::zero(crate::Width::new(n)?)))?;
        return Ok(Some(z));
    }
    if lo < first {
        return Ok(None);
    }
    // Collect set bit positions of `k` strictly above `first` and below `lo + n`.
    let mut higher = Vec::new();
    for (i, &limb) in k.limbs().iter().enumerate() {
        let mut set = limb;
        while set != 0 {
            r.meter.charge(Counter::PassWork, 1)?;
            let pos = i as u16 * 64 + set.trailing_zeros() as u16;
            if pos >= lo + n {
                break;
            }
            if pos > first {
                if pos > lo {
                    return Ok(None);
                }
                higher.push(pos);
            }
            set &= set - 1;
        }
    }
    if higher.is_empty() {
        // No copy above `first` reaches bits `[0, lo + n)`, so `(src * k)` agrees with
        // `src << first` on `[lo, lo + n)` unconditionally.
        if first == 0 && lo == 0 {
            return Ok(None);
        }
        return Ok(Some(narrow(r, cx, st, src, lo - first, n)?));
    }
    let (bits, proof) = super::known(r, cx, src)?;
    st.fin = st.fin.and(proof.unchanged());
    let Some(bits) = bits else { return Ok(None) };
    let used = cx.wid(src) - bits.leading_known_zeros() as u16;
    if used == 0 {
        return Ok(None);
    }
    let mut last = first;
    for pos in higher {
        if pos < last + used {
            return Ok(None);
        }
        last = pos;
    }
    st.fin = st.fin.and(proof);
    Ok(Some(narrow(r, cx, st, src, lo - last, n)?))
}

/// `extract<lo, n>(x)`, narrowed as far as the rules above allow.
fn narrow(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    st: &mut Narrow,
    x: u32,
    lo: u16,
    n: u16,
) -> Result<u32, Stop> {
    if let Some(&v) = st.memo.get(&(x, lo, n)) {
        return Ok(v);
    }
    let w = cx.wid(x);
    if lo == 0 && n == w {
        if st.whole
            && let Some(v) = respelled(r, cx, st, x)?
        {
            st.memo.insert((x, lo, n), v);
            return Ok(v);
        }
        st.stops.push(x);
        return Ok(x);
    }
    if let Some(own) = st.own
        && let Some(e) = live_slice(r, cx, own, x, lo, n)?
    {
        st.stops.push(e);
        st.memo.insert((x, lo, n), e);
        return Ok(e);
    }
    r.meter.charge(Counter::PassWork, 1)?;
    r.meter.check()?;
    let node = cx.node(x);
    let stop = |r: &mut Runner<'_, '_>, cx: &mut Context, st: &mut Narrow| -> Result<u32, Stop> {
        st.stops.push(x);
        r.build(cx, |cx| cx.c_extract(x, lo, n))
    };
    st.pushes += 1;
    if st.pushes <= MAX_PUSHES && matches!(node.op, OpCode::Sub | OpCode::Xor) {
        use crate::facts::known::{bv_shl, low_mask};
        let mask = bv_shl(&low_mask(cx.width_of(x), u32::from(n)), u32::from(lo));
        if let Some((value, proof)) = super::relations::constant_on(r, cx, x, &mask)?
            && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(x)))
        {
            let width = crate::Width::new(n).map_err(|e| Stop::Error(e.into()))?;
            let bits = value
                .extract(lo, width)
                .map_err(|e| Stop::Error(e.into()))?;
            let c = r.build(cx, |cx| cx.mk_const(&bits))?;
            st.fin = st.fin.and(proof);
            st.memo.insert((x, lo, n), c);
            return Ok(c);
        }
    }
    let v = if st.pushes > MAX_PUSHES {
        stop(r, cx, st)?
    } else if let Some(c) = cx.const_val(x) {
        let v = c
            .extract(lo, crate::Width::new(n).map_err(|e| Stop::Error(e.into()))?)
            .map_err(|e| Stop::Error(e.into()))?;
        r.build(cx, |cx| cx.mk_const(&v))?
    } else if let Some((op, x, y)) = packed_lane(cx, x, lo, n) {
        let a = narrow(r, cx, st, x, lo, n)?;
        let b = narrow(r, cx, st, y, lo, n)?;
        r.build(cx, |cx| cx.c_bin(op, a, b))?
    } else if node.op == OpCode::Mul
        && let Some(lane) = broadcast_slice(r, cx, st, x, lo, n)?
    {
        lane
    } else {
        match node.op {
            OpCode::Add | OpCode::Sub | OpCode::Mul if lo == 0 => {
                let a = narrow(r, cx, st, node.a, 0, n)?;
                let b = narrow(r, cx, st, node.b, 0, n)?;
                let op = node.op.as_bin().unwrap_or(BinOp::Add);
                r.build(cx, |cx| cx.c_bin(op, a, b))?
            }
            // `a + a` is `a << 1` (the linear pass writes it so): the bits one lower.
            OpCode::Add if node.a == node.b => narrow(r, cx, st, node.a, lo - 1, n)?,
            // Above bit `lo`, a sum or difference is the sum or difference of its operands' bits
            // there and the carry into bit `lo`, when the operands' known bits below decide it:
            // nothing carries past a bit known zero in both (a guard bit between packed lanes),
            // or from operands whose low bits are known zero (`(a + 2^lo·b') >> lo` is
            // `(a >> lo) + b'`).
            OpCode::Add | OpCode::Sub => {
                let sub = node.op == OpCode::Sub;
                let (carry, f) = carry_in(r, cx, node.a, node.b, lo, sub)?;
                match carry {
                    // A sum of values zero-extended from one width (the sum with its carry
                    // out) read below the carry is the sum at that width: its low bits.
                    None if zext_sum(cx, x, 4).is_some_and(|m| lo + n <= m && m < w) => {
                        let m = zext_sum(cx, x, 4).unwrap_or(w);
                        let low = narrow(r, cx, st, x, 0, m)?;
                        r.build(cx, |cx| cx.c_extract(low, lo, n))?
                    }
                    None => {
                        st.fin = st.fin.and(f.unchanged());
                        stop(r, cx, st)?
                    }
                    Some(c) => {
                        st.fin = st.fin.and(f);
                        let a = narrow(r, cx, st, node.a, lo, n)?;
                        let b = narrow(r, cx, st, node.b, lo, n)?;
                        let op = if sub { BinOp::Sub } else { BinOp::Add };
                        let s = r.build(cx, |cx| cx.c_bin(op, a, b))?;
                        // `a − b` is `a + ~b + 1`: its own carry in is 1.
                        if c == sub {
                            s
                        } else {
                            let one = BitVec::one(
                                crate::Width::new(n).map_err(|e| Stop::Error(e.into()))?,
                            );
                            let fix = if c { BinOp::Add } else { BinOp::Sub };
                            r.build(cx, |cx| {
                                let one = cx.mk_const(&one)?;
                                cx.c_bin(fix, s, one)
                            })?
                        }
                    }
                }
            }
            // A product's bits from `lo` on are `a · b'` there when an operand's low `lo` bits
            // are zero.
            OpCode::Mul => {
                let (za, fa) = low_zero(r, cx, node.a, lo)?;
                let (zb, fb) = low_zero(r, cx, node.b, lo)?;
                if !(za || zb) {
                    st.fin = st.fin.and(fa.unchanged()).and(fb.unchanged());
                    stop(r, cx, st)?
                } else {
                    // The operand with zero low bits is read from `lo`, the other below.
                    // If both qualify, only the proof for the chosen factor justifies the cut.
                    let take_b = zb && (!za || fb.rel.is_none() || !fa.rel.is_none());
                    let (z, o, proof) = if take_b {
                        (node.b, node.a, fb)
                    } else {
                        (node.a, node.b, fa)
                    };
                    st.fin = st.fin.and(proof);
                    let zz = narrow(r, cx, st, z, lo, n)?;
                    let oo = narrow(r, cx, st, o, 0, n)?;
                    let (a, b) = if take_b { (oo, zz) } else { (zz, oo) };
                    r.build(cx, |cx| cx.c_bin(BinOp::Mul, a, b))?
                }
            }
            OpCode::Neg if lo == 0 => {
                let a = narrow(r, cx, st, node.a, 0, n)?;
                r.build(cx, |cx| cx.c_un(UnOp::Neg, a))?
            }
            OpCode::And | OpCode::Or | OpCode::Xor => {
                let a = narrow(r, cx, st, node.a, lo, n)?;
                let b = narrow(r, cx, st, node.b, lo, n)?;
                let op = node.op.as_bin().unwrap_or(BinOp::And);
                r.build(cx, |cx| cx.c_bin(op, a, b))?
            }
            OpCode::Not => {
                let a = narrow(r, cx, st, node.a, lo, n)?;
                r.build(cx, |cx| cx.c_un(UnOp::Not, a))?
            }
            OpCode::Select => {
                st.arms += 1;
                let t = narrow(r, cx, st, node.b, lo, n)?;
                let f = narrow(r, cx, st, node.c, lo, n)?;
                st.arms -= 1;
                let c = node.a;
                st.stops.push(c);
                r.build(cx, |cx| cx.c_select(c, t, f))?
            }
            OpCode::Shl | OpCode::LShr if cx.const_val(node.b).is_some() => {
                let k = cx
                    .const_val(node.b)
                    .and_then(|k| k.to_u64())
                    .unwrap_or(u64::MAX);
                let (lo64, n64, w64) = (u64::from(lo), u64::from(n), u64::from(w));
                if node.op == OpCode::Shl {
                    if lo64 + n64 <= k {
                        // Every extracted bit is a shifted-in zero.
                        r.build(cx, |cx| cx.mk_const(&BitVec::zero(crate::Width::new(n)?)))?
                    } else if lo64 >= k {
                        narrow(r, cx, st, node.a, (lo64 - k) as u16, n)?
                    } else {
                        // Straddling the shift: the operand's low bits, shifted by what is left
                        // of the shift at the narrow width (not `concat(trunc(x), 0)`, a worse
                        // start for the passes after).
                        let a = narrow(r, cx, st, node.a, 0, n)?;
                        let s = BitVec::wrapping_from_u64(
                            crate::Width::new(n).map_err(|e| Stop::Error(e.into()))?,
                            k - lo64,
                        );
                        r.build(cx, |cx| {
                            let s = cx.mk_const(&s)?;
                            cx.c_bin(BinOp::Shl, a, s)
                        })?
                    }
                } else if lo64 + k >= w64 {
                    r.build(cx, |cx| cx.mk_const(&BitVec::zero(crate::Width::new(n)?)))?
                } else if lo64 + k + n64 <= w64 {
                    narrow(r, cx, st, node.a, (lo64 + k) as u16, n)?
                } else {
                    stop(r, cx, st)?
                }
            }
            OpCode::LShr
                if w.is_power_of_two()
                    && (8..=64).contains(&w)
                    && (matches!(cx.node(node.a).op, OpCode::RotL | OpCode::RotR)
                        || (cx.node(node.a).op == OpCode::Not
                            && matches!(
                                cx.node(cx.node(node.a).a).op,
                                OpCode::RotL | OpCode::RotR
                            ))) =>
            {
                let (kbs, fs) = super::known(r, cx, node.b)?;
                let max_s = kbs.map(|kb| {
                    let full = if w == 64 { u64::MAX } else { (1u64 << w) - 1 };
                    (!kb.known_zero().limbs()[0]) & full
                });
                if let Some(ms) = max_s
                    && u64::from(lo)
                        .saturating_add(ms)
                        .saturating_add(u64::from(n))
                        <= u64::from(w)
                {
                    let (rot_id, inv) = if cx.node(node.a).op == OpCode::Not {
                        (cx.node(node.a).a, true)
                    } else {
                        (node.a, false)
                    };
                    let rot = cx.node(rot_id);
                    let logw = w.trailing_zeros() as u16;
                    let ps = super::shuffle::peel_mod_pow2(cx, node.b, logw);
                    let pr = super::shuffle::peel_mod_pow2(cx, rot.b, logw);
                    let (u_s, u_r) = if cx.wid(ps) == cx.wid(pr) {
                        (ps, pr)
                    } else {
                        (
                            super::shuffle::strip_rot_mask(cx, node.b, w),
                            super::shuffle::strip_rot_mask(cx, rot.b, w),
                        )
                    };
                    let comb_op = if rot.op == OpCode::RotL {
                        BinOp::Sub
                    } else {
                        BinOp::Add
                    };
                    let diff = r.build(cx, |cx| cx.c_bin(comb_op, u_s, u_r))?;
                    let df = super::linear::form_of(r, cx, diff)?;
                    let low_m = crate::facts::known::low_mask(cx.width_of(u_s), u32::from(logw));
                    let (dk, dt) = df.konst_terms();
                    let mut delta_fin = fs;
                    let mut const_off: Option<u16> = dt
                        .iter()
                        .all(|(_, c)| crate::facts::known::bv_and(c, &low_m).is_zero())
                        .then(|| {
                            delta_fin = delta_fin.and(df.fin);
                            crate::facts::known::bv_and(dk, &low_m).limbs()[0] as u16
                        });
                    if const_off.is_none() {
                        r.sample(cx, diff)?;
                        let samp = &r.samples[&diff];
                        let cand = samp[0].limbs()[0] & u64::from(w - 1);
                        if samp
                            .iter()
                            .all(|v| (v.limbs()[0] & u64::from(w - 1)) == cand)
                        {
                            let c_node = r.build(cx, |cx| cx.mk_const_u64(cx.wid(u_s), cand))?;
                            #[cfg_attr(not(feature = "mba"), allow(unused_mut))]
                            let mut proved = super::poly::equal_mod(r, cx, diff, c_node, logw)?;
                            #[cfg(feature = "mba")]
                            if !proved {
                                proved = super::mba::equal_lanes(r, cx, diff, c_node, logw)?;
                            }
                            if proved {
                                const_off = Some(cand as u16);
                            }
                        }
                    }
                    if let Some(off) = const_off {
                        let src_lo = (off + lo) & (w - 1);
                        if src_lo + n <= w {
                            st.fin = st.fin.and(delta_fin);
                            let sl = narrow(r, cx, st, rot.a, src_lo, n)?;
                            if inv {
                                r.build(cx, |cx| cx.c_un(UnOp::Not, sl))?
                            } else {
                                sl
                            }
                        } else {
                            st.fin = st.fin.and(fs.unchanged());
                            stop(r, cx, st)?
                        }
                    } else {
                        st.fin = st.fin.and(fs.unchanged());
                        stop(r, cx, st)?
                    }
                } else {
                    st.fin = st.fin.and(fs.unchanged());
                    stop(r, cx, st)?
                }
            }
            OpCode::Shl if lo == 0 => {
                // Narrowing the value preserves the low bits. Narrowing the count
                // also has to preserve its unsigned value, including overshifts.
                let (bits, f) = super::known(r, cx, node.b)?;
                let high = crate::facts::known::bv_not(&crate::facts::known::low_mask(
                    cx.width_of(x),
                    u32::from(n),
                ));
                if bits.is_some_and(|bits| {
                    crate::facts::known::bv_and(&bits.known_zero(), &high) == high
                }) {
                    st.fin = st.fin.and(f);
                    let a = narrow(r, cx, st, node.a, 0, n)?;
                    let b = narrow(r, cx, st, node.b, 0, n)?;
                    r.build(cx, |cx| cx.c_bin(BinOp::Shl, a, b))?
                } else {
                    st.fin = st.fin.and(f.unchanged());
                    stop(r, cx, st)?
                }
            }
            // An arithmetic shift: the operand's bits from `lo + k`, the sign bit above them.
            OpCode::AShr if cx.const_val(node.b).is_some() => {
                let k = cx
                    .const_val(node.b)
                    .and_then(|k| k.to_u64())
                    .unwrap_or(u64::MAX);
                let (lo64, n64, w64) = (u64::from(lo), u64::from(n), u64::from(w));
                if lo64 + k + n64 <= w64 {
                    narrow(r, cx, st, node.a, (lo64 + k) as u16, n)?
                } else if lo64 + k >= w64 - 1 {
                    let sign = narrow(r, cx, st, node.a, w - 1, 1)?;
                    r.build(cx, |cx| cx.c_sext(sign, n))?
                } else {
                    let from = (lo64 + k) as u16;
                    let p = narrow(r, cx, st, node.a, from, w - from)?;
                    r.build(cx, |cx| cx.c_sext(p, n))?
                }
            }
            // Non-straddling slice of a constant rotation: `rotl(a, r)` places `[w - r, w)` at
            // `[0, r)` and `[0, w - r)` at `[r, w)`.
            OpCode::RotL | OpCode::RotR if cx.const_val(node.b).is_some() && w > 0 => {
                let raw = cx
                    .const_val(node.b)
                    .and_then(|k| k.to_u64())
                    .map(|k| (k % u64::from(w)) as u16);
                if let Some(raw) = raw {
                    let rot_left = if node.op == OpCode::RotL || raw == 0 {
                        raw
                    } else {
                        w - raw
                    };
                    if rot_left == 0 {
                        narrow(r, cx, st, node.a, lo, n)?
                    } else if lo + n <= rot_left {
                        narrow(r, cx, st, node.a, lo + (w - rot_left), n)?
                    } else if lo >= rot_left {
                        narrow(r, cx, st, node.a, lo - rot_left, n)?
                    } else {
                        stop(r, cx, st)?
                    }
                } else {
                    stop(r, cx, st)?
                }
            }
            OpCode::Zext | OpCode::Sext => {
                let wa = cx.wid(node.a);
                if lo + n <= wa {
                    narrow(r, cx, st, node.a, lo, n)?
                } else if node.op == OpCode::Zext && lo >= wa {
                    r.build(cx, |cx| cx.mk_const(&BitVec::zero(crate::Width::new(n)?)))?
                } else {
                    // The extracted bits straddle the operand's top: extend the part that
                    // remains (for a sign extension past the operand, its sign bit).
                    let (plo, pn) = if lo >= wa { (wa - 1, 1) } else { (lo, wa - lo) };
                    let p = narrow(r, cx, st, node.a, plo, pn)?;
                    let sext = node.op == OpCode::Sext;
                    r.build(cx, |cx| {
                        if sext {
                            cx.c_sext(p, n)
                        } else {
                            cx.c_zext(p, n)
                        }
                    })?
                }
            }
            OpCode::Concat => {
                let wl = cx.wid(node.b);
                if lo + n <= wl {
                    narrow(r, cx, st, node.b, lo, n)?
                } else if lo >= wl {
                    narrow(r, cx, st, node.a, lo - wl, n)?
                } else if st.arms > 0 {
                    // In an arm of a `select`, across the seam: the low bits of the upper
                    // part over the high bits of the lower, each re-indexed where it is a
                    // join or a slice itself and left as a slice otherwise (the word the
                    // arm joins is not what the `select`'s reader reads).
                    let part = |r: &mut Runner<'_, '_>,
                                cx: &mut Context,
                                st: &mut Narrow,
                                p: u32,
                                plo: u16,
                                pn: u16|
                     -> Result<u32, Stop> {
                        if matches!(
                            cx.node(p).op,
                            OpCode::Concat | OpCode::Extract | OpCode::Zext | OpCode::Sext
                        ) || cx.const_val(p).is_some()
                        {
                            narrow(r, cx, st, p, plo, pn)
                        } else {
                            st.stops.push(p);
                            r.build(cx, |cx| cx.c_extract(p, plo, pn))
                        }
                    };
                    let hi = part(r, cx, st, node.a, 0, lo + n - wl)?;
                    let low = part(r, cx, st, node.b, lo, wl - lo)?;
                    r.build(cx, |cx| cx.c_concat(hi, low))?
                } else {
                    stop(r, cx, st)?
                }
            }
            OpCode::Bswap if lo.is_multiple_of(8) && n.is_multiple_of(8) => {
                let src_lo = w - lo - n;
                let inner = narrow(r, cx, st, node.a, src_lo, n)?;
                if n == 8 {
                    inner
                } else {
                    r.build(cx, |cx| cx.c_un(UnOp::Bswap, inner))?
                }
            }
            OpCode::BitRev => {
                let src_lo = w - lo - n;
                let inner = narrow(r, cx, st, node.a, src_lo, n)?;
                if n == 1 {
                    inner
                } else {
                    r.build(cx, |cx| cx.c_un(UnOp::BitRev, inner))?
                }
            }
            OpCode::Extract => narrow(r, cx, st, node.a, node.b as u16 + lo, n)?,
            _ => stop(r, cx, st)?,
        }
    };
    st.memo.insert((x, lo, n), v);
    Ok(v)
}

fn count<'x>(r: &'x mut Runner<'_, '_>) -> &'x mut crate::engine::PassCounts {
    r.stats.passes.entry("casts").or_default()
}

/// `extract<lo, n>(x)` pushed into `x` as far as the rules above allow, whatever its size, and
/// what the facts the pushes used relied on: for a caller that commits on its own measure (the
/// invert pass compares truncations at their own width). `None` when the pushes were capped.
pub(super) fn narrowed(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    lo: u16,
    n: u16,
) -> Result<Option<(u32, Fin)>, Stop> {
    Ok(narrowed_from(r, cx, x, lo, n)?.map(|(e, fin, _)| (e, fin)))
}

/// [`narrowed`] as the pass itself writes it where slices are already there: a slice
/// something else reads is used (see [`live_slice`]).
#[cfg(feature = "prove")]
pub(super) fn narrowed_live(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    lo: u16,
    n: u16,
) -> Result<Option<(u32, Fin)>, Stop> {
    let mut st = Narrow {
        memo: IdMap::default(),
        stops: Vec::new(),
        pushes: 0,
        fin: Fin::FINAL,
        own: Some(u32::MAX),
        whole: false,
        arms: 0,
    };
    let e = narrow(r, cx, &mut st, x, lo, n)?;
    Ok((st.pushes <= MAX_PUSHES).then_some((e, st.fin)))
}

/// [`narrowed`], with the nodes where the pushes stopped (the region's atoms, for the commit
/// rule's count).
pub(super) fn narrowed_from(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    lo: u16,
    n: u16,
) -> Result<Option<(u32, Fin, Vec<u32>)>, Stop> {
    pushed(r, cx, x, lo, n, false)
}

/// [`narrowed_from`] for a caller that compares spellings: a slice met whole on the way (the
/// operand of another operation) is pushed into its operand like one asked for, so that
/// `hi(a ^ b) & c` and `(hi(a) ^ hi(b)) & c` are one node.
#[cfg(feature = "prove")]
pub(super) fn spelled(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    lo: u16,
    n: u16,
) -> Result<Option<(u32, Fin, Vec<u32>)>, Stop> {
    pushed(r, cx, x, lo, n, true)
}

/// [`narrowed_from`] (or [`spelled`], with `whole`), asked once in a call: the pushes read
/// the nodes and their facts and nothing of what is live, so an answer that is final is the
/// answer every time.
fn pushed(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    lo: u16,
    n: u16,
    whole: bool,
) -> Result<Option<(u32, Fin, Vec<u32>)>, Stop> {
    if let Some(known) = r.narrows.get(&(x, lo, n, whole)) {
        return Ok(known.clone());
    }
    let mut st = Narrow {
        memo: IdMap::default(),
        stops: Vec::new(),
        pushes: 0,
        fin: Fin::FINAL,
        own: None,
        whole,
        arms: 0,
    };
    let e = narrow(r, cx, &mut st, x, lo, n)?;
    let out = (st.pushes <= MAX_PUSHES).then_some((e, st.fin, st.stops));
    if out.as_ref().is_none_or(|o| o.1.done) {
        r.narrows.insert((x, lo, n, whole), out.clone());
    }
    Ok(out)
}

/// Result of recognizing a select-encoded sign extension (possibly shifted by an additive or XOR
/// constant offset).
enum SelectedSext {
    /// `sext<W>(x)`
    Exact(u32),
    /// `sext<W>(x) + offset` (`offset != 0`)
    Add(u32, BitVec),
    /// `sext<W>(x) ^ mask` (`mask != 0`)
    Xor(u32, BitVec),
}

/// Evaluates a shallow constant-armed `select` (possibly wrapped in constant `Shl`/`Add`/`Sub`/`Mul`
/// or `Extract`) into `(cond, true_val, false_val)` at `id`'s width.
fn const_select_arms(cx: &Context, id: u32, depth: u8) -> Option<(u32, BitVec, BitVec)> {
    if depth == 0 {
        return None;
    }
    let n = cx.node(id);
    match n.op {
        OpCode::Select => Some((n.a, cx.const_val(n.b)?, cx.const_val(n.c)?)),
        OpCode::Sext if cx.wid(n.a) == 1 => {
            let w = cx.width_of(id);
            Some((n.a, BitVec::ones(w), BitVec::zero(w)))
        }
        OpCode::Zext if cx.wid(n.a) == 1 => {
            let w = cx.width_of(id);
            Some((n.a, BitVec::one(w), BitVec::zero(w)))
        }
        OpCode::Shl => {
            let sh = cx.const_val(n.b)?;
            let (c, kt, kf) = const_select_arms(cx, n.a, depth - 1)?;
            Some((
                c,
                BitVec::bin_unchecked(BinOp::Shl, &kt, &sh),
                BitVec::bin_unchecked(BinOp::Shl, &kf, &sh),
            ))
        }
        OpCode::Add => {
            let (inner, k) = match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => (n.a, k),
                (Some(k), None) => (n.b, k),
                _ => return None,
            };
            let (c, kt, kf) = const_select_arms(cx, inner, depth - 1)?;
            Some((
                c,
                BitVec::bin_unchecked(BinOp::Add, &kt, &k),
                BitVec::bin_unchecked(BinOp::Add, &kf, &k),
            ))
        }
        OpCode::Sub => {
            if let Some(k) = cx.const_val(n.b) {
                let (c, kt, kf) = const_select_arms(cx, n.a, depth - 1)?;
                Some((
                    c,
                    BitVec::bin_unchecked(BinOp::Sub, &kt, &k),
                    BitVec::bin_unchecked(BinOp::Sub, &kf, &k),
                ))
            } else if let Some(k) = cx.const_val(n.a) {
                let (c, kt, kf) = const_select_arms(cx, n.b, depth - 1)?;
                Some((
                    c,
                    BitVec::bin_unchecked(BinOp::Sub, &k, &kt),
                    BitVec::bin_unchecked(BinOp::Sub, &k, &kf),
                ))
            } else {
                None
            }
        }
        OpCode::Mul => {
            let (inner, k) = match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => (n.a, k),
                (Some(k), None) => (n.b, k),
                _ => return None,
            };
            let (c, kt, kf) = const_select_arms(cx, inner, depth - 1)?;
            Some((
                c,
                BitVec::bin_unchecked(BinOp::Mul, &kt, &k),
                BitVec::bin_unchecked(BinOp::Mul, &kf, &k),
            ))
        }
        OpCode::Extract => {
            let (c, kt, kf) = const_select_arms(cx, n.a, depth - 1)?;
            let w = cx.width_of(id);
            Some((
                c,
                kt.extract(n.b as u16, w).ok()?,
                kf.extract(n.b as u16, w).ok()?,
            ))
        }
        _ => None,
    }
}

/// Recognizes `zext<W>(x:k) {| or ^} select(sign(x), K_neg, K_pos)` (including shallow
/// constant shifts/offsets on the select):
/// - `K_pos == 0 && K_neg == high_mask`: `sext<W>(x)`
/// - `K_neg == K_pos ^ high_mask` (with `K_pos & low_mask == 0` for `Or`; unrestricted for `Xor`):
///   `sext<W>(x) ^ K_pos`
/// - `K_neg == K_pos + high_mask` (`K_pos - 2^k`) with `K_pos & low_mask == 0`:
///   `sext<W>(x) + K_pos`
fn selected_sext(cx: &Context, n: u32) -> Option<SelectedSext> {
    let node = cx.node(n);
    if !matches!(node.op, OpCode::Or | OpCode::Xor) {
        return None;
    }
    let is_or = node.op == OpCode::Or;
    let (zext_id, x, sel_id) = match (cx.node(node.a).op, cx.node(node.b).op) {
        (OpCode::Zext, _) => (node.a, cx.node(node.a).a, node.b),
        (_, OpCode::Zext) => (node.b, cx.node(node.b).a, node.a),
        _ => return None,
    };
    let k = cx.wid(x);
    let w = node.width;
    if k == 0 || k >= w {
        return None;
    }
    let (cond, kt, kf) = const_select_arms(cx, sel_id, 3)?;
    let (sign_word, sign_bit) = {
        let xn = cx.node(x);
        if xn.op == OpCode::Extract {
            (xn.a, xn.b as u16 + k - 1)
        } else {
            (x, k - 1)
        }
    };
    let (word, bit, negative) = crate::expr::field::bit_literal(cx, cond);
    let matches_sign = (word == sign_word && bit == sign_bit) || (word == zext_id && bit == k - 1);
    if !matches_sign {
        return None;
    }
    let (k_neg, k_pos) = if negative { (kt, kf) } else { (kf, kt) };
    let w_ty = cx.width_of(n);
    let hi_mask = crate::facts::known::high_mask(w_ty, u32::from(w - k));
    let lo_mask = crate::facts::known::low_mask(w_ty, u32::from(k));
    if k_pos.is_zero() && k_neg == hi_mask {
        return Some(SelectedSext::Exact(x));
    }
    let lo_clear = crate::facts::known::bv_and(&k_pos, &lo_mask).is_zero();
    if crate::facts::known::bv_xor(&k_neg, &k_pos) == hi_mask && (!is_or || lo_clear) {
        return Some(SelectedSext::Xor(x, k_pos));
    }
    if lo_clear && BitVec::bin_unchecked(BinOp::Sub, &k_neg, &k_pos) == hi_mask {
        return Some(SelectedSext::Add(x, k_pos));
    }
    None
}

/// The width `k` and operand `x` when `n` sign-extends the low `k` bits of `x` spelled with
/// shifts or arithmetic:
/// - `(x << c) >>s c` (`k = W − c`)
/// - `(t ^ 2^(k−1)) − 2^(k−1)` (builder's `+ −2^(k−1)` or `− 2^(k−1)`)
/// - `(t − 2^(k−1)) ^ (−2^(k−1))`
///
/// where `t` is `x & (2^k − 1)` or `zext<W>(y:k)`.
fn sext_idiom(cx: &Context, n: u32) -> Option<(u16, u32)> {
    let node = cx.node(n);
    let w = node.width;
    let w_ty = cx.width_of(n);
    let low_k_src = |t_id: u32, kk: u16| -> Option<(u16, u32)> {
        let t = cx.node(t_id);
        match t.op {
            OpCode::And => {
                let mask = crate::facts::known::low_mask(w_ty, u32::from(kk));
                if cx.const_val(t.b) == Some(mask) {
                    Some((kk, t.a))
                } else if cx.const_val(t.a) == Some(mask) {
                    Some((kk, t.b))
                } else {
                    None
                }
            }
            OpCode::Zext if cx.wid(t.a) == kk => {
                let e = cx.node(t.a);
                if e.op == OpCode::Extract && e.b == 0 && e.width == kk {
                    Some((kk, e.a))
                } else {
                    Some((kk, t.a))
                }
            }
            _ => None,
        }
    };
    match node.op {
        OpCode::AShr => {
            let c = cx.const_val(node.b)?.to_u64()?;
            let inner = cx.node(node.a);
            (inner.op == OpCode::Shl
                && cx.const_val(inner.b).and_then(|v| v.to_u64()) == Some(c)
                && c >= 1
                && c < u64::from(w))
            .then_some((w - c as u16, inner.a))
        }
        OpCode::Add | OpCode::Sub => {
            // With `h = 2^(k−1)`:
            // - `(t ^ h) − h` where `t` is the low `k` bits of `x`
            // - `((x ± c) & (2^k − 1)) − h` where `(c & (2^k − 1)) == h` (also `(x ^ c) & (2^k − 1)`)
            let (lhs_id, h_bv) = if node.op == OpCode::Add {
                match (cx.const_val(node.a), cx.const_val(node.b)) {
                    (None, Some(k)) => (node.a, BitVec::un_unchecked(UnOp::Neg, &k)),
                    (Some(k), None) => (node.b, BitVec::un_unchecked(UnOp::Neg, &k)),
                    _ => return None,
                }
            } else {
                (node.a, cx.const_val(node.b)?)
            };
            if crate::facts::known::count_ones(&h_bv) != 1 {
                return None;
            }
            let kk = crate::facts::known::trailing_zeros(&h_bv) as u16 + 1;
            if kk >= w {
                return None;
            }
            let lhs = cx.node(lhs_id);
            if lhs.op == OpCode::Xor {
                let t_id = if cx.const_val(lhs.b) == Some(h_bv) {
                    lhs.a
                } else if cx.const_val(lhs.a) == Some(h_bv) {
                    lhs.b
                } else {
                    return None;
                };
                return low_k_src(t_id, kk);
            }
            if lhs.op == OpCode::And {
                let mask = crate::facts::known::low_mask(w_ty, u32::from(kk));
                let inner_id = if cx.const_val(lhs.b) == Some(mask) {
                    lhs.a
                } else if cx.const_val(lhs.a) == Some(mask) {
                    lhs.b
                } else {
                    return None;
                };
                let inner = cx.node(inner_id);
                let (src, c_bv) = match inner.op {
                    OpCode::Add | OpCode::Xor => {
                        match (cx.const_val(inner.a), cx.const_val(inner.b)) {
                            (None, Some(c)) => (inner.a, c),
                            (Some(c), None) => (inner.b, c),
                            _ => return None,
                        }
                    }
                    OpCode::Sub => (inner.a, cx.const_val(inner.b)?),
                    _ => return None,
                };
                if crate::facts::known::bv_and(&c_bv, &mask) != h_bv {
                    return None;
                }
                return low_k_src(src, kk).or(Some((kk, src)));
            }
            None
        }
        OpCode::Xor => {
            // `(t − h) ^ (−h)` (also `(t + (−h)) ^ (−h)`) with `h = 2^(k−1)`.
            let (inner_id, neg_h) = match (cx.const_val(node.a), cx.const_val(node.b)) {
                (None, Some(k)) => (node.a, k),
                (Some(k), None) => (node.b, k),
                _ => return None,
            };
            let h_bv = BitVec::un_unchecked(UnOp::Neg, &neg_h);
            if crate::facts::known::count_ones(&h_bv) != 1 {
                return None;
            }
            let kk = crate::facts::known::trailing_zeros(&h_bv) as u16 + 1;
            if kk >= w {
                return None;
            }
            let inner = cx.node(inner_id);
            let t_id = match inner.op {
                OpCode::Add if cx.const_val(inner.b) == Some(neg_h) => inner.a,
                OpCode::Add if cx.const_val(inner.a) == Some(neg_h) => inner.b,
                OpCode::Sub if cx.const_val(inner.b) == Some(h_bv) => inner.a,
                _ => return None,
            };
            low_k_src(t_id, kk)
        }
        _ => None,
    }
}

/// The casts pass at `n`.
/// `concat(h, l)` where one half is a slice of a bitwise `x` and the other is the neighbouring
/// slice of `x` pushed into it (`concat(hi(a) | hi(b), lo(a | b))`): the one slice of `x` that
/// covers both.
fn rejoined(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let (h, l) = (node.a, node.b);
    let (hw, lw) = (cx.wid(h), cx.wid(l));
    // The slice kept whole, and where the other half lies in its operand.
    let sliced = |cx: &Context, i: u32| {
        let s = cx.node(i);
        (s.op == OpCode::Extract).then_some((s.a, s.b as u16))
    };
    let bitwise = |cx: &Context, x: u32, other: u32| {
        let nx = cx.node(x);
        let op = nx.op;
        let oop = cx.node(other).op;
        (matches!(
            op,
            OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not | OpCode::Select
        ) && oop == op)
            || (matches!(op, OpCode::RotL | OpCode::RotR)
                && cx.is_const(nx.b)
                && matches!(
                    oop,
                    OpCode::And
                        | OpCode::Or
                        | OpCode::Xor
                        | OpCode::Not
                        | OpCode::Extract
                        | OpCode::Const
                ))
    };
    if let Some((x, lo, at, len, other)) = match (sliced(cx, l), sliced(cx, h)) {
        (Some((x, lo)), _)
            if bitwise(cx, x, h)
                && u32::from(lo) + u32::from(lw) + u32::from(hw) <= u32::from(cx.wid(x)) =>
        {
            Some((x, lo, lo + lw, hw, h))
        }
        (_, Some((x, lo))) if bitwise(cx, x, l) && lo >= lw => Some((x, lo - lw, lo - lw, lw, l)),
        _ => None,
    } {
        let before = cx.len() as u32;
        let Some((e, fin, _)) = narrowed_from(r, cx, x, at, len)? else {
            super::discard(r, cx, before);
            return Ok(Step::Normal(Fin::FINAL));
        };
        if e == other {
            let e = r.build(cx, |cx| cx.c_extract(x, lo, hw + lw))?;
            match finish(r, cx, PassKind::Casts, n, e, before, &[x], fin)? {
                Step::Normal(_) => {}
                done => return Ok(done),
            }
        } else {
            super::discard(r, cx, before);
        }
    }
    match sliced_word(r, cx, n)? {
        Step::Normal(_) => {}
        done => return Ok(done),
    }
    let mut declined = Fin::FINAL;
    // Single-source partial rotation wrap:
    // `concat(extract<0, hw>(s), extract<W - lw, lw>(s))` -> `extract<0, lw + hw>(rotl(s, lw))`
    // when `W = wid(s)` is a power of two (`16..=64`) and `lw + hw <= W`.
    if let (Some((sh, 0)), Some((sl, lo_l))) = (sliced(cx, h), sliced(cx, l))
        && sh == sl
    {
        let sw = cx.wid(sh);
        if sw.is_power_of_two()
            && (16..=64).contains(&sw)
            && lo_l.checked_add(lw) == Some(sw)
            && lw + hw <= sw
        {
            let before = cx.len() as u32;
            let w_ty = crate::Width::new(sw).map_err(|e| Stop::Error(e.into()))?;
            let e = r.build(cx, |cx| {
                let rc = cx.mk_const(&BitVec::wrapping_from_u64(w_ty, u64::from(lw)))?;
                let rot = cx.c_bin(BinOp::RotL, sh, rc)?;
                cx.c_extract(rot, 0, lw + hw)
            })?;
            match super::finish_with(
                r,
                cx,
                PassKind::Casts,
                n,
                e,
                before,
                &[sh],
                Fin::FINAL,
                true,
            )? {
                Step::Normal(f) => declined = declined.and(f),
                done => return Ok(done),
            }
        }
    }
    // Dual bitwise slice coalescing:
    // - `concat(extract<lo+lw, hw>(a) op extract<lo+lw, hw>(b), extract<lo, lw>(a) op extract<lo, lw>(b))`
    //   -> `extract<lo, lw+hw>(a) op extract<lo, lw+hw>(b)` (contiguous slices)
    // - `concat(extract<0, hw>(a) op extract<0, hw>(b), extract<W-lw, lw>(a) op extract<W-lw, lw>(b))`
    //   -> `extract<0, lw+hw>(rotl(trunc<W>(a) op trunc<W>(b), lw))` (nibble/byte-assembled rotation)
    let (nh, nl) = (cx.node(h), cx.node(l));
    if nh.op != nl.op {
        return Ok(Step::Normal(declined));
    }
    #[derive(Clone, Copy)]
    enum Joined {
        Slice {
            src: u32,
            lo: u16,
            len: u16,
        },
        Const {
            hi: u32,
            lo: u32,
        },
        Rot {
            src: u32,
            w: u16,
            rot: u16,
            len: u16,
        },
    }
    let slice_of = |cx: &Context, id: u32| -> (u32, u16, u16) {
        let nd = cx.node(id);
        if nd.op == OpCode::Extract {
            (nd.a, nd.b as u16, nd.width)
        } else {
            (id, 0, nd.width)
        }
    };
    let join_pair = |cx: &Context, hp: u32, lp: u32| -> Option<Joined> {
        if cx.is_const(hp) && cx.is_const(lp) {
            return Some(Joined::Const { hi: hp, lo: lp });
        }
        let (sa, loa, la) = slice_of(cx, hp);
        let (sb, lob, lb) = slice_of(cx, lp);
        if sa == sb {
            if u32::from(lob) + u32::from(lb) == u32::from(loa) {
                return Some(Joined::Slice {
                    src: sa,
                    lo: lob,
                    len: lb + la,
                });
            }
            let end = lob.checked_add(lb)?;
            if loa == 0
                && end.is_power_of_two()
                && (16..=64).contains(&end)
                && end <= cx.wid(sa)
                && lb + la <= end
            {
                return Some(Joined::Rot {
                    src: sa,
                    w: end,
                    rot: lb,
                    len: lb + la,
                });
            }
        }
        None
    };
    if nh.op == OpCode::Not
        && let Some(Joined::Slice { src, lo, len }) = join_pair(cx, nh.a, nl.a)
    {
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| {
            let sl = cx.c_extract(src, lo, len)?;
            cx.c_un(UnOp::Not, sl)
        })?;
        return finish(r, cx, PassKind::Casts, n, e, before, &[src], Fin::FINAL);
    }
    if matches!(nh.op, OpCode::And | OpCode::Or | OpCode::Xor) {
        let op = nh.op.as_bin().unwrap();
        let pairings = [(nh.a, nl.a, nh.b, nl.b), (nh.a, nl.b, nh.b, nl.a)];
        for (ha, la, hb, lb) in pairings {
            let (Some(ja), Some(jb)) = (join_pair(cx, ha, la), join_pair(cx, hb, lb)) else {
                continue;
            };
            match (ja, jb) {
                (
                    Joined::Rot {
                        src: sa,
                        w: wa,
                        rot: ra,
                        len: lena,
                    },
                    Joined::Rot {
                        src: sb,
                        w: wb,
                        rot: rb,
                        len: lenb,
                    },
                ) if wa == wb && ra == rb && lena == lenb => {
                    let before = cx.len() as u32;
                    let w_ty = crate::Width::new(wa).map_err(|e| Stop::Error(e.into()))?;
                    let e = r.build(cx, |cx| {
                        let a_w = cx.c_extract(sa, 0, wa)?;
                        let b_w = cx.c_extract(sb, 0, wa)?;
                        let mixed = cx.c_bin(op, a_w, b_w)?;
                        let rc = cx.mk_const(&BitVec::wrapping_from_u64(w_ty, u64::from(ra)))?;
                        let rot = cx.c_bin(BinOp::RotL, mixed, rc)?;
                        cx.c_extract(rot, 0, lena)
                    })?;
                    let mut stops = vec![sa, sb];
                    stops.sort_unstable();
                    stops.dedup();
                    match finish(r, cx, PassKind::Casts, n, e, before, &stops, Fin::FINAL)? {
                        Step::Normal(f) => declined = declined.and(f),
                        done => return Ok(done),
                    }
                }
                (
                    Joined::Slice { .. } | Joined::Const { .. },
                    Joined::Slice { .. } | Joined::Const { .. },
                ) if matches!(ja, Joined::Slice { .. }) || matches!(jb, Joined::Slice { .. }) => {
                    let before = cx.len() as u32;
                    let mut stops = Vec::with_capacity(2);
                    let mut build_side = |r: &mut Runner<'_, '_>,
                                          cx: &mut Context,
                                          j: Joined|
                     -> Result<u32, Stop> {
                        match j {
                            Joined::Slice { src, lo, len } => {
                                stops.push(src);
                                r.build(cx, |cx| cx.c_extract(src, lo, len))
                            }
                            Joined::Const { hi, lo } => r.build(cx, |cx| cx.c_concat(hi, lo)),
                            Joined::Rot { .. } => unreachable!(),
                        }
                    };
                    let ea = build_side(r, cx, ja)?;
                    let eb = build_side(r, cx, jb)?;
                    let e = r.build(cx, |cx| cx.c_bin(op, ea, eb))?;
                    stops.sort_unstable();
                    stops.dedup();
                    match finish(r, cx, PassKind::Casts, n, e, before, &stops, Fin::FINAL)? {
                        Step::Normal(f) => declined = declined.and(f),
                        done => return Ok(done),
                    }
                }
                _ => {}
            }
        }
    }
    Ok(Step::Normal(declined))
}

/// `concat(a, b) op concat(c, d)` for a bitwise `op` and halves split at the same bit, as
/// `concat(a op c, b op d)`: as many nodes, and a slice within one half (the limbs of a
/// 128-bit `concat(x >>u 27, y >>u 27) ^ concat(x, y)` read as two words) is then that half's
/// operation, so the joined value dies with its last reader. Nothing joins the halves' operations
/// back, so a tie commits.
fn split_concats(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let (p, q) = (cx.node(node.a), cx.node(node.b));
    if p.op != OpCode::Concat || q.op != OpCode::Concat || cx.wid(p.b) != cx.wid(q.b) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let op = match node.op {
        OpCode::And => BinOp::And,
        OpCode::Or => BinOp::Or,
        _ => BinOp::Xor,
    };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let hi = cx.c_bin(op, p.a, q.a)?;
        let lo = cx.c_bin(op, p.b, q.b)?;
        cx.c_concat(hi, lo)
    })?;
    super::finish_with(
        r,
        cx,
        PassKind::Casts,
        n,
        e,
        before,
        &[p.a, p.b, q.a, q.b],
        Fin::FINAL,
        true,
    )
}

/// The most bitwise operations of a low half [`sliced_word`] reads as one word's.
const MAX_SLICED_OPS: usize = 8;

/// The word whose low `lw` bits the bitwise `l` reads slice by slice, and how many of its
/// low bits may be set: each leaf `extract<o, lw>(s)` (all `s` of one width `ws`, the word's)
/// becomes `s >>u o` (its low `ws - o` bits), and each operation (`& | ^ ~`) is done at the
/// word's width, so the word's truncation to `lw` bits is `l` again. `None` where `l` is
/// anything else, or more than [`MAX_SLICED_OPS`] operations.
fn slice_word(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    l: u32,
    ws: &mut u16,
    ops: &mut usize,
    leaves: &mut Vec<u32>,
) -> Result<Option<(u32, u16)>, Stop> {
    let node = cx.node(l);
    match node.op {
        OpCode::Extract => {
            let s = node.a;
            if *ws == 0 {
                *ws = cx.wid(s);
            }
            if cx.wid(s) != *ws {
                return Ok(None);
            }
            leaves.push(s);
            if node.b == 0 {
                return Ok(Some((s, *ws)));
            }
            let o = node.b;
            let w = cx.width_of(s);
            let e = r.build(cx, |cx| {
                let k = cx.mk_const(&BitVec::wrapping_from_u64(w, u64::from(o)))?;
                cx.c_bin(BinOp::LShr, s, k)
            })?;
            Ok(Some((e, *ws - o as u16)))
        }
        OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not => {
            *ops += 1;
            if *ops > MAX_SLICED_OPS {
                return Ok(None);
            }
            let Some((a, sa)) = slice_word(r, cx, node.a, ws, ops, leaves)? else {
                return Ok(None);
            };
            if node.op == OpCode::Not {
                return Ok(Some((r.build(cx, |cx| cx.c_un(UnOp::Not, a))?, *ws)));
            }
            let Some((b, sb)) = slice_word(r, cx, node.b, ws, ops, leaves)? else {
                return Ok(None);
            };
            let (op, sig) = match node.op {
                OpCode::And => (BinOp::And, sa.min(sb)),
                OpCode::Or => (BinOp::Or, sa.max(sb)),
                _ => (BinOp::Xor, sa.max(sb)),
            };
            Ok(Some((r.build(cx, |cx| cx.c_bin(op, a, b))?, sig)))
        }
        _ => Ok(None),
    }
}

/// The bits `m` of `x` a 1-bit test `(x & m) == m` (all of them set) reads. (Its `!= 0`
/// counterpart, the `|` of the bits, never covers a word [`sliced_word`] takes: of one `x`
/// the bit above such a word is always `x`'s top bit alone, a sign test.)
fn mask_test(cx: &Context, h: u32) -> Option<(u32, BitVec)> {
    let node = cx.node(h);
    if node.op != OpCode::Eq {
        return None;
    }
    let (masked, k) = match (cx.const_val(node.a), cx.const_val(node.b)) {
        (None, Some(k)) => (node.a, k),
        (Some(k), None) => (node.b, k),
        _ => return None,
    };
    let (x, m) = masked_word(cx, masked, OpCode::And)?;
    (k == m && !m.is_zero()).then_some((x, m))
}

/// Whether the 1-bit `g` is the `&` of exactly the bits `m` of `x`, each read as
/// `extract<i, 1>(x)`.
fn joins_bits(cx: &Context, g: u32, x: u32, m: &BitVec) -> bool {
    let want = m.limbs();
    let mut seen = vec![0u64; want.len()];
    let mut stack = vec![g];
    let mut count = 0;
    while let Some(i) = stack.pop() {
        count += 1;
        if count > 2 * usize::from(m.width().bits()) {
            return false;
        }
        let node = cx.node(i);
        if node.op == OpCode::And {
            stack.extend([node.a, node.b]);
            continue;
        }
        if node.op != OpCode::Extract || node.a != x || node.width != 1 {
            return false;
        }
        let (limb, bit) = (node.b as usize / 64, 1u64 << (node.b % 64));
        if want[limb] & bit == 0 || seen[limb] & bit != 0 {
            return false;
        }
        seen[limb] |= bit;
    }
    seen == want
}

/// `concat(h, l)` where the low half `l` is a bitwise operation over slices of words of one
/// width (`trunc<36>(x) & extract<27, 36>(x)`), read slice by slice: `l` is the truncation of
/// the word that operation computes over the words shifted down by the slices' offsets
/// (`x & (x >>u 27)`, see [`slice_word`]). Where `h` is that word's next bits (pushed into
/// it the same way, or, a single bit, as the test of a mask's bits that the bit is the `&`
/// of: `(x & 1<<63 | 1<<36) == 1<<63 | 1<<36` is bit 36 of `x & (x >>u 27)`), and those
/// are all the bits the word may set, the whole `concat` is the word's low slice (the word
/// itself once zero-extended), and the bitwise passes see the word.
fn sliced_word(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let (h, l) = (node.a, node.b);
    let (hw, lw) = (cx.wid(h), cx.wid(l));
    if !matches!(
        cx.node(l).op,
        OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not
    ) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let before = cx.len() as u32;
    let (mut ws, mut ops) = (0u16, 0usize);
    let mut leaves = Vec::new();
    let word = slice_word(r, cx, l, &mut ws, &mut ops, &mut leaves)?;
    // The `concat` must be every bit the word may set (it is then the word, where something
    // zero-extends it); a slice of a word with more is a slice of another reading (the nibbles
    // of a 32-bit rotation of a 64-bit value's low word are no slice of its 64-bit shifts).
    let Some((word, _)) = word.filter(|&(_, sig)| sig <= hw + lw && hw + lw <= ws) else {
        super::discard(r, cx, before);
        return Ok(Step::Normal(Fin::FINAL));
    };
    r.meter
        .charge(Counter::PassWork, ops as u64 + leaves.len() as u64)?;
    let Some((g, fin, _)) = narrowed_from(r, cx, word, lw, hw)? else {
        super::discard(r, cx, before);
        return Ok(Step::Normal(Fin::FINAL));
    };
    let same =
        g == h || (hw == 1 && mask_test(cx, h).is_some_and(|(x, m)| joins_bits(cx, g, x, &m)));
    if !same {
        super::discard(r, cx, before);
        return Ok(Step::Normal(Fin::FINAL));
    }
    let e = if hw + lw == ws {
        word
    } else {
        r.build(cx, |cx| cx.c_extract(word, 0, hw + lw))?
    };
    super::discard_but(r, cx, before, e);
    leaves.sort_unstable();
    leaves.dedup();
    finish(r, cx, PassKind::Casts, n, e, before, &leaves, fin)
}

/// The most operations of a `select`'s arms read as the same.
const MAX_HOIST: usize = 32;

/// The most `select`s one hoist builds.
const MAX_BASES: usize = 2;

/// How a pair of nodes, one of each arm of a `select`, is read.
#[derive(Clone, Copy)]
enum Paired {
    /// One operation on both sides, over the pairs of its operands.
    Node,
    /// A zero extension of the pair of these: one side masks the low `k` bits of a wider value,
    /// the other zero-extends a `k`-bit value (one value written two ways).
    Zext(u32, u32),
    /// Two values with nothing in common: the `select` is of them.
    Leaf,
    /// The same slice of the two values of a `select` that exists and something live reads:
    /// that `select`, and where the slice starts.
    Slice(u32, u16),
}

/// The two arms of a `select` read side by side (see [`hoisted`]).
struct Hoist {
    /// The `select` and its condition.
    n: u32,
    c: u32,
    /// Whether a pair whose `select` exists and something live reads is taken as it is.
    live: bool,
    seen: IdMap<(u32, u32), Paired>,
    /// The pairs with nothing in common, in the order met.
    leaves: Vec<(u32, u32)>,
    /// The `select`s found that pairs are slices of.
    found: Vec<u32>,
    /// Operations read as the same.
    ops: usize,
}

/// Whether a pair of nodes of `op` may be one operation over their operands' pairs: an integer
/// operation, whose value is a function of its operands alone.
fn pairable(op: OpCode) -> bool {
    op.as_un().is_some()
        || op.as_bin().is_some()
        || op.as_cmp().is_some()
        || matches!(
            op,
            OpCode::Zext | OpCode::Sext | OpCode::Extract | OpCode::Concat | OpCode::Select
        )
}

/// The low `k` bits of `x` when `i` is `x & (2^k − 1)`, `k` below its width.
fn low_mask_of(cx: &Context, i: u32) -> Option<(u32, u16)> {
    let p = cx.node(i);
    if p.op != OpCode::And || p.width > 64 {
        return None;
    }
    let (x, k) = match (cx.const_val(p.a), cx.const_val(p.b)) {
        (None, Some(k)) => (p.a, k.limbs()[0]),
        (Some(k), None) => (p.b, k.limbs()[0]),
        _ => return None,
    };
    let bits = k.trailing_ones() as u16;
    (bits > 0 && bits < p.width && k >> bits == 0).then_some((x, bits))
}

impl Hoist {
    /// Reads `a` and `b` (of one width) side by side.
    fn pair(
        &mut self,
        r: &mut Runner<'_, '_>,
        cx: &mut Context,
        a: u32,
        b: u32,
    ) -> Result<(), Stop> {
        if a == b || self.seen.contains_key(&(a, b)) {
            return Ok(());
        }
        r.meter.charge(Counter::PassWork, 1)?;
        if let Some((s, o)) = self.wider(r, cx, a, b)? {
            self.seen.insert((a, b), Paired::Slice(s, o));
            self.found.push(s);
            self.ops += 1;
            return Ok(());
        }
        let (na, nb) = (cx.node(a), cx.node(b));
        let (ka, kb) = ([na.a, na.b, na.c], [nb.a, nb.b, nb.c]);
        let arity = na.op.arity();
        // One operation with the same parameters, over operands of the same widths.
        let same = na.op == nb.op
            && pairable(na.op)
            && na.width == nb.width
            && (0..3).all(|s| {
                if s < arity {
                    cx.wid(ka[s]) == cx.wid(kb[s])
                } else {
                    ka[s] == kb[s]
                }
            });
        if self.ops < MAX_HOIST && !(self.live && self.exists(r, cx, a, b)?) {
            if same {
                self.seen.insert((a, b), Paired::Node);
                self.ops += 1;
                for s in 0..arity {
                    self.pair(r, cx, ka[s], kb[s])?;
                }
                return Ok(());
            }
            let mixed = match (na.op, nb.op) {
                (OpCode::And, OpCode::Zext) => low_mask_of(cx, a)
                    .filter(|&(_, k)| k == cx.wid(nb.a))
                    .map(|(x, k)| (Some(x), None, k)),
                (OpCode::Zext, OpCode::And) => low_mask_of(cx, b)
                    .filter(|&(_, k)| k == cx.wid(na.a))
                    .map(|(y, k)| (None, Some(y), k)),
                _ => None,
            };
            if let Some((x, y, k)) = mixed {
                let a2 = match x {
                    Some(x) => r.build(cx, |cx| cx.c_extract(x, 0, k))?,
                    None => na.a,
                };
                let b2 = match y {
                    Some(y) => r.build(cx, |cx| cx.c_extract(y, 0, k))?,
                    None => nb.a,
                };
                self.seen.insert((a, b), Paired::Zext(a2, b2));
                self.ops += 1;
                return self.pair(r, cx, a2, b2);
            }
        }
        self.seen.insert((a, b), Paired::Leaf);
        self.leaves.push((a, b));
        Ok(())
    }

    /// Whether `select(c, a, b)` exists and something live reads it.
    fn exists(&self, r: &mut Runner<'_, '_>, cx: &Context, a: u32, b: u32) -> Result<bool, Stop> {
        let word = crate::expr::Node::new(OpCode::Select, cx.wid(a), self.c, a, b);
        let Some(s) = cx.find(&word).filter(|&s| s != self.n) else {
            return Ok(false);
        };
        super::refresh_uses(r, cx)?;
        Ok(r.life.live.uses(s).is_some_and(|u| u > 0))
    }

    /// A `select` on the condition that exists, that something live reads, and whose two
    /// values `a` and `b` are the same slice of, with where the slice starts: the values are
    /// looked for at the byte, 16-, 32- and 64-bit boundaries around `a` (a limb read out of
    /// a register whose half is selected whole elsewhere).
    fn wider(
        &self,
        r: &mut Runner<'_, '_>,
        cx: &Context,
        a: u32,
        b: u32,
    ) -> Result<Option<(u32, u16)>, Stop> {
        let (na, nb) = (cx.node(a), cx.node(b));
        if na.op != OpCode::Extract || nb.op != OpCode::Extract {
            return Ok(None);
        }
        let (x, i, len) = (na.a, na.b as u16, na.width);
        let (y, j) = (nb.a, nb.b as u16);
        // The slice `[lo, lo + w)` of `v`, where it is a node.
        let slice = |v: u32, lo: u16, w: u16| {
            if lo == 0 && w == cx.wid(v) {
                Some(v)
            } else {
                cx.find(&crate::expr::Node::new(
                    OpCode::Extract,
                    w,
                    v,
                    u32::from(lo),
                    0,
                ))
            }
        };
        for w in [8u16, 16, 32, 64] {
            let (lp, o) = (i - i % w, i % w);
            if w <= len || o + len > w || j < o {
                continue;
            }
            let lq = j - o;
            if u32::from(lp) + u32::from(w) > u32::from(cx.wid(x))
                || u32::from(lq) + u32::from(w) > u32::from(cx.wid(y))
            {
                continue;
            }
            let (Some(p), Some(q)) = (slice(x, lp, w), slice(y, lq, w)) else {
                continue;
            };
            let word = crate::expr::Node::new(OpCode::Select, w, self.c, p, q);
            if let Some(s) = cx.find(&word).filter(|&s| s != self.n) {
                super::refresh_uses(r, cx)?;
                if r.life.live.uses(s).is_some_and(|u| u > 0) {
                    return Ok(Some((s, o)));
                }
            }
        }
        Ok(None)
    }

    /// The pair `(a, b)` over the `select`s of the leaves (`of`).
    fn build(
        &self,
        r: &mut Runner<'_, '_>,
        cx: &mut Context,
        of: &IdMap<(u32, u32), u32>,
        memo: &mut IdMap<(u32, u32), u32>,
        a: u32,
        b: u32,
    ) -> Result<u32, Stop> {
        if a == b {
            return Ok(a);
        }
        if let Some(&v) = memo.get(&(a, b)) {
            return Ok(v);
        }
        let v = match self.seen[&(a, b)] {
            Paired::Leaf => of[&(a, b)],
            Paired::Slice(s, o) => {
                let len = cx.wid(a);
                r.build(cx, |cx| cx.c_extract(s, o, len))?
            }
            Paired::Zext(a2, b2) => {
                let w = cx.wid(a);
                let low = self.build(r, cx, of, memo, a2, b2)?;
                r.build(cx, |cx| cx.c_zext(low, w))?
            }
            Paired::Node => {
                let (na, nb) = (cx.node(a), cx.node(b));
                let (mut kids, kb) = ([na.a, na.b, na.c], [nb.a, nb.b, nb.c]);
                for s in 0..na.op.arity() {
                    kids[s] = self.build(r, cx, of, memo, kids[s], kb[s])?;
                }
                r.build(cx, |cx| cx.rebuild(a, kids))?
            }
        };
        memo.insert((a, b), v);
        Ok(v)
    }
}

/// Factor just the outer projection of a total, nonopaque call. The opcode encodes
/// arity and output, while the registry slot identifies the operation. Matching all
/// fixed operands and the varying width preserves the entire input signature.
fn hoist_ext(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let (c, a, b) = (node.a, node.b, node.c);
    let (na, nb) = (cx.node(a), cx.node(b));
    if na.op != nb.op || na.aux != nb.aux || na.width != nb.width || cx.is_opaque_call(a) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    r.meter.charge(Counter::PassWork, 1)?;
    let arity = na.op.arity();
    let ka = [na.a, na.b, na.c];
    let mut kb = [nb.a, nb.b, nb.c];
    let varying = |args: [u32; 3]| {
        let mut diff = (0..arity).filter(|&i| ka[i] != args[i]);
        let i = diff.next()?;
        (diff.next().is_none() && cx.wid(ka[i]) == cx.wid(args[i])).then_some((i, args[i]))
    };
    // Canonical ordering can put the common operand on opposite sides.
    let Some((i, y)) = varying(kb).or_else(|| {
        if !cx.ext_can_swap(na) || !cx.ext_can_swap(nb) {
            return None;
        }
        kb.swap(0, 1);
        varying(kb)
    }) else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    // Concrete arms normally folded at construction. If evaluation declined,
    // don't recreate the synchronized selector that fact folding splits.
    if cx.is_const(y) && ka[..arity].iter().all(|&arg| cx.is_const(arg)) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let fin = if super::alone(r) {
        Fin::FINAL
    } else {
        super::refresh_opaque(r, cx)?;
        let live = &r.life.live;
        // Recheck even a successful match when the live roots change.
        if live.uses(n).is_some_and(|uses| uses > 1)
            || [a, b].iter().any(|&id| {
                live.uses(id) != Some(1)
                    || live.others.reach.contains(id)
                    || live.opaque_reach.contains(id)
            })
        {
            return Ok(Step::Normal(Fin::PROVISIONAL));
        }
        Fin::PROVISIONAL
    };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let mut kids = ka;
        kids[i] = cx.c_select(c, ka[i], y)?;
        cx.rebuild(a, kids)
    })?;
    // The tree loses one projection and the repeated fixed arguments. Require
    // a strict DAG reduction too, even if an inner select already exists.
    let atoms = [c, y, na.a, na.b, na.c];
    finish(
        r,
        cx,
        PassKind::Casts,
        n,
        e,
        before,
        &atoms[..2 + arity],
        fin,
    )
}

/// `select(c, F(a), F(b))` as `F(select(c, a, b))`: the two arms are read side by side, and
/// where they are the same operations over operands that differ only in a few pairs (at most
/// [`MAX_BASES`], a pair that is the same slice of both values of another counting with it),
/// the operations are done once, over the `select`s of those pairs. A register read limb by
/// limb, each limb its own chain of `select`s over slices of the registers, is the limbs of
/// the one chain over the registers themselves; a word shifted by a count taken from itself,
/// selected after the shift, is the shift of the selected word.
///
/// The arms are read as far as they agree, where that makes the DAG smaller; otherwise down to
/// pairs whose `select` exists and something live reads.
fn hoisted(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let (c, a, b) = (node.a, node.b, node.c);
    if cx.node(a).op.as_ext().is_some() && cx.node(b).op.as_ext().is_some() {
        return hoist_ext(r, cx, n);
    }
    let start = cx.len() as u32;
    let mut fin = Fin::FINAL;
    // What the first reading ended at: the second is tried where it ends elsewhere.
    let mut first: Option<Hoist> = None;
    for live in [false, true] {
        let mut h = Hoist {
            n,
            c,
            live,
            seen: IdMap::default(),
            leaves: Vec::new(),
            found: Vec::new(),
            ops: 0,
        };
        h.pair(r, cx, a, b)?;
        if h.ops == 0
            || first
                .as_ref()
                .is_some_and(|t| t.leaves == h.leaves && t.found == h.found)
        {
            continue;
        }
        // A slice of a value: the value, and where the slice is.
        let view = |cx: &Context, v: u32| {
            let p = cx.node(v);
            if p.op == OpCode::Extract {
                (p.a, p.b as u16, p.width)
            } else {
                (v, 0, p.width)
            }
        };
        // The leaves that are the same slice of both values of a wider leaf (the widest
        // such), and how far into it.
        let slice_of = |cx: &Context, (x, y): (u32, u32)| {
            let ((vx, i, len), (vy, j, _)) = (view(cx, x), view(cx, y));
            h.leaves
                .iter()
                .filter_map(|&(p, q)| {
                    let ((vp, lp, wp), (vq, lq, _)) = (view(cx, p), view(cx, q));
                    (vp == vx
                        && vq == vy
                        && wp > len
                        && i >= lp
                        && j >= lq
                        && i - lp == j - lq
                        && i - lp + len <= wp)
                        .then(|| (wp, (p, q), i - lp))
                })
                .max_by_key(|s| s.0)
        };
        let bases: Vec<(u32, u32)> = h
            .leaves
            .iter()
            .copied()
            .filter(|&l| slice_of(cx, l).is_none())
            .collect();
        if bases.len() > MAX_BASES {
            first = Some(h);
            continue;
        }
        let mut of: IdMap<(u32, u32), u32> = IdMap::default();
        // What the candidate is built over: the condition, the pairs, and a pair's `select`
        // itself where it exists and something live reads it (it is there either way).
        let mut atoms = vec![c];
        let mut all_there = !bases.is_empty();
        for &(x, y) in &bases {
            let there = h.exists(r, cx, x, y)?;
            all_there &= there;
            let s = r.build(cx, |cx| cx.c_select(c, x, y))?;
            of.insert((x, y), s);
            if there {
                atoms.push(s);
            } else {
                atoms.extend([x, y]);
            }
        }
        for &l in &h.leaves {
            if let Some((_, base, o)) = slice_of(cx, l) {
                let (s, len) = (of[&base], cx.wid(l.0));
                of.insert(l, r.build(cx, |cx| cx.c_extract(s, o, len))?);
            }
        }
        atoms.extend(&h.found);
        let e = h.build(r, cx, &of, &mut IdMap::default(), a, b)?;
        let tie_ok = all_there && h.leaves.len() == bases.len() && cx.node(a).op != OpCode::Extract;
        match super::finish_with(r, cx, PassKind::Casts, n, e, start, &atoms, fin, tie_ok)? {
            Step::Normal(f) => fin = f,
            step => return Ok(step),
        }
        first = Some(h);
    }
    // Shallow 1-level hoist: when deep pairing hit `MAX_BASES` because the differing operands
    // themselves share an outer opcode, hoisting just the matching top-level op (`a >>u k` /
    // `b >>u k`, `rotl(a, k)` / `rotl(b, k)`, etc.) over a single `select` can still strictly
    // shrink the DAG.
    {
        let (na, nb) = (cx.node(a), cx.node(b));
        let (ka, kb) = ([na.a, na.b, na.c], [nb.a, nb.b, nb.c]);
        let arity = na.op.arity();
        let same_top = na.op == nb.op
            && pairable(na.op)
            && na.width == nb.width
            && (0..3).all(|s| {
                if s < arity {
                    cx.wid(ka[s]) == cx.wid(kb[s])
                } else {
                    ka[s] == kb[s]
                }
            });
        if same_top {
            let mut diff_slot = None;
            let mut multi_diff = false;
            for s in 0..arity {
                if ka[s] != kb[s] {
                    if diff_slot.is_some() {
                        multi_diff = true;
                        break;
                    }
                    diff_slot = Some(s);
                }
            }
            if !multi_diff && let Some(s) = diff_slot {
                let (x, y) = (ka[s], kb[s]);
                let sel_node = crate::expr::Node::new(OpCode::Select, cx.wid(x), c, x, y);
                let there = cx.find(&sel_node).is_some_and(|sid| {
                    sid != n && {
                        super::refresh_uses(r, cx).is_ok()
                            && r.life.live.uses(sid).is_some_and(|u| u > 0)
                    }
                });
                let sel = r.build(cx, |cx| cx.c_select(c, x, y))?;
                let mut kids = ka;
                kids[s] = sel;
                let e = r.build(cx, |cx| cx.rebuild(a, kids))?;
                let mut atoms = vec![c];
                for (t, &child) in ka.iter().enumerate().take(arity) {
                    if t != s {
                        atoms.push(child);
                    }
                }
                if there {
                    atoms.push(sel);
                } else {
                    atoms.extend([x, y]);
                }
                let tie_ok = there && na.op != OpCode::Extract;
                match super::finish_with(r, cx, PassKind::Casts, n, e, start, &atoms, fin, tie_ok)?
                {
                    Step::Normal(f) => fin = f,
                    step => return Ok(step),
                }
            }
        }
    }
    // Live-select binary decomposition: for `op ∈ {Add, Sub, Or, Xor}` (where `k op 0 == k`),
    // rewrite `select(c, u op v, k)` to `select(c, u, k) op select(c, v, 0)` (and symmetrically
    // when the op is on the false arm) whenever both sub-selects already exist and are live.
    let w = cx.wid(n);
    if w <= 64 {
        let zero_mark = cx.len() as u32;
        let zv = r.build(cx, |cx| cx.mk_const_u64(w, 0))?;
        if zv < zero_mark {
            let find_live_sel = |r: &mut Runner<'_, '_>,
                                 cx: &Context,
                                 p: u32,
                                 q: u32|
             -> Result<Option<u32>, Stop> {
                let Some(sid) = cx.find(&crate::expr::Node::new(OpCode::Select, w, c, p, q)) else {
                    return Ok(None);
                };
                if sid == n {
                    return Ok(None);
                }
                super::refresh_uses(r, cx)?;
                Ok(r.life.live.uses(sid).is_some_and(|u| u > 0).then_some(sid))
            };
            for (op_arm, k_arm, on_true) in [(a, b, true), (b, a, false)] {
                let on = cx.node(op_arm);
                let bop = match on.op {
                    OpCode::Add => BinOp::Add,
                    OpCode::Sub => BinOp::Sub,
                    OpCode::Or => BinOp::Or,
                    OpCode::Xor => BinOp::Xor,
                    _ => continue,
                };
                let (u, v) = (on.a, on.b);
                let mut candidates = Vec::with_capacity(2);
                if on_true {
                    candidates.push(((u, k_arm), (v, zv)));
                    if bop.is_commutative() {
                        candidates.push(((u, zv), (v, k_arm)));
                    }
                } else {
                    candidates.push(((k_arm, u), (zv, v)));
                    if bop.is_commutative() {
                        candidates.push(((zv, u), (k_arm, v)));
                    }
                }
                for ((p1, q1), (p2, q2)) in candidates {
                    if let Some(s1) = find_live_sel(r, cx, p1, q1)?
                        && let Some(s2) = find_live_sel(r, cx, p2, q2)?
                    {
                        let e = r.build(cx, |cx| cx.c_bin(bop, s1, s2))?;
                        match finish(r, cx, PassKind::Casts, n, e, start, &[s1, s2], fin)? {
                            Step::Normal(f) => fin = f,
                            step => return Ok(step),
                        }
                    }
                }
            }
        }
    }
    super::discard(r, cx, start);
    Ok(Step::Normal(fin))
}

/// Index wide operations by the operand they share with a narrow expression, and by their
/// operation and constant alone (for a narrow operand that is the wide one's truncation
/// already pushed into it).
/// Reversing the constant's bits places every low-prefix match in one sorted range.
/// Built lazily once from the run's roots (the second also takes the nodes built since, as
/// it is asked: those are found by operand otherwise). Candidates still need a current use
/// check.
#[derive(Default)]
pub(in crate::engine) struct WideIndex {
    ready: bool,
    entries: Vec<(u32, OpCode, bool, u64, u32)>,
    by_const: Vec<(OpCode, bool, u64, u32)>,
    /// The arena length `by_const` has taken the nodes below.
    by_const_len: u32,
}

/// The operand, whether the constant is on the left of a subtraction, and the constant of a
/// wide operation [`WideIndex`] holds.
fn wide_entry(cx: &Context, id: u32) -> Option<(u32, OpCode, bool, u64)> {
    let n = cx.node(id);
    if n.width > 64
        || !matches!(
            n.op,
            OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::And | OpCode::Or | OpCode::Xor
        )
    {
        return None;
    }
    let (x, reversed, k) = match cx.const_val(n.b) {
        Some(k) => (n.a, false, k),
        None => (n.b, n.op == OpCode::Sub, cx.const_val(n.a)?),
    };
    Some((x, n.op, reversed, k.limbs()[0].reverse_bits()))
}

fn index_wide(r: &mut Runner<'_, '_>, cx: &mut Context) -> Result<(), Stop> {
    if r.wide_index.ready {
        return Ok(());
    }
    r.wide_index.ready = true;
    // Leave room for normal simplification when the first query is on a huge DAG.
    let cap = (r.meter.left_in(|b| b.pass_work) / 8).min(1 << 15);
    let mut visits = 0;
    let order = cx.try_simplification_order(&r.life.live_roots, &mut || {
        if visits >= cap {
            return Err(());
        }
        visits += 1;
        Ok(())
    });
    r.meter.charge(Counter::PassWork, visits)?;
    r.meter.check()?;
    r.wide_index.by_const_len = cx.len() as u32;
    let Ok(order) = order else { return Ok(()) };
    let index = &mut r.wide_index;
    for id in order {
        if let Some((x, op, reversed, k)) = wide_entry(cx, id) {
            index.entries.push((x, op, reversed, k, id));
        }
    }
    index.entries.sort_unstable();
    index.by_const.extend(
        index
            .entries
            .iter()
            .map(|&(_, op, rev, k, id)| (op, rev, k, id)),
    );
    index.by_const.sort_unstable();
    Ok(())
}

/// [`index_wide`], with the wide operations built since it last looked added to the index
/// by operation and constant.
fn index_wide_by_const(r: &mut Runner<'_, '_>, cx: &mut Context) -> Result<(), Stop> {
    index_wide(r, cx)?;
    let index = &mut r.wide_index;
    let (from, to) = (index.by_const_len, cx.len() as u32);
    if from >= to {
        return Ok(());
    }
    let had = index.by_const.len();
    for id in from..to {
        if let Some((_, op, reversed, k)) = wide_entry(cx, id) {
            index.by_const.push((op, reversed, k, id));
        }
    }
    index.by_const_len = to;
    if index.by_const.len() > had {
        index.by_const.sort_unstable();
    }
    r.meter.charge(Counter::PassWork, u64::from(to - from))?;
    Ok(())
}

/// The most wide operations compared with a narrow operand that is no truncation, and the
/// most index entries looked at to find them (most entries of a common constant are dead).
const MAX_PUSHED_WIDE: usize = 4;
const MAX_PUSHED_SCAN: usize = 64;

/// Rewrite `trunc<nw>(X) op C` (for `op ∈ {Add, Sub, Mul, And, Or, Xor, Shl}`) to `trunc<nw>(wide)`
/// whenever a live `wide = X op C_w` (with `trunc<nw>(C_w) == C`) already exists in `cx`.
fn narrow_to_live_wide(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let nw = node.width;
    if nw >= 64
        || !matches!(
            node.op,
            OpCode::Add
                | OpCode::Sub
                | OpCode::Mul
                | OpCode::And
                | OpCode::Or
                | OpCode::Xor
                | OpCode::Shl
        )
    {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let comm = node.op.as_bin().is_some_and(BinOp::is_commutative);
    let (tr, cval, tr_is_lhs) = if let Some(cv) = cx.const_val(node.b) {
        (node.a, cv, true)
    } else if node.op != OpCode::Shl
        && let Some(cv) = cx.const_val(node.a)
    {
        (node.b, cv, false)
    } else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    if node.op == OpCode::Shl && !cval.to_u64().is_some_and(|s| s < u64::from(nw)) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let tn = cx.node(tr);
    if tn.op != OpCode::Extract || tn.b != 0 {
        return narrow_to_pushed_wide(r, cx, n, tr, &cval, tr_is_lhs);
    }
    let x = tn.a;
    let w = cx.wid(x);
    if w <= nw || w > 64 {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let Ok(wt) = crate::Width::new(w) else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let Ok(zc) = cval.zext(wt) else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let Ok(sc) = cval.sext(wt) else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let before = cx.len() as u32;
    // Direct hits, including operations built since indexing. Never intern a constant
    // just to ask whether a wide operation using it already exists.
    let mut candidates = Vec::new();
    for cw in [zc, sc] {
        if node.op == OpCode::Shl && cw != zc {
            continue;
        }
        let Some(k) = cx.find_const_u64(w, cw.limbs()[0]) else {
            continue;
        };
        let (a1, b1) = if tr_is_lhs { (x, k) } else { (k, x) };
        let wide = cx
            .find(&crate::expr::Node::new(node.op, w, a1, b1, 0))
            .or_else(|| {
                comm.then(|| cx.find(&crate::expr::Node::new(node.op, w, b1, a1, 0)))
                    .flatten()
            });
        if let Some(wide) = wide
            && !candidates.contains(&wide)
        {
            candidates.push(wide);
        }
    }
    if node.op != OpCode::Shl {
        index_wide(r, cx)?;
        let key = (x, node.op, !comm && !tr_is_lhs);
        let prefix = cval.limbs()[0].reverse_bits();
        let mask = u64::MAX << (64 - nw);
        let index = &r.wide_index.entries;
        let start = index.partition_point(|&(base, op, rev, k, _)| {
            (base, op, rev, k) < (key.0, key.1, key.2, prefix)
        });
        for &(base, op, rev, k, id) in index[start..].iter().take(16) {
            if (base, op, rev) != key || k & mask != prefix {
                break;
            }
            if !candidates.contains(&id) {
                candidates.push(id);
            }
        }
    }
    if candidates.is_empty() {
        return Ok(Step::Normal(Fin::FINAL));
    }
    super::refresh_uses(r, cx)?;
    for wide in candidates {
        if !is_live(r, wide) {
            continue;
        }
        let e = r.build(cx, |cx| cx.c_extract(wide, 0, nw))?;
        let mut stops = vec![wide];
        if e < before {
            stops.push(e);
        }
        match finish(r, cx, PassKind::Casts, n, e, before, &stops, Fin::FINAL)? {
            Step::Normal(_) => {}
            step => return Ok(step),
        }
    }
    super::discard(r, cx, before);
    Ok(Step::Normal(Fin::FINAL))
}

/// [`narrow_to_live_wide`] for a sum, difference or product where the narrow operand `tr` is no
/// truncation: `trunc<nw>(X)` the
/// casts pass (or a rule) has already pushed into `X`, so that `trunc<8>(y) * -21`, its
/// truncation narrowed through the sums and products below `y`, still reads the live
/// `y * 0x94d049bb133111eb`. A live wide `X op C_w` with `trunc<nw>(C_w) == C` is the
/// candidate when `X` and `tr` have the same low `nw` bits by their narrowed forms (which
/// both are, so the comparison is exact).
fn narrow_to_pushed_wide(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    tr: u32,
    cval: &BitVec,
    tr_is_lhs: bool,
) -> Result<Step, Stop> {
    let node = cx.node(n);
    let nw = node.width;
    // Only for arithmetic: a bitwise operation with a constant is as cheap at the narrow width
    // as its truncation, and reading it off a wide one ties a word's slices back to the wide
    // value they were narrowed from.
    if !matches!(node.op, OpCode::Add | OpCode::Sub | OpCode::Mul) || cx.is_const(tr) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    index_wide_by_const(r, cx)?;
    let comm = node.op.as_bin().is_some_and(BinOp::is_commutative);
    let key = (node.op, !comm && !tr_is_lhs);
    let prefix = cval.limbs()[0].reverse_bits();
    let mask = u64::MAX << (64 - nw);
    let index = &r.wide_index.by_const;
    let start = index.partition_point(|&(op, rev, k, _)| (op, rev, k) < (key.0, key.1, prefix));
    let matches =
        |&(op, rev, k, _): &(OpCode, bool, u64, u32)| (op, rev) == key && k & mask == prefix;
    if !index.get(start).is_some_and(matches) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    super::refresh_uses(r, cx)?;
    let mut candidates = Vec::with_capacity(MAX_PUSHED_WIDE);
    let mut scanned = 0;
    let index = &r.wide_index.by_const[start..];
    for &(_, _, _, id) in index
        .iter()
        .take_while(|e| matches(e))
        .take(MAX_PUSHED_SCAN)
    {
        scanned += 1;
        if cx.wid(id) > nw && is_live(r, id) {
            candidates.push(id);
            if candidates.len() == MAX_PUSHED_WIDE {
                break;
            }
        }
    }
    r.meter.charge(Counter::PassWork, scanned)?;
    if candidates.is_empty() {
        return Ok(Step::Normal(Fin::FINAL));
    }
    // Weighing sharing: a narrow operand other nodes read too is an atom of their forms (one
    // masked word times nine constants in the terms of a linear MBA, which the linear forms
    // add up as one product). Its product read off a wide one is a slice of another atom, so
    // the terms no longer add up. Not final: the other readers may go first.
    if !super::alone(r) && r.life.live.uses(tr).is_some_and(|u| u > 1) {
        return Ok(Step::Normal(Fin::PROVISIONAL));
    }
    let before = cx.len() as u32;
    for wide in candidates {
        let wn = cx.node(wide);
        let x = if cx.is_const(wn.b) { wn.a } else { wn.b };
        let Some(fin) = same_spelled_low(r, cx, x, tr)? else {
            super::discard(r, cx, before);
            continue;
        };
        let e = r.build(cx, |cx| cx.c_extract(wide, 0, nw))?;
        let mut stops = vec![wide];
        if e < before {
            stops.push(e);
        }
        match finish(r, cx, PassKind::Casts, n, e, before, &stops, fin)? {
            Step::Normal(_) => {}
            step => return Ok(step),
        }
    }
    super::discard(r, cx, before);
    Ok(Step::Normal(Fin::FINAL))
}

/// What the equality of the low `wid(t)` bits of `x` with `t` relied on, where both, spelled
/// with every slice met pushed into its operand (as [`pushed`] does with `whole`), are one
/// node or one linear form: `trunc<8>(x0 + 0x15) + 21` and `trunc<8>(x0) + 42` are.
fn same_spelled_low(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    t: u32,
) -> Result<Option<Fin>, Stop> {
    use super::forms::Parts as _;
    let o = cx.wid(t);
    if o > cx.wid(x) {
        return Ok(None);
    }
    let (Some((a, fa, _)), Some((b, fb, _))) =
        (pushed(r, cx, x, 0, o, true)?, pushed(r, cx, t, 0, o, true)?)
    else {
        return Ok(None);
    };
    if a == b {
        return Ok(Some(fa.and(fb)));
    }
    let (f, g) = (
        super::linear::form_of(r, cx, a)?,
        super::linear::form_of(r, cx, b)?,
    );
    if f.parts().0 != g.parts().0 || f.parts().1 != g.parts().1 {
        return Ok(None);
    }
    Ok(Some(fa.and(fb).and(f.fin).and(g.fin)))
}

/// Find existing `w`-bit nodes `id` in `cx` (`cx.find` only, zero allocations) that satisfy
/// `(id & req_mask) == (zext<w>(u) & req_mask)` for every input (`1 <= nw < w <= 64`).
pub(super) fn find_wide_masked(cx: &Context, u: u32, w: u16, req_mask: u64, depth: u8) -> Vec<u32> {
    let mut out = Vec::new();
    let nw = cx.wid(u);
    if nw == 0 || nw >= w || w > 64 || depth == 0 {
        return out;
    }
    let low_nw = (1u64 << nw) - 1;
    let full_w = u64::MAX >> (64 - w);
    let req_mask = req_mask & full_w;
    let Ok(wt) = crate::Width::new(w) else {
        return out;
    };
    let push = |out: &mut Vec<u32>, id: u32| {
        if !out.contains(&id) && out.len() < 4 {
            out.push(id);
        }
    };
    let find_bin = |op: OpCode, a: u32, b: u32| -> Option<u32> {
        cx.find(&crate::expr::Node::new(op, w, a, b, 0))
            .or_else(|| {
                op.as_bin()
                    .is_some_and(BinOp::is_commutative)
                    .then(|| cx.find(&crate::expr::Node::new(op, w, b, a, 0)))
                    .flatten()
            })
    };
    let find_const = |val: u64| -> Option<u32> { cx.find_const_u64(w, val & full_w) };

    if let Some(cv) = cx.const_val(u).and_then(|v| v.to_u64()) {
        if let Some(cid) = find_const(cv & low_nw) {
            push(&mut out, cid);
        }
        if (req_mask & !low_nw) == 0
            && let Ok(sc) = cx.const_val(u).unwrap().sext(wt)
            && let Some(sc_u) = sc.to_u64()
            && let Some(cid) = find_const(sc_u)
        {
            push(&mut out, cid);
        }
        return out;
    }

    let n = cx.node(u);
    let needs_zero_above = (req_mask & !low_nw) != 0;

    // If caller requires bits `>= nw` to be zero, any `raw` matching `u` on `low_nw` masked by
    // `& low_nw` in `cx` is exact on all `w` bits (except `Extract` at `lo > 0`, where
    // `zext<w>(extract<lo, nw>(x))` is already canonical over `(x >>u lo) & low_nw`).
    if needs_zero_above
        && !(n.op == OpCode::Extract && n.b > 0)
        && let Some(m_id) = find_const(low_nw)
    {
        for raw in find_wide_masked(cx, u, w, req_mask & low_nw, depth) {
            if let Some(masked) = find_bin(OpCode::And, raw, m_id) {
                push(&mut out, masked);
            }
        }
    }

    match n.op {
        OpCode::Zext => {
            out.extend(find_wide_masked(cx, n.a, w, req_mask, depth - 1));
        }
        OpCode::Extract if cx.wid(n.a) == w => {
            let lo = n.b as u16;
            if lo == 0 {
                if !needs_zero_above {
                    push(&mut out, n.a);
                }
                if let Some(m_id) = find_const(low_nw)
                    && let Some(masked) = find_bin(OpCode::And, n.a, m_id)
                {
                    push(&mut out, masked);
                }
            } else if u32::from(lo) + u32::from(nw) <= u32::from(w) {
                if (u32::from(lo) + u32::from(nw) == u32::from(w) || !needs_zero_above)
                    && let Some(sh_c) = find_const(u64::from(lo))
                    && let Some(shifted) =
                        cx.find(&crate::expr::Node::new(OpCode::LShr, w, n.a, sh_c, 0))
                {
                    push(&mut out, shifted);
                }
                if !needs_zero_above {
                    if let Some(rl_c) = find_const(u64::from(w - lo))
                        && let Some(rotated) =
                            cx.find(&crate::expr::Node::new(OpCode::RotL, w, n.a, rl_c, 0))
                    {
                        push(&mut out, rotated);
                    }
                    if let Some(rr_c) = find_const(u64::from(lo))
                        && let Some(rotated) =
                            cx.find(&crate::expr::Node::new(OpCode::RotR, w, n.a, rr_c, 0))
                    {
                        push(&mut out, rotated);
                    }
                }
            }
        }
        OpCode::And => {
            let const_side = if let Some(c) = cx.const_val(n.b).and_then(|v| v.to_u64()) {
                Some((n.a, c & low_nw))
            } else {
                cx.const_val(n.a)
                    .and_then(|v| v.to_u64())
                    .map(|c| (n.b, c & low_nw))
            };
            if let Some((arg, cmask)) = const_side {
                if let Some(cid) = find_const(cmask) {
                    for wa in find_wide_masked(cx, arg, w, req_mask & cmask, depth - 1) {
                        if let Some(id) = find_bin(OpCode::And, wa, cid) {
                            push(&mut out, id);
                        }
                    }
                }
            } else {
                for wa in find_wide_masked(cx, n.a, w, req_mask, depth - 1) {
                    for wb in find_wide_masked(cx, n.b, w, req_mask, depth - 1) {
                        if let Some(id) = find_bin(OpCode::And, wa, wb) {
                            push(&mut out, id);
                        }
                    }
                }
            }
        }
        OpCode::Not if !needs_zero_above => {
            for wa in find_wide_masked(cx, n.a, w, req_mask, depth - 1) {
                if let Some(id) = cx.find(&crate::expr::Node::new(OpCode::Not, w, wa, 0, 0)) {
                    push(&mut out, id);
                }
            }
        }
        OpCode::LShr => {
            if let Some(s) = cx.const_val(n.b).and_then(|v| v.to_u64())
                && s > 0
                && s < u64::from(nw)
                && let Some(sh_c) = find_const(s)
            {
                // Exact `w`-bit operand (bits `>= nw` already zero) shifted right is exact on all `w` bits.
                for wa in find_wide_masked(cx, n.a, w, full_w, depth - 1) {
                    if let Some(id) = cx.find(&crate::expr::Node::new(OpCode::LShr, w, wa, sh_c, 0))
                    {
                        push(&mut out, id);
                    }
                }
                // Unmasked operand works when `req_mask` only reads bits `< nw - s`.
                let valid_shifted = (1u64 << (u64::from(nw) - s)) - 1;
                if (req_mask & !valid_shifted) == 0 {
                    for wa in find_wide_masked(cx, n.a, w, (req_mask << s) & low_nw, depth - 1) {
                        if let Some(id) =
                            cx.find(&crate::expr::Node::new(OpCode::LShr, w, wa, sh_c, 0))
                        {
                            push(&mut out, id);
                        }
                    }
                }
            }
        }
        OpCode::Add | OpCode::Sub | OpCode::Mul if !needs_zero_above => {
            for wa in find_wide_masked(cx, n.a, w, low_nw, depth - 1) {
                for wb in find_wide_masked(cx, n.b, w, low_nw, depth - 1) {
                    if let Some(id) = find_bin(n.op, wa, wb) {
                        push(&mut out, id);
                    }
                }
            }
            if out.is_empty() && n.op == OpCode::Add {
                let mut leaves = Vec::with_capacity(6);
                let mut st = vec![u];
                let mut ok = true;
                while let Some(cur) = st.pop() {
                    if leaves.len() + st.len() > 8 {
                        ok = false;
                        break;
                    }
                    let cn = cx.node(cur);
                    if cn.op == OpCode::Add {
                        st.push(cn.b);
                        st.push(cn.a);
                    } else {
                        leaves.push(cur);
                    }
                }
                if ok && leaves.len() >= 3 {
                    let mut w_vars = Vec::with_capacity(leaves.len());
                    let mut w_consts = Vec::new();
                    for l in leaves {
                        let Some(&wl) = find_wide_masked(cx, l, w, low_nw, depth - 1).first()
                        else {
                            ok = false;
                            break;
                        };
                        if cx.is_const(wl) {
                            w_consts.push(wl);
                        } else {
                            w_vars.push(wl);
                        }
                    }
                    if ok {
                        w_vars.sort_unstable();
                        let mut seq = w_vars;
                        seq.extend(w_consts);
                        let mut acc = Some(seq[0]);
                        for &item in &seq[1..] {
                            acc = acc.and_then(|a| find_bin(OpCode::Add, a, item));
                        }
                        if let Some(id) = acc {
                            push(&mut out, id);
                        }
                    }
                }
            }
        }
        OpCode::Neg if !needs_zero_above => {
            for wa in find_wide_masked(cx, n.a, w, low_nw, depth - 1) {
                if let Some(id) = cx.find(&crate::expr::Node::new(OpCode::Neg, w, wa, 0, 0)) {
                    push(&mut out, id);
                }
            }
        }
        OpCode::Shl if !needs_zero_above => {
            if let Some(s) = cx.const_val(n.b).and_then(|v| v.to_u64())
                && s < u64::from(nw)
                && let Some(sh_c) = find_const(s)
            {
                for wa in find_wide_masked(cx, n.a, w, low_nw >> s, depth - 1) {
                    if let Some(id) = cx.find(&crate::expr::Node::new(OpCode::Shl, w, wa, sh_c, 0))
                    {
                        push(&mut out, id);
                    }
                }
            }
        }
        OpCode::Or | OpCode::Xor => {
            let sub_mask = if needs_zero_above { full_w } else { req_mask };
            for wa in find_wide_masked(cx, n.a, w, sub_mask, depth - 1) {
                for wb in find_wide_masked(cx, n.b, w, sub_mask, depth - 1) {
                    if let Some(id) = find_bin(n.op, wa, wb) {
                        push(&mut out, id);
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Replace `zext<w>(narrow)` with an already-live `w`-bit equivalent node in `cx` (`added = 0`).
fn zext_to_live_wide(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let w = node.width;
    let nw = cx.wid(node.a);
    if node.op != OpCode::Zext || w > 64 || nw >= w {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let full_w = u64::MAX >> (64 - w);
    let cands = find_wide_masked(cx, node.a, w, full_w, 8);
    let mut fin = Fin::FINAL;
    if !cands.is_empty() {
        super::refresh_uses(r, cx)?;
        let before = cx.len() as u32;
        for wide in cands {
            if wide != n && is_live(r, wide) {
                match finish(r, cx, PassKind::Casts, n, wide, before, &[wide], Fin::FINAL)? {
                    Step::Normal(f) => fin = fin.and(f),
                    step => return Ok(step),
                }
            }
        }
    }
    Ok(Step::Normal(fin))
}

#[derive(Clone, Copy)]
enum ExtLeaf {
    Node(u32),
    Const(BitVec),
}

#[derive(Clone, Copy)]
enum ExtOperand {
    Direct(u32),
    Const(BitVec),
    Select { cond: u32, t: ExtLeaf, f: ExtLeaf },
}

fn fit_ext_const(v: &BitVec, kind: OpCode, nw: crate::Width) -> Option<BitVec> {
    let lo = v.trunc(nw).ok()?;
    let reext = if kind == OpCode::Sext {
        lo.sext(v.width()).ok()?
    } else {
        lo.zext(v.width()).ok()?
    };
    (reext == *v).then_some(lo)
}

fn ext_hint(cx: &Context, id: u32) -> Option<(OpCode, u16)> {
    let n = cx.node(id);
    match n.op {
        OpCode::Sext | OpCode::Zext => Some((n.op, cx.wid(n.a))),
        OpCode::Select => {
            let (tn, fn_) = (cx.node(n.b), cx.node(n.c));
            if matches!(tn.op, OpCode::Sext | OpCode::Zext) {
                Some((tn.op, cx.wid(tn.a)))
            } else if matches!(fn_.op, OpCode::Sext | OpCode::Zext) {
                Some((fn_.op, cx.wid(fn_.a)))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_ext_operand(cx: &Context, id: u32, kind: OpCode, nw: crate::Width) -> Option<ExtOperand> {
    if let Some(k) = cx.const_val(id) {
        return fit_ext_const(&k, kind, nw).map(ExtOperand::Const);
    }
    let n = cx.node(id);
    if n.op == kind && cx.wid(n.a) == nw.bits() {
        return Some(ExtOperand::Direct(n.a));
    }
    if n.op == OpCode::Select {
        let leaf = |arm: u32| -> Option<ExtLeaf> {
            if let Some(k) = cx.const_val(arm) {
                return fit_ext_const(&k, kind, nw).map(ExtLeaf::Const);
            }
            let an = cx.node(arm);
            if an.op == kind && cx.wid(an.a) == nw.bits() {
                Some(ExtLeaf::Node(an.a))
            } else {
                None
            }
        };
        return Some(ExtOperand::Select {
            cond: n.a,
            t: leaf(n.b)?,
            f: leaf(n.c)?,
        });
    }
    None
}

fn build_ext_operand(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    op: ExtOperand,
    before: u32,
    stops: &mut Vec<u32>,
) -> Result<u32, Stop> {
    fn push_stop(cx: &Context, stops: &mut Vec<u32>, before: u32, id: u32) {
        if id < before && !cx.is_const(id) && !stops.contains(&id) {
            stops.push(id);
        }
    }
    match op {
        ExtOperand::Direct(x) => {
            push_stop(cx, stops, before, x);
            Ok(x)
        }
        ExtOperand::Const(k) => r.build(cx, |cx| cx.mk_const(&k)),
        ExtOperand::Select { cond, t, f } => {
            push_stop(cx, stops, before, cond);
            let tid = match t {
                ExtLeaf::Node(x) => {
                    push_stop(cx, stops, before, x);
                    x
                }
                ExtLeaf::Const(k) => r.build(cx, |cx| cx.mk_const(&k))?,
            };
            let fid = match f {
                ExtLeaf::Node(x) => {
                    push_stop(cx, stops, before, x);
                    x
                }
                ExtLeaf::Const(k) => r.build(cx, |cx| cx.mk_const(&k))?,
            };
            r.build(cx, |cx| cx.c_select(cond, tid, fid))
        }
    }
}

/// Whether a narrow `Select` syntactically excludes constant `bad` (e.g. `select(x == 0, 1, x)`
/// never evaluates to `0`).
fn select_excludes_const(cx: &Context, cond: u32, t: ExtLeaf, f: ExtLeaf, bad: &BitVec) -> bool {
    let cn = cx.node(cond);
    let matches_bad = |x: u32| {
        (cn.a == x && cx.const_val(cn.b).is_some_and(|k| k == *bad))
            || (cn.b == x && cx.const_val(cn.a).is_some_and(|k| k == *bad))
    };
    match (cn.op, t, f) {
        (OpCode::Eq, ExtLeaf::Const(kt), ExtLeaf::Node(x)) => kt != *bad && matches_bad(x),
        (OpCode::Ne, ExtLeaf::Node(x), ExtLeaf::Const(kf)) => kf != *bad && matches_bad(x),
        _ => false,
    }
}

/// Narrow a binary operation when its result is itself an extension of a narrow
/// result. Supports direct `Sext`/`Zext`, extension-compatible `Select` arms (e.g.
/// `select(b == 0, 1:128, sext<128>(b))`), and fitting constants. The quotient cases
/// require an explicit proof at the source width.
fn narrow_extended_pair(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    use OpCode::{AShr, LShr, SDiv, SRem, Sext, UDiv, URem, Zext};
    let node = cx.node(n);
    let skip = Step::Normal(Fin::FINAL);
    let Some((hint_kind, nw_bits)) = ext_hint(cx, node.a).or_else(|| ext_hint(cx, node.b)) else {
        return Ok(skip);
    };
    let Ok(w) = crate::Width::new(nw_bits) else {
        return Ok(skip);
    };
    if nw_bits >= node.width {
        return Ok(skip);
    }

    let mut need_b_nonneg = false;
    let (a_kind, a_op, b_op, op, exclude) = match node.op {
        LShr => {
            let Some(a_op) = match_ext_operand(cx, node.a, Zext, w) else {
                return Ok(skip);
            };
            let Some(b_op) = match_ext_operand(cx, node.b, Zext, w)
                .or_else(|| match_ext_operand(cx, node.b, Sext, w))
            else {
                return Ok(skip);
            };
            (Zext, a_op, b_op, BinOp::LShr, None)
        }
        AShr => {
            let Some(a_op) = match_ext_operand(cx, node.a, hint_kind, w) else {
                return Ok(skip);
            };
            let Some(b_op) = match_ext_operand(cx, node.b, Zext, w)
                .or_else(|| match_ext_operand(cx, node.b, Sext, w))
            else {
                return Ok(skip);
            };
            let bin = if hint_kind == Zext {
                BinOp::LShr
            } else {
                BinOp::AShr
            };
            (hint_kind, a_op, b_op, bin, None)
        }
        URem | UDiv => {
            let Some(a_op) = match_ext_operand(cx, node.a, Zext, w) else {
                return Ok(skip);
            };
            let Some(b_op) = match_ext_operand(cx, node.b, Zext, w) else {
                return Ok(skip);
            };
            let bin = if node.op == URem {
                BinOp::URem
            } else {
                BinOp::UDiv
            };
            let excl = (node.op == UDiv).then(|| BitVec::zero(w));
            (Zext, a_op, b_op, bin, excl)
        }
        SRem | SDiv => {
            if let (Some(a_op), Some(b_op)) = (
                match_ext_operand(cx, node.a, Zext, w),
                match_ext_operand(cx, node.b, Zext, w),
            ) {
                let bin = if node.op == SRem {
                    BinOp::URem
                } else {
                    BinOp::UDiv
                };
                let excl = (node.op == SDiv).then(|| BitVec::zero(w));
                (Zext, a_op, b_op, bin, excl)
            } else if let Some(a_op) = match_ext_operand(cx, node.a, Sext, w) {
                if node.op == SDiv && w.bits() <= 1 {
                    return Ok(skip);
                }
                let bin = if node.op == SRem {
                    BinOp::SRem
                } else {
                    BinOp::SDiv
                };
                if let Some(b_op) = match_ext_operand(cx, node.b, Sext, w) {
                    let excl = (node.op == SDiv).then(|| BitVec::ones(w));
                    (Sext, a_op, b_op, bin, excl)
                } else if let Some(b_op) = match_ext_operand(cx, node.b, Zext, w) {
                    // `zext(b) == sext(b)` (and `b != -1`) whenever `msb(b) == 0`.
                    need_b_nonneg = true;
                    (Sext, a_op, b_op, bin, None)
                } else {
                    return Ok(skip);
                }
            } else {
                return Ok(skip);
            }
        }
        _ => return Ok(skip),
    };

    let before = cx.len() as u32;
    let mut stops = Vec::with_capacity(4);
    let a_low = build_ext_operand(r, cx, a_op, before, &mut stops)?;
    let b_low = build_ext_operand(r, cx, b_op, before, &mut stops)?;
    let proof = if need_b_nonneg {
        let (facts, fin) = super::facts(r, cx, b_low)?;
        if facts.is_none_or(|f| f.known().msb() != Some(false)) {
            super::discard(r, cx, before);
            return Ok(Step::Normal(fin.unchanged()));
        }
        fin
    } else if let Some(bad) = exclude {
        match b_op {
            ExtOperand::Const(k) => {
                if k == bad {
                    super::discard(r, cx, before);
                    return Ok(skip);
                }
                Fin::FINAL
            }
            ExtOperand::Select { cond, t, f } if select_excludes_const(cx, cond, t, f, &bad) => {
                Fin::FINAL
            }
            _ => {
                let (facts, fin) = super::facts(r, cx, b_low)?;
                if facts.is_none_or(|f| f.contains(&bad)) {
                    super::discard(r, cx, before);
                    return Ok(Step::Normal(fin.unchanged()));
                }
                fin
            }
        }
    } else {
        Fin::FINAL
    };
    let e = r.build(cx, |cx| {
        let low = cx.c_bin(op, a_low, b_low)?;
        if a_kind == Sext {
            cx.c_sext(low, node.width)
        } else {
            cx.c_zext(low, node.width)
        }
    })?;
    let tie = matches!(a_op, ExtOperand::Const(_)) || matches!(b_op, ExtOperand::Const(_));
    super::finish_with(r, cx, PassKind::Casts, n, e, before, &stops, proof, tie)
}

pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let mut declined = Fin::FINAL;
    if let Some((shift, bits)) = low_mask_of(cx, n)
        && cx.node(shift).op == OpCode::Shl
        && !cx.is_const(cx.node(shift).b)
    {
        let before = cx.len() as u32;
        if let Some((low, fin, stops)) = narrowed_from(r, cx, shift, 0, bits)? {
            let e = r.build(cx, |cx| cx.c_zext(low, node.width))?;
            match finish(r, cx, PassKind::Casts, n, e, before, &stops, fin)? {
                Step::Normal(f) => declined = declined.and(f),
                step => return Ok(step),
            }
        }
    }
    if matches!(
        node.op,
        OpCode::UDiv | OpCode::URem | OpCode::SDiv | OpCode::SRem | OpCode::LShr | OpCode::AShr
    ) {
        match narrow_extended_pair(r, cx, n)? {
            Step::Normal(f) => declined = declined.and(f),
            step => return Ok(step),
        }
    }
    if matches!(
        node.op,
        OpCode::Add
            | OpCode::Sub
            | OpCode::Mul
            | OpCode::And
            | OpCode::Or
            | OpCode::Xor
            | OpCode::Shl
    ) {
        match narrow_to_live_wide(r, cx, n)? {
            Step::Normal(f) => declined = declined.and(f),
            step => return Ok(step),
        }
    }
    if matches!(node.op, OpCode::And | OpCode::Or | OpCode::Xor) {
        match split_concats(r, cx, n)? {
            Step::Normal(f) => declined = declined.and(f),
            step => return Ok(step),
        }
    }
    // Unwrap shifted narrowed products `zext<W>(f_1 * ... * f_m) << k` (`1 <= k < W`, `nw = W - k`):
    // modulo `2^W`, `2^k * ((f_1 * ... * f_m) mod 2^(W - k)) == (2^k * f_c) * prod_{j != c} f_j`
    // for ANY lifts where `2^k * f_c` is evaluated mod `2^W` and every other factor agrees mod `2^nw`.
    // In particular, `extract<k, nw>(s)` with `low_zero(s, k)` absorbs `<< k` to become `s`, and
    // every `trunc<nw>(x)` factor (`cx.wid(x) == W`) lifts directly to `x`.
    if node.op == OpCode::Shl
        && node.width >= 2
        && let Some(kv) = cx.const_val(node.b).and_then(|v| v.to_u64())
        && kv >= 1
        && kv < u64::from(node.width)
    {
        let w = node.width;
        let k = kv as u16;
        let nw = w - k;
        let zn = cx.node(node.a);
        if zn.op == OpCode::Zext && cx.wid(zn.a) == nw && cx.node(zn.a).op == OpCode::Mul {
            let mut factors = vec![zn.a];
            let mut idx = 0;
            while idx < factors.len() && factors.len() < 8 {
                let cur = cx.node(factors[idx]);
                if cur.op == OpCode::Mul {
                    let b = cur.b;
                    factors[idx] = cur.a;
                    factors.insert(idx + 1, b);
                } else {
                    idx += 1;
                }
            }
            let mut carrier_idx: Option<(usize, u32)> = None;
            let mut any_trunc = false;
            let mut used_fin = Fin::FINAL;
            let mut declined_lz = Fin::FINAL;
            for (i, &f) in factors.iter().enumerate() {
                let fn_ = cx.node(f);
                if fn_.op == OpCode::Extract && fn_.width == nw && cx.wid(fn_.a) == w {
                    if fn_.b == 0 {
                        any_trunc = true;
                    } else if fn_.b == u32::from(k) && carrier_idx.is_none() {
                        let (lz, f_lz) = low_zero(r, cx, fn_.a, k)?;
                        if lz {
                            used_fin = used_fin.and(f_lz);
                            carrier_idx = Some((i, fn_.a));
                        } else {
                            declined_lz = declined_lz.and(f_lz.unchanged());
                        }
                    }
                }
            }
            if carrier_idx.is_some() || any_trunc {
                let before = cx.len() as u32;
                let mut stops: Vec<u32> = Vec::with_capacity(factors.len());
                let mut wide_factors: Vec<u32> = Vec::with_capacity(factors.len());
                if let Some((ci, s)) = carrier_idx {
                    for (i, &f) in factors.iter().enumerate() {
                        if i == ci {
                            stops.push(s);
                            wide_factors.push(s);
                        } else {
                            let fn_ = cx.node(f);
                            if fn_.op == OpCode::Extract
                                && fn_.b == 0
                                && fn_.width == nw
                                && cx.wid(fn_.a) == w
                            {
                                stops.push(fn_.a);
                                wide_factors.push(fn_.a);
                            } else if cx.is_const(f) {
                                let wf = r.build(cx, |cx| cx.c_zext(f, w))?;
                                wide_factors.push(wf);
                            } else {
                                stops.push(f);
                                let wf = r.build(cx, |cx| cx.c_zext(f, w))?;
                                wide_factors.push(wf);
                            }
                        }
                    }
                } else {
                    let is_trunc_w = |f: u32| {
                        let fn_ = cx.node(f);
                        fn_.op == OpCode::Extract
                            && fn_.b == 0
                            && fn_.width == nw
                            && cx.wid(fn_.a) == w
                    };
                    let shift_idx = factors
                        .iter()
                        .position(|&f| cx.is_const(f))
                        .or_else(|| factors.iter().position(|&f| !is_trunc_w(f)))
                        .unwrap_or(factors.len() - 1);
                    for (i, &f) in factors.iter().enumerate() {
                        let fn_ = cx.node(f);
                        let base = if fn_.op == OpCode::Extract
                            && fn_.b == 0
                            && fn_.width == nw
                            && cx.wid(fn_.a) == w
                        {
                            stops.push(fn_.a);
                            fn_.a
                        } else if cx.is_const(f) {
                            r.build(cx, |cx| cx.c_zext(f, w))?
                        } else {
                            stops.push(f);
                            r.build(cx, |cx| cx.c_zext(f, w))?
                        };
                        if i == shift_idx {
                            let sh = r.build(cx, |cx| cx.c_bin(BinOp::Shl, base, node.b))?;
                            wide_factors.push(sh);
                        } else {
                            wide_factors.push(base);
                        }
                    }
                }
                let mut prod = wide_factors[0];
                for &wf in &wide_factors[1..] {
                    prod = r.build(cx, |cx| cx.c_bin(BinOp::Mul, prod, wf))?;
                }
                match finish(r, cx, PassKind::Casts, n, prod, before, &stops, used_fin)? {
                    Step::Normal(f) => declined = declined.and(f).and(declined_lz),
                    step => return Ok(step),
                }
            } else {
                declined = declined.and(declined_lz);
            }
        }
    }
    // Narrow 1-bit masked wide expressions `x & 1` (`width > 1`) via `zext<W>(narrow(x, 0, 1))`
    // whenever pushing `trunc<1>` strictly shrinks the DAG (e.g. compound boolean expressions
    // over shifts/zexts, or `(y >>u k) & 1` when `extract<k, 1>(y)` is already live).
    if node.op == OpCode::And && node.width > 1 {
        let one_mask = match (cx.const_val(node.a), cx.const_val(node.b)) {
            (None, Some(k)) if k.to_u64() == Some(1) => Some(node.a),
            (Some(k), None) if k.to_u64() == Some(1) => Some(node.b),
            _ => None,
        };
        if let Some(other) = one_mask
            && matches!(
                cx.node(other).op,
                OpCode::And
                    | OpCode::Or
                    | OpCode::Xor
                    | OpCode::Not
                    | OpCode::Select
                    | OpCode::Zext
                    | OpCode::Sext
                    | OpCode::Concat
            )
        {
            let before = cx.len() as u32;
            if let Some((mut b1, fin, stops)) = narrowed_from(r, cx, other, 0, 1)? {
                // Fold 1-bit `((u ^ v) & (w ^ u)) ^ u` directly to 2-node Majority `select`
                // so `zext<W>(select(...))` strictly shrinks 6-node `& 1` trees without cycles.
                let bn = cx.node(b1);
                if bn.op == OpCode::Xor {
                    let xor_other = |id: u32, target: u32| -> Option<u32> {
                        let xn = cx.node(id);
                        if xn.op != OpCode::Xor {
                            None
                        } else if xn.a == target {
                            Some(xn.b)
                        } else if xn.b == target {
                            Some(xn.a)
                        } else {
                            None
                        }
                    };
                    let mut maj: Option<[u32; 3]> = None;
                    for (and_side, u) in [(bn.a, bn.b), (bn.b, bn.a)] {
                        let an = cx.node(and_side);
                        if an.op == OpCode::And
                            && let Some(v) = xor_other(an.a, u)
                            && let Some(w_id) = xor_other(an.b, u)
                        {
                            maj = Some([u, v, w_id]);
                            break;
                        }
                    }
                    if let Some(mut tri) = maj {
                        tri.sort_by(|&a, &b| cx.order(a, b));
                        b1 = if tri[0] == tri[1] {
                            tri[0]
                        } else if tri[1] == tri[2] {
                            tri[1]
                        } else {
                            r.build(cx, |cx| {
                                let x = cx.c_bin(BinOp::Xor, tri[1], tri[2])?;
                                cx.c_select(x, tri[0], tri[1])
                            })?
                        };
                    }
                }
                let e = r.build(cx, |cx| cx.c_zext(b1, node.width))?;
                super::discard_but(r, cx, before, e);
                match finish(r, cx, PassKind::Casts, n, e, before, &stops, fin)? {
                    Step::Normal(f) => declined = declined.and(f),
                    done => return Ok(done),
                }
            } else {
                super::discard(r, cx, before);
            }
        } else if one_mask.is_none() {
            let zext_bit = if cx.node(node.b).op == OpCode::Zext && cx.wid(cx.node(node.b).a) == 1 {
                Some((node.a, cx.node(node.b).a))
            } else if cx.node(node.a).op == OpCode::Zext && cx.wid(cx.node(node.a).a) == 1 {
                Some((node.b, cx.node(node.a).a))
            } else {
                None
            };
            if let Some((other, bit)) = zext_bit
                && !(cx.node(other).op == OpCode::Zext && cx.wid(cx.node(other).a) == 1)
                && matches!(
                    cx.node(other).op,
                    OpCode::And
                        | OpCode::Or
                        | OpCode::Xor
                        | OpCode::Not
                        | OpCode::Select
                        | OpCode::Zext
                        | OpCode::Sext
                        | OpCode::Concat
                        | OpCode::LShr
                        | OpCode::RotL
                        | OpCode::RotR
                        | OpCode::Add
                        | OpCode::Sub
                        | OpCode::Mul
                )
            {
                let before = cx.len() as u32;
                if let Some((b1, fin, mut stops)) = narrowed_from(r, cx, other, 0, 1)? {
                    let e = r.build(cx, |cx| {
                        let band = cx.c_bin(BinOp::And, b1, bit)?;
                        cx.c_zext(band, node.width)
                    })?;
                    if bit < before && !stops.contains(&bit) {
                        stops.push(bit);
                    }
                    super::discard_but(r, cx, before, e);
                    match finish(r, cx, PassKind::Casts, n, e, before, &stops, fin)? {
                        Step::Normal(f) => declined = declined.and(f),
                        done => return Ok(done),
                    }
                } else {
                    super::discard(r, cx, before);
                }
            }
        }
    }
    if let Some((k, x)) = sext_idiom(cx, n) {
        let before = cx.len() as u32;
        let w = node.width;
        let e = r.build(cx, |cx| {
            let t = cx.c_extract(x, 0, k)?;
            cx.c_sext(t, w)
        })?;
        r.explain_with(|| crate::engine::Explanation::Casts {
            source: cx.handle(x),
            lo: 0,
            bits: k,
            sign_extended: true,
        });
        return finish(r, cx, PassKind::Casts, n, e, before, &[x], Fin::FINAL);
    }
    if let Some(sel_sext) = selected_sext(cx, n) {
        let before = cx.len() as u32;
        let w = node.width;
        let (x, e) = match sel_sext {
            SelectedSext::Exact(x) => (x, r.build(cx, |cx| cx.c_sext(x, w))?),
            SelectedSext::Add(x, off) => (
                x,
                r.build(cx, |cx| {
                    let s = cx.c_sext(x, w)?;
                    let c = cx.mk_const(&off)?;
                    cx.c_bin(BinOp::Add, s, c)
                })?,
            ),
            SelectedSext::Xor(x, mask) => (
                x,
                r.build(cx, |cx| {
                    let s = cx.c_sext(x, w)?;
                    let c = cx.mk_const(&mask)?;
                    cx.c_bin(BinOp::Xor, s, c)
                })?,
            ),
        };
        match super::finish_with(r, cx, PassKind::Casts, n, e, before, &[x], Fin::FINAL, true)? {
            Step::Normal(f) => declined = declined.and(f),
            done => return Ok(done),
        }
    }
    if node.op == OpCode::Concat {
        let hi = cx.node(node.a);
        if hi.op == OpCode::Zext
            && cx.wid(hi.a) == 1
            && node.width <= 64
            && let Some(lo_bv) = cx.const_val(node.b)
            && let Some(lo_u64) = lo_bv.to_u64()
            && lo_u64 != 0
        {
            let l_bits = cx.wid(node.b);
            if l_bits < node.width {
                let before = cx.len() as u32;
                let bit = hi.a;
                let t_val = (1u64 << l_bits) | lo_u64;
                let e = r.build(cx, |cx| {
                    let kt = cx.mk_const_u64(node.width, t_val)?;
                    let kf = cx.mk_const_u64(node.width, lo_u64)?;
                    cx.c_select(bit, kt, kf)
                })?;
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Casts,
                    n,
                    e,
                    before,
                    &[bit],
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(_) => {}
                    done => return Ok(done),
                }
            }
        }
        if let Some(step) = concat_sign_extend(r, cx, n)? {
            return Ok(step);
        }
        // `concat(hi_const, x + lo_const)` when `x + lo_const` cannot unsigned-overflow its
        // narrow width `lw`: equals `zext<W>(x) + ((zext<W>(hi_const) << lw) | zext<W>(lo_const))`.
        if let Some(hi_c) = cx.const_val(node.a)
            && cx.node(node.b).op == OpCode::Add
        {
            let bn = cx.node(node.b);
            let add_pair = match (cx.const_val(bn.a), cx.const_val(bn.b)) {
                (None, Some(lo_c)) => Some((bn.a, lo_c)),
                (Some(lo_c), None) => Some((bn.b, lo_c)),
                _ => None,
            };
            if let Some((x, lo_c)) = add_pair {
                let (nuw, f_nuw) = add_no_uoverflow(r, cx, bn.a, bn.b)?;
                if nuw {
                    let w = cx.width_of(n);
                    let lw = cx.wid(node.b);
                    if let (Ok(hi_w), Ok(lo_w)) = (hi_c.zext(w), lo_c.zext(w)) {
                        let combined = crate::facts::known::bv_or(
                            &crate::facts::known::bv_shl(&hi_w, u32::from(lw)),
                            &lo_w,
                        );
                        let before = cx.len() as u32;
                        let mut stops = Vec::new();
                        let mut budget = 16u8;
                        let (wx, f_widen) =
                            widen_nuw_zext(r, cx, x, w, 6, &mut budget, &mut stops)?;
                        let e = r.build(cx, |cx| {
                            let cc = cx.mk_const(&combined)?;
                            cx.c_bin(BinOp::Add, wx, cc)
                        })?;
                        stops.sort_unstable();
                        stops.dedup();
                        match finish(
                            r,
                            cx,
                            PassKind::Casts,
                            n,
                            e,
                            before,
                            &stops,
                            f_nuw.and(f_widen),
                        )? {
                            Step::Normal(f) => declined = declined.and(f),
                            done => return Ok(done),
                        }
                    }
                } else {
                    declined = declined.and(f_nuw.unchanged());
                }
            }
        }
        if let Some(step) = super::bitwise::packed_lane_add(r, cx, n)? {
            return Ok(step);
        }
        return match rejoined(r, cx, n)? {
            Step::Normal(f) => Ok(Step::Normal(declined.and(f))),
            done => Ok(done),
        };
    }
    if node.op == OpCode::Select {
        return hoisted(r, cx, n);
    }
    if node.op == OpCode::Ctz {
        let arg = cx.node(node.a);
        if arg.op == OpCode::Zext {
            let (f, fin) = super::facts(r, cx, arg.a)?;
            if f.is_some_and(|f| !f.urange().lo().is_zero()) {
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| {
                    let c = cx.c_un(UnOp::Ctz, arg.a)?;
                    cx.c_zext(c, node.width)
                })?;
                return super::finish_with(
                    r,
                    cx,
                    PassKind::Casts,
                    n,
                    e,
                    before,
                    &[arg.a],
                    fin,
                    true,
                );
            }
        }
        return Ok(Step::Normal(Fin::FINAL));
    }
    if node.op == OpCode::Popcnt {
        let arg = cx.node(node.a);
        if arg.op == OpCode::Zext {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let p = cx.c_un(UnOp::Popcnt, arg.a)?;
                cx.c_zext(p, node.width)
            })?;
            return super::finish_with(
                r,
                cx,
                PassKind::Casts,
                n,
                e,
                before,
                &[arg.a],
                Fin::FINAL,
                true,
            );
        }
        if node.width <= 64 && arg.op == OpCode::And {
            let pair = match (cx.const_val(arg.a), cx.const_val(arg.b)) {
                (None, Some(k)) => k.to_u64().map(|m| (arg.a, m)),
                (Some(k), None) => k.to_u64().map(|m| (arg.b, m)),
                _ => None,
            };
            if let Some((shifted, mask)) = pair
                && mask != 0
                && cx.node(shifted).op == OpCode::LShr
            {
                let sn = cx.node(shifted);
                if let Some(sh) = cx.const_val(sn.b).and_then(|v| v.to_u64())
                    && sh < 64
                {
                    let tz = mask.trailing_zeros();
                    let lo = sh as u32 + tz;
                    let m_shifted = mask >> tz;
                    let span = 64 - m_shifted.leading_zeros();
                    if lo > 0
                        && span > 0
                        && span < u32::from(node.width)
                        && lo + span <= u32::from(cx.wid(sn.a))
                    {
                        let run = m_shifted == (u64::MAX >> (64 - span));
                        let before = cx.len() as u32;
                        let e = r.build(cx, |cx| {
                            let mut field = cx.c_extract(sn.a, lo as u16, span as u16)?;
                            if !run {
                                let mc = cx.mk_const_u64(span as u16, m_shifted)?;
                                field = cx.c_bin(BinOp::And, field, mc)?;
                            }
                            let p = cx.c_un(UnOp::Popcnt, field)?;
                            cx.c_zext(p, node.width)
                        })?;
                        return super::finish_with(
                            r,
                            cx,
                            PassKind::Casts,
                            n,
                            e,
                            before,
                            &[sn.a],
                            Fin::FINAL,
                            true,
                        );
                    }
                }
            }
        }
        return Ok(Step::Normal(Fin::FINAL));
    }
    if node.op == OpCode::Zext {
        let p = cx.node(node.a);
        if p.op == OpCode::Popcnt {
            let ex = cx.node(p.a);
            if ex.op == OpCode::Extract && ex.b == 0 && cx.wid(ex.a) == node.width {
                let (kb_opt, kfin) = super::known(r, cx, ex.a)?;
                if let Some(kb) = kb_opt {
                    let high = BitVec::un_unchecked(
                        UnOp::Not,
                        &crate::facts::known::low_mask(cx.width_of(n), u32::from(ex.width)),
                    );
                    if BitVec::bin_unchecked(BinOp::And, &kb.known_zero(), &high) == high {
                        let before = cx.len() as u32;
                        let e = r.build(cx, |cx| cx.c_un(UnOp::Popcnt, ex.a))?;
                        match finish(r, cx, PassKind::Casts, n, e, before, &[ex.a], kfin)? {
                            Step::Normal(_) => {}
                            done => return Ok(done),
                        }
                    }
                }
                let mask_bv = crate::facts::known::low_mask(cx.width_of(n), u32::from(ex.width));
                let before = cx.len() as u32;
                let mc = r.build(cx, |cx| cx.mk_const(&mask_bv))?;
                let e = r.build(cx, |cx| {
                    let masked = cx.c_bin(BinOp::And, ex.a, mc)?;
                    cx.c_un(UnOp::Popcnt, masked)
                })?;
                let mut stops = vec![ex.a];
                if mc < before {
                    stops.push(mc);
                }
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Casts,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(_) => {}
                    done => return Ok(done),
                }
            }
        }
        // `zext<U>(extract<0, N>(~x))` / `zext<U>(~extract<0, N>(x))` (`N < wid(x)`) ->
        // `(x_u & low_mask(N)) ^ low_mask(N)` (collapsing to `x ^ low_mask(N)` when high bits are 0).
        let not_trunc = if p.op == OpCode::Extract
            && p.b == 0
            && cx.node(p.a).op == OpCode::Not
            && p.width < cx.wid(cx.node(p.a).a)
        {
            Some((cx.node(p.a).a, p.width))
        } else if p.op == OpCode::Not
            && cx.node(p.a).op == OpCode::Extract
            && cx.node(p.a).b == 0
            && cx.node(p.a).width < cx.wid(cx.node(p.a).a)
        {
            let ex = cx.node(p.a);
            Some((ex.a, ex.width))
        } else {
            None
        };
        if let Some((src, nbits)) = not_trunc {
            let mask_bv = crate::facts::known::low_mask(cx.width_of(n), u32::from(nbits));
            let before = cx.len() as u32;
            let (mc, masked, e) = r.build(cx, |cx| {
                let src_u = match cx.wid(src).cmp(&node.width) {
                    core::cmp::Ordering::Equal => src,
                    core::cmp::Ordering::Greater => cx.c_extract(src, 0, node.width)?,
                    core::cmp::Ordering::Less => cx.c_zext(src, node.width)?,
                };
                let mc = cx.mk_const(&mask_bv)?;
                let masked = cx.c_bin(BinOp::And, src_u, mc)?;
                let e = cx.c_bin(BinOp::Xor, masked, mc)?;
                Ok((mc, masked, e))
            })?;
            super::refresh_uses(r, cx)?;
            let mut stops = vec![src];
            for id in [mc, masked, e] {
                if id < before && is_live(r, id) && !stops.contains(&id) {
                    stops.push(id);
                }
            }
            match super::finish_with(
                r,
                cx,
                PassKind::Casts,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                true,
            )? {
                Step::Normal(f) => declined = declined.and(f),
                done => return Ok(done),
            }
        }
        // `zext<W>(extract<K, N>(x) & M)` / `zext<W>(~extract<K, N>(x) & M)` (`wid(x) == W`, `K > 0`).
        // Single contiguous low-bit runs `M == low_mask(len)` (`!inverted`) fold directly to
        // `zext<W>(extract<K, len>(x))` matching `Shuffle`; non-run or inverted masks become
        // `(x >>u K) & zext<W>(M)` / `~(x >>u K) & zext<W>(M)`.
        if p.op == OpCode::And {
            let (inner, mask_bv) = match (cx.const_val(p.a), cx.const_val(p.b)) {
                (None, Some(m)) => (p.a, Some(m)),
                (Some(m), None) => (p.b, Some(m)),
                _ => (0, None),
            };
            if let Some(mask_bv) = mask_bv {
                let in_node = cx.node(inner);
                // Also match `(trunc<N>(x) ^ C) & M` and `(~trunc<N>(x) ^ C) & M` at `lo == 0`
                // when `wid(x) == W`, widening back to `W` so shared-width linear/MBA passes
                // unify `(x ^ wide_C) & wide_M` with `x` and `~x`.
                let (core_id, xor_bv) = if in_node.op == OpCode::Xor {
                    match (cx.const_val(in_node.a), cx.const_val(in_node.b)) {
                        (None, Some(c)) => (in_node.a, Some(c)),
                        (Some(c), None) => (in_node.b, Some(c)),
                        _ => (inner, None),
                    }
                } else {
                    (inner, None)
                };
                let core_node = cx.node(core_id);
                let (ex_id, inverted) = if core_node.op == OpCode::Not {
                    (core_node.a, true)
                } else if core_node.op == OpCode::Extract
                    && cx.node(core_node.a).op == OpCode::Not
                    && core_node.width < cx.wid(cx.node(core_node.a).a)
                {
                    // `extract<K, N>(~x)`: handle as inverted extract of `x`.
                    (u32::MAX, true)
                } else {
                    (core_id, false)
                };
                let (ex_ok, ex_src, ex_lo, ex_wid) = if ex_id == u32::MAX {
                    let src = cx.node(core_node.a).a;
                    (true, src, core_node.b, core_node.width)
                } else {
                    let ex = cx.node(ex_id);
                    (ex.op == OpCode::Extract, ex.a, ex.b, ex.width)
                };
                if ex_ok
                    && cx.wid(ex_src) == node.width
                    && let Ok(wide_m) = mask_bv.zext(cx.width_of(n))
                {
                    let x = ex_src;
                    let ones = crate::facts::known::count_ones(&mask_bv);
                    let tz = crate::facts::known::trailing_zeros(&mask_bv);
                    let is_single_run = ones > 0
                        && crate::facts::known::bv_lshr(&mask_bv, tz)
                            == crate::facts::known::low_mask(mask_bv.width(), ones);
                    if ex_lo == 0
                        && !matches!(cx.node(x).op, OpCode::Zext | OpCode::Sext)
                        && (inverted || xor_bv.is_some() || !is_single_run || tz > 0)
                    {
                        let single_use_arith = if matches!(
                            cx.node(x).op,
                            OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Neg
                        ) {
                            super::refresh_uses(r, cx)?;
                            r.life.live.uses(x).unwrap_or(0) <= 1
                        } else {
                            false
                        };
                        if !single_use_arith {
                            let wide_xor = xor_bv
                                .and_then(|c| c.zext(cx.width_of(n)).ok())
                                .map(|wc| BitVec::bin_unchecked(BinOp::And, &wc, &wide_m));
                            let before = cx.len() as u32;
                            let e = r.build(cx, |cx| {
                                let mut s = if inverted { cx.c_un(UnOp::Not, x)? } else { x };
                                if let Some(ref wx) = wide_xor
                                    && !wx.is_zero()
                                {
                                    let xc = cx.mk_const(wx)?;
                                    s = cx.c_bin(BinOp::Xor, s, xc)?;
                                }
                                let mc = cx.mk_const(&wide_m)?;
                                cx.c_bin(BinOp::And, s, mc)
                            })?;
                            match finish(r, cx, PassKind::Casts, n, e, before, &[x], Fin::FINAL)? {
                                Step::Normal(f) => declined = declined.and(f),
                                done => return Ok(done),
                            }
                        }
                    } else if ex_lo > 0 && xor_bv.is_none() {
                        if !inverted && is_single_run && tz == 0 && ones < u32::from(ex_wid) {
                            let before = cx.len() as u32;
                            let e = r.build(cx, |cx| {
                                let s = cx.c_extract(x, ex_lo as u16, ones as u16)?;
                                cx.c_zext(s, node.width)
                            })?;
                            match finish(r, cx, PassKind::Casts, n, e, before, &[x], Fin::FINAL)? {
                                Step::Normal(f) => declined = declined.and(f),
                                done => return Ok(done),
                            }
                        } else if inverted || !is_single_run {
                            let k_sh = u64::from(ex_lo);
                            let w_n = cx.width_of(n);
                            let before = cx.len() as u32;
                            let e = r.build(cx, |cx| {
                                let sh = cx.mk_const(&BitVec::wrapping_from_u64(w_n, k_sh))?;
                                let mut s = cx.c_bin(BinOp::LShr, x, sh)?;
                                if inverted {
                                    s = cx.c_un(UnOp::Not, s)?;
                                }
                                let mc = cx.mk_const(&wide_m)?;
                                cx.c_bin(BinOp::And, s, mc)
                            })?;
                            match super::finish_with(
                                r,
                                cx,
                                PassKind::Casts,
                                n,
                                e,
                                before,
                                &[x],
                                Fin::FINAL,
                                true,
                            )? {
                                Step::Normal(f) => declined = declined.and(f),
                                done => return Ok(done),
                            }
                        }
                    }
                }
            }
        }
        // Push `zext<W>` through a narrow no-unsigned-overflow `Add`/`Sub` (e.g.
        // `zext<64>(((zext<36>(x32) ^ K) << 3) + C) -> ((zext<64>(x32) ^ K) << 3) + C`),
        // eliminating redundant intermediate zero-extensions when the DAG strictly shrinks.
        // Prefilter syntactically: pushing `zext` into `a ± b` can only shrink when at least one
        // operand is a constant or directly wraps a `Zext` (avoiding `facts` queries on plain sums).
        let can_merge_zext = |id: u32| -> bool {
            let cn = cx.node(id);
            match cn.op {
                OpCode::Const | OpCode::Zext => true,
                OpCode::Shl | OpCode::LShr | OpCode::And | OpCode::Or | OpCode::Xor => {
                    matches!(cx.node(cn.a).op, OpCode::Zext)
                        || matches!(cx.node(cn.b).op, OpCode::Zext)
                }
                _ => false,
            }
        };
        if matches!(p.op, OpCode::Add | OpCode::Sub) && (can_merge_zext(p.a) || can_merge_zext(p.b))
        {
            let (safe, f_safe) = if p.op == OpCode::Add {
                add_no_uoverflow(r, cx, p.a, p.b)?
            } else {
                sub_no_uborrow(r, cx, p.a, p.b)?
            };
            if safe {
                let w = cx.width_of(n);
                let before = cx.len() as u32;
                let mut stops = Vec::new();
                let mut budget = 16u8;
                let (wa, fa) = widen_nuw_zext(r, cx, p.a, w, 6, &mut budget, &mut stops)?;
                let (wb, fb) = widen_nuw_zext(r, cx, p.b, w, 6, &mut budget, &mut stops)?;
                let bin = if p.op == OpCode::Add {
                    BinOp::Add
                } else {
                    BinOp::Sub
                };
                let e = r.build(cx, |cx| cx.c_bin(bin, wa, wb))?;
                stops.sort_unstable();
                stops.dedup();
                match finish(
                    r,
                    cx,
                    PassKind::Casts,
                    n,
                    e,
                    before,
                    &stops,
                    f_safe.and(fa).and(fb),
                )? {
                    Step::Normal(f) => declined = declined.and(f),
                    done => return Ok(done),
                }
            } else {
                declined = declined.and(f_safe.unchanged());
            }
        }
        return match zext_to_live_wide(r, cx, n)? {
            Step::Normal(f) => Ok(Step::Normal(declined.and(f))),
            done => Ok(done),
        };
    }
    if node.op == OpCode::LShr
        && let Some(sh_bv) = cx.const_val(node.b)
        && let Some(sh) = sh_bv.to_u64()
        && sh > 0
        && sh < u64::from(node.width)
    {
        let an = cx.node(node.a);
        if an.op == OpCode::And {
            let pair = match (cx.const_val(an.a), cx.const_val(an.b)) {
                (None, Some(m)) => Some((an.a, m)),
                (Some(m), None) => Some((an.b, m)),
                _ => None,
            };
            if let Some((x, m)) = pair {
                let m_shifted = BitVec::bin_unchecked(BinOp::LShr, &m, &sh_bv);
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| {
                    let s = cx.c_bin(BinOp::LShr, x, node.b)?;
                    let mc = cx.mk_const(&m_shifted)?;
                    cx.c_bin(BinOp::And, s, mc)
                })?;
                let mut stops = vec![x];
                if node.b < before {
                    stops.push(node.b);
                }
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Casts,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(f) => declined = declined.and(f),
                    done => return Ok(done),
                }
            }
        } else if matches!(an.op, OpCode::Add | OpCode::Sub)
            && (matches!(cx.node(an.a).op, OpCode::Shl | OpCode::LShr)
                || matches!(cx.node(an.b).op, OpCode::Shl | OpCode::LShr))
        {
            // Push `>>u sh` through a no-unsigned-overflow `Add`/`Sub` when the carry/borrow
            // into bit `sh` is provably constant (`((a << k) + C) >>u sh -> (a << (k - sh)) + (C >>u sh)`).
            let sub = an.op == OpCode::Sub;
            let (safe, f_safe) = if sub {
                sub_no_uborrow(r, cx, an.a, an.b)?
            } else {
                add_no_uoverflow(r, cx, an.a, an.b)?
            };
            if safe {
                let (carry, f_carry) = carry_in(r, cx, an.a, an.b, sh as u16, sub)?;
                if let Some(c) = carry {
                    let w = cx.width_of(n);
                    let before = cx.len() as u32;
                    let mut stops = Vec::new();
                    let (sa, f_sa) = lshr_nuw_operand(r, cx, an.a, sh as u32, w, &mut stops)?;
                    let (sb, f_sb) = lshr_nuw_operand(r, cx, an.b, sh as u32, w, &mut stops)?;
                    let bin = if sub { BinOp::Sub } else { BinOp::Add };
                    let mut e = r.build(cx, |cx| cx.c_bin(bin, sa, sb))?;
                    if c != sub {
                        let fix = if c { BinOp::Add } else { BinOp::Sub };
                        e = r.build(cx, |cx| {
                            let one = cx.mk_const(&BitVec::one(w))?;
                            cx.c_bin(fix, e, one)
                        })?;
                    }
                    stops.sort_unstable();
                    stops.dedup();
                    let fin = f_safe.and(f_carry).and(f_sa).and(f_sb);
                    match finish(r, cx, PassKind::Casts, n, e, before, &stops, fin)? {
                        Step::Normal(f) => declined = declined.and(f),
                        done => return Ok(done),
                    }
                } else {
                    declined = declined.and(f_safe.and(f_carry).unchanged());
                }
            } else {
                declined = declined.and(f_safe.unchanged());
            }
        }
    }
    if node.op != OpCode::Extract {
        return Ok(Step::Normal(declined));
    }
    // Truncation of a widened division/remainder over extended (or select-of-extended) operands:
    // `trunc<k>(sdiv_W(sext<W>(a:nw), sext<W>(b:nw))) == trunc<k>(sdiv_nw(a, b))` unconditionally
    // for all `1 <= k <= nw < W` (even at `b == 0` and `(INT_MIN, -1)`!), and likewise for
    // `srem`, `udiv`, `urem`, and `sdiv`/`srem` on `zext<W>` operands.
    if node.b == 0 {
        let an = cx.node(node.a);
        if matches!(
            an.op,
            OpCode::SDiv | OpCode::SRem | OpCode::UDiv | OpCode::URem
        ) && let Some((_, nw_bits)) = ext_hint(cx, an.a).or_else(|| ext_hint(cx, an.b))
            && node.width <= nw_bits
            && nw_bits < an.width
            && let Ok(w) = crate::Width::new(nw_bits)
        {
            let matched = match an.op {
                OpCode::UDiv | OpCode::URem => {
                    let bin = if an.op == OpCode::UDiv {
                        BinOp::UDiv
                    } else {
                        BinOp::URem
                    };
                    match_ext_operand(cx, an.a, OpCode::Zext, w)
                        .zip(match_ext_operand(cx, an.b, OpCode::Zext, w))
                        .map(|(a_op, b_op)| (a_op, b_op, bin))
                }
                OpCode::SDiv | OpCode::SRem => {
                    let (sbin, ubin) = if an.op == OpCode::SDiv {
                        (BinOp::SDiv, BinOp::UDiv)
                    } else {
                        (BinOp::SRem, BinOp::URem)
                    };
                    match_ext_operand(cx, an.a, OpCode::Sext, w)
                        .zip(match_ext_operand(cx, an.b, OpCode::Sext, w))
                        .map(|(a_op, b_op)| (a_op, b_op, sbin))
                        .or_else(|| {
                            match_ext_operand(cx, an.a, OpCode::Zext, w)
                                .zip(match_ext_operand(cx, an.b, OpCode::Zext, w))
                                .map(|(a_op, b_op)| (a_op, b_op, ubin))
                        })
                }
                _ => None,
            };
            if let Some((a_op, b_op, bin)) = matched {
                let before = cx.len() as u32;
                let mut stops = Vec::with_capacity(4);
                let a_low = build_ext_operand(r, cx, a_op, before, &mut stops)?;
                let b_low = build_ext_operand(r, cx, b_op, before, &mut stops)?;
                let e = r.build(cx, |cx| {
                    let low = cx.c_bin(bin, a_low, b_low)?;
                    if node.width == nw_bits {
                        Ok(low)
                    } else {
                        cx.c_extract(low, 0, node.width)
                    }
                })?;
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Casts,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(f) => declined = declined.and(f),
                    done => return Ok(done),
                }
            }
        }
    }
    // Carry-out bit of zero-extended addition (`extract<W, 1>(zext<W2>(x:W) + K)` -> comparison on `x`).
    if node.width == 1 && node.b > 0 {
        let an = cx.node(node.a);
        if an.op == OpCode::Add {
            let zext_const = match (cx.node(an.a).op == OpCode::Zext, cx.const_val(an.b)) {
                (true, Some(k)) if cx.wid(cx.node(an.a).a) == node.b as u16 => {
                    Some((cx.node(an.a).a, k))
                }
                _ => match (cx.const_val(an.a), cx.node(an.b).op == OpCode::Zext) {
                    (Some(k), true) if cx.wid(cx.node(an.b).a) == node.b as u16 => {
                        Some((cx.node(an.b).a, k))
                    }
                    _ => None,
                },
            };
            if let Some((x, k_bv)) = zext_const {
                let wx = cx.width_of(x);
                if let (Ok(k_lo), Ok(k_hi)) =
                    (k_bv.trunc(wx), k_bv.extract(wx.bits(), crate::Width::W1))
                {
                    let k_bit = !k_hi.is_zero();
                    let before = cx.len() as u32;
                    let e = r.build(cx, |cx| {
                        if k_lo.is_zero() {
                            cx.mk_const_u64(1, u64::from(k_bit))
                        } else if k_lo.is_ones() {
                            let z = cx.mk_const(&BitVec::zero(wx))?;
                            cx.c_cmp(
                                if k_bit {
                                    crate::CmpOp::Eq
                                } else {
                                    crate::CmpOp::Ne
                                },
                                x,
                                z,
                            )
                        } else {
                            let nk = cx.mk_const(&BitVec::un_unchecked(UnOp::Not, &k_lo))?;
                            if k_bit {
                                cx.c_cmp(crate::CmpOp::Ule, x, nk)
                            } else {
                                cx.c_cmp(crate::CmpOp::Ult, nk, x)
                            }
                        }
                    })?;
                    match finish(r, cx, PassKind::Casts, n, e, before, &[x], Fin::FINAL)? {
                        Step::Normal(f) => declined = declined.and(f),
                        done => return Ok(done),
                    }
                }
            }
        }
    }
    let before = cx.len() as u32;
    let mut st = Narrow {
        memo: IdMap::default(),
        stops: Vec::new(),
        pushes: 0,
        fin: Fin::FINAL,
        own: Some(n),
        whole: false,
        arms: 0,
    };
    let e = narrow(r, cx, &mut st, node.a, node.b as u16, node.width)?;
    if st.pushes > MAX_PUSHES {
        count(r).atomized += 1;
    }
    let fin = declined.and(st.fin);
    r.explain_with(|| crate::engine::Explanation::Casts {
        source: cx.handle(node.a),
        lo: node.b as u16,
        bits: node.width,
        sign_extended: false,
    });
    finish(r, cx, PassKind::Casts, n, e, before, &st.stops, fin)
}

/// Recognizes a 1-bit predicate `cond` that tests a single bit `j` of some node `src`, returning
/// `Some((src, j, inv))` when `cond == bit_j(src) ^ inv` for all inputs.
fn single_bit_cond(cx: &Context, cond: u32, depth: u8) -> Option<(u32, u16, bool)> {
    if depth == 0 || cx.wid(cond) != 1 {
        return None;
    }
    let n = cx.node(cond);
    match n.op {
        OpCode::Not => {
            let (src, bit, inv) = single_bit_cond(cx, n.a, depth - 1)?;
            Some((src, bit, !inv))
        }
        OpCode::Extract => Some((n.a, n.b as u16, false)),
        OpCode::Ult => {
            let wa = cx.width_of(n.a);
            if cx.const_val(n.b) == Some(BitVec::smin(wa)) {
                Some((n.a, wa.bits() - 1, true))
            } else {
                None
            }
        }
        OpCode::Ule => {
            let wa = cx.width_of(n.a);
            if cx.const_val(n.a) == Some(BitVec::smin(wa)) {
                Some((n.b, wa.bits() - 1, false))
            } else if cx.const_val(n.b) == Some(BitVec::smax(wa)) {
                Some((n.a, wa.bits() - 1, true))
            } else {
                None
            }
        }
        OpCode::Slt => {
            let wa = cx.width_of(n.a);
            if cx.const_val(n.b).is_some_and(|v| v.is_zero()) {
                Some((n.a, wa.bits() - 1, false))
            } else if cx.const_val(n.a).is_some_and(|v| v.is_ones()) {
                Some((n.b, wa.bits() - 1, true))
            } else {
                None
            }
        }
        OpCode::Sle => {
            let wa = cx.width_of(n.a);
            if cx.const_val(n.a).is_some_and(|v| v.is_zero()) {
                Some((n.b, wa.bits() - 1, true))
            } else if cx.const_val(n.b).is_some_and(|v| v.is_ones()) {
                Some((n.a, wa.bits() - 1, false))
            } else {
                None
            }
        }
        OpCode::Eq | OpCode::Ne => {
            let eq_zero = n.op == OpCode::Eq;
            let other = if cx.const_val(n.b).is_some_and(|v| v.is_zero()) {
                n.a
            } else if cx.const_val(n.a).is_some_and(|v| v.is_zero()) {
                n.b
            } else {
                return None;
            };
            let on = cx.node(other);
            match on.op {
                OpCode::Extract if on.width == 1 => Some((on.a, on.b as u16, eq_zero)),
                OpCode::And => {
                    let (src, mask) = match (cx.const_val(on.a), cx.const_val(on.b)) {
                        (None, Some(k)) => (on.a, k),
                        (Some(k), None) => (on.b, k),
                        _ => return None,
                    };
                    if crate::facts::known::count_ones(&mask) == 1 {
                        let bit = crate::facts::known::trailing_zeros(&mask) as u16;
                        Some((src, bit, eq_zero))
                    } else {
                        None
                    }
                }
                OpCode::LShr => {
                    let wx = cx.wid(on.a);
                    if cx.const_val(on.b).and_then(|v| v.to_u64()) == Some(u64::from(wx - 1)) {
                        Some((on.a, wx - 1, eq_zero))
                    } else {
                        None
                    }
                }
                _ if on.width == 1 => {
                    let (src, bit, inv) = single_bit_cond(cx, other, depth - 1)?;
                    Some((src, bit, inv ^ eq_zero))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Recognizes a uniform bit-replicated fill (`0` or `-1`) driven by a single bit `j` of `src`,
/// returning `Some((src, j, inv, select_node))` when every bit of `id` equals `bit_j(src) ^ inv`,
/// with `select_node` naming the matched `Select` if the fill came from one.
fn bit_fill_of(cx: &Context, id: u32, depth: u8) -> Option<(u32, u16, bool, Option<u32>)> {
    if depth == 0 {
        return None;
    }
    let n = cx.node(id);
    match n.op {
        OpCode::Not => {
            let (src, bit, inv, sel) = bit_fill_of(cx, n.a, depth - 1)?;
            Some((src, bit, !inv, sel))
        }
        OpCode::Extract => bit_fill_of(cx, n.a, depth - 1),
        OpCode::Sext => {
            if cx.wid(n.a) == 1 {
                let (src, bit, inv) = single_bit_cond(cx, n.a, depth - 1)?;
                Some((src, bit, inv, None))
            } else {
                bit_fill_of(cx, n.a, depth - 1)
            }
        }
        OpCode::AShr => {
            if cx.const_val(n.b).and_then(|v| v.to_u64()) == Some(u64::from(n.width - 1)) {
                Some((n.a, n.width - 1, false, None))
            } else {
                None
            }
        }
        OpCode::Select => {
            let (t, f) = (cx.const_val(n.b)?, cx.const_val(n.c)?);
            let flip = if t.is_zero() && f.is_ones() {
                true
            } else if t.is_ones() && f.is_zero() {
                false
            } else {
                return None;
            };
            let (src, bit, inv) = single_bit_cond(cx, n.a, depth - 1)?;
            Some((src, bit, inv ^ flip, Some(id)))
        }
        _ => None,
    }
}

/// Returns `Some(b)` if the MSB (sign bit) of `id` is statically constant `b` for all inputs.
fn known_msb(cx: &Context, id: u32, depth: u8) -> Option<bool> {
    let w = cx.wid(id);
    if w == 0 {
        return None;
    }
    let msb_idx = w - 1;
    if let Some(k) = cx.const_val(id) {
        return k.bit(msb_idx);
    }
    if depth == 0 {
        return None;
    }
    let n = cx.node(id);
    match n.op {
        OpCode::Not => known_msb(cx, n.a, depth - 1).map(|b| !b),
        OpCode::And => {
            if let Some(k) = cx.const_val(n.a).or_else(|| cx.const_val(n.b))
                && k.bit(msb_idx) == Some(false)
            {
                return Some(false);
            }
            match (known_msb(cx, n.a, depth - 1), known_msb(cx, n.b, depth - 1)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            }
        }
        OpCode::Or => {
            if let Some(k) = cx.const_val(n.a).or_else(|| cx.const_val(n.b))
                && k.bit(msb_idx) == Some(true)
            {
                return Some(true);
            }
            match (known_msb(cx, n.a, depth - 1), known_msb(cx, n.b, depth - 1)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            }
        }
        OpCode::Xor => Some(known_msb(cx, n.a, depth - 1)? ^ known_msb(cx, n.b, depth - 1)?),
        OpCode::Zext if w > cx.wid(n.a) => Some(false),
        OpCode::Sext | OpCode::AShr | OpCode::Concat => known_msb(cx, n.a, depth - 1),
        OpCode::LShr => cx
            .const_val(n.b)
            .and_then(|s| (!s.is_zero()).then_some(false)),
        OpCode::Select => {
            let a = known_msb(cx, n.b, depth - 1)?;
            let b = known_msb(cx, n.c, depth - 1)?;
            (a == b).then_some(a)
        }
        _ => None,
    }
}

/// Returns `Some(true)` if `msb(y) == msb(x)` for all inputs, `Some(false)` if
/// `msb(y) == !msb(x)` for all inputs, or `None` if no structural relation is known.
fn sign_rel(cx: &Context, y: u32, x: u32, depth: u8) -> Option<bool> {
    if cx.wid(y) == 0 || cx.wid(x) == 0 {
        return None;
    }
    let peel = |mut id: u32| -> (u32, bool) {
        let mut flip = false;
        let msb_idx = cx.wid(id) - 1;
        for _ in 0..8 {
            let n = cx.node(id);
            match n.op {
                OpCode::Not => {
                    flip = !flip;
                    id = n.a;
                }
                OpCode::Xor => match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) => {
                        if k.bit(msb_idx) == Some(true) {
                            flip = !flip;
                        }
                        id = n.a;
                    }
                    (Some(k), None) => {
                        if k.bit(msb_idx) == Some(true) {
                            flip = !flip;
                        }
                        id = n.b;
                    }
                    _ => break,
                },
                OpCode::And => match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) if k.bit(msb_idx) == Some(true) => id = n.a,
                    (Some(k), None) if k.bit(msb_idx) == Some(true) => id = n.b,
                    _ => break,
                },
                OpCode::Or => match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) if k.bit(msb_idx) == Some(false) => id = n.a,
                    (Some(k), None) if k.bit(msb_idx) == Some(false) => id = n.b,
                    _ => break,
                },
                _ => break,
            }
        }
        (id, flip)
    };
    let (y, fy) = peel(y);
    let (x, fx) = peel(x);
    let flip = fy ^ fx;
    if y == x {
        return Some(!flip);
    }
    if let (Some(my), Some(mx)) = (known_msb(cx, y, depth), known_msb(cx, x, depth)) {
        return Some((my == mx) ^ flip);
    }
    if depth == 0 {
        return None;
    }
    let (ny, nx) = (cx.node(y), cx.node(x));
    if ny.op == OpCode::Select && nx.op == OpCode::Select {
        let arms = if ny.a == nx.a {
            Some(((ny.b, nx.b), (ny.c, nx.c)))
        } else if super::bitwise::complementary_conds(cx, ny.a, nx.a) {
            Some(((ny.b, nx.c), (ny.c, nx.b)))
        } else {
            None
        };
        if let Some(((yt, xt), (yf, xf))) = arms {
            let rt = sign_rel(cx, yt, xt, depth - 1)?;
            let rf = sign_rel(cx, yf, xf, depth - 1)?;
            if rt == rf {
                return Some(rt ^ flip);
            }
        }
    }
    if ny.op == OpCode::Select
        && let Some(rt) = sign_rel(cx, ny.b, x, depth - 1)
        && sign_rel(cx, ny.c, x, depth - 1) == Some(rt)
    {
        return Some(rt ^ flip);
    }
    if nx.op == OpCode::Select
        && let Some(rt) = sign_rel(cx, y, nx.b, depth - 1)
        && sign_rel(cx, y, nx.c, depth - 1) == Some(rt)
    {
        return Some(rt ^ flip);
    }
    None
}

/// Whether bit `bit` of `src` is identical to the sign bit (MSB) of `target`.
fn sign_bit_matches(cx: &Context, src: u32, bit: u16, target: u32) -> bool {
    let wt = cx.wid(target);
    if src == target && bit + 1 == wt {
        return true;
    }
    let tn = cx.node(target);
    if tn.op == OpCode::Extract && tn.a == src && u32::from(bit) + 1 == tn.b + u32::from(tn.width) {
        return true;
    }
    let sn = cx.node(src);
    sn.op == OpCode::Extract && sn.a == target && sn.b + u32::from(bit) + 1 == u32::from(wt)
}

/// Whether `bit_j(src) ^ inv == msb(target)` for all inputs.
fn sign_bit_matches_inv(cx: &Context, src: u32, bit: u16, inv: bool, target: u32) -> bool {
    if !inv && sign_bit_matches(cx, src, bit, target) {
        return true;
    }
    bit + 1 == cx.wid(src) && sign_rel(cx, src, target, 4) == Some(!inv)
}

/// Rewrites `concat(sign_fill(x), x)` to `sext(x)`, `concat(sign_fill(x), concat(x, 0:s))` to
/// `sext(x) << s`, and `concat(sign_fill(x), concat(x, tail))` to `concat(sext(x), tail)` when
/// strictly smaller, eliminating select/comparison-encoded sign extensions.
fn concat_sign_extend(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let w = node.width;
    let lo = node.b;
    if let Some((src, bit, inv, sel)) = bit_fill_of(cx, node.a, 8) {
        let direct = sign_bit_matches_inv(cx, src, bit, inv, lo);
        let ln = cx.node(lo);
        let split =
            !direct && ln.op == OpCode::Concat && sign_bit_matches_inv(cx, src, bit, inv, ln.a);
        if direct || split {
            // If the fill comes from a `Select` that is shared with other consumers, rewriting this
            // `concat` cannot eliminate the select and may break downstream sharing.
            let shared_sel = if let Some(sel_id) = sel {
                super::refresh_uses(r, cx)?;
                r.life.live.uses(sel_id).is_some_and(|u| u > 1)
            } else {
                false
            };
            if !shared_sel {
                if direct {
                    let before = cx.len() as u32;
                    let e = r.build(cx, |cx| cx.c_sext(lo, w))?;
                    return match finish(r, cx, PassKind::Casts, n, e, before, &[lo], Fin::FINAL)? {
                        Step::Normal(_) => Ok(None),
                        done => Ok(Some(done)),
                    };
                }
                let mid = ln.a;
                let tail = ln.b;
                let s = cx.wid(tail);
                let before = cx.len() as u32;
                if cx.const_val(tail).is_some_and(|v| v.is_zero()) {
                    let e = r.build(cx, |cx| {
                        let ext = cx.c_sext(mid, w)?;
                        let sh = cx.mk_const_u64(w, u64::from(s))?;
                        cx.c_bin(BinOp::Shl, ext, sh)
                    })?;
                    return match finish(r, cx, PassKind::Casts, n, e, before, &[mid], Fin::FINAL)? {
                        Step::Normal(_) => Ok(None),
                        done => Ok(Some(done)),
                    };
                }
                let ext_w = w - s;
                let e = r.build(cx, |cx| {
                    let ext = cx.c_sext(mid, ext_w)?;
                    cx.c_concat(ext, tail)
                })?;
                return match finish(
                    r,
                    cx,
                    PassKind::Casts,
                    n,
                    e,
                    before,
                    &[mid, tail],
                    Fin::FINAL,
                )? {
                    Step::Normal(_) => Ok(None),
                    done => Ok(Some(done)),
                };
            }
            return Ok(None);
        }
    }
    // Offset-shifted select-encoded sign extension:
    // `concat(select(sign(lo), K_neg, K_pos), lo)` (also through `extract`):
    // - `K_neg == ~K_pos` -> `sext<W>(lo) ^ (zext<W>(K_pos) << |lo|)`
    // - `K_neg == K_pos - 1` -> `sext<W>(lo) + (zext<W>(K_pos) << |lo|)`
    if let Some((cond, kt, kf)) = const_select_arms(cx, node.a, 2) {
        let (word, bit, negative) = crate::expr::field::bit_literal(cx, cond);
        if sign_bit_matches(cx, word, bit, lo) {
            let (k_neg, k_pos) = if negative { (kt, kf) } else { (kf, kt) };
            let hi_w = k_pos.width();
            let is_xor = k_neg == crate::facts::known::bv_not(&k_pos);
            let is_add =
                !is_xor && BitVec::bin_unchecked(BinOp::Sub, &k_pos, &BitVec::one(hi_w)) == k_neg;
            if is_xor || is_add {
                let w_ty = cx.width_of(n);
                let k_bits = cx.wid(lo);
                if let Ok(hi_ext) = k_pos.zext(w_ty) {
                    let shifted = crate::facts::known::bv_shl(&hi_ext, u32::from(k_bits));
                    let before = cx.len() as u32;
                    let e = r.build(cx, |cx| {
                        let s = cx.c_sext(lo, w)?;
                        if shifted.is_zero() {
                            Ok(s)
                        } else {
                            let c = cx.mk_const(&shifted)?;
                            cx.c_bin(if is_xor { BinOp::Xor } else { BinOp::Add }, s, c)
                        }
                    })?;
                    return match super::finish_with(
                        r,
                        cx,
                        PassKind::Casts,
                        n,
                        e,
                        before,
                        &[lo],
                        Fin::FINAL,
                        true,
                    )? {
                        Step::Normal(_) => Ok(None),
                        done => Ok(Some(done)),
                    };
                }
            }
        }
    }
    Ok(None)
}

#[cfg(all(test, feature = "prove"))]
mod extra_tests {
    use crate::{Context, ParseOptions, Width};

    #[test]
    fn casts_hoists_select_and_narrows_live_wide() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        for text in [
            // Shallow 1-level hoist through shared-op arms
            "let c = k == 0; select(c, (a & b) >>u 10, (d & e) >>u 10) == (select(c, a & b, d & e) >>u 10)",
            // Live-select binary decomposition: select(c, a ^ b, K) == select(c, a, K) ^ select(c, b, 0)
            "let c = k == 0; let s1 = select(c, a, 0x123456789abcdef0:64); let s2 = select(c, b, 0:64); \
             (select(c, a ^ b, 0x123456789abcdef0:64) + s1 + s2) == ((s1 ^ s2) + s1 + s2)",
            // narrow_to_live_wide unifies trunc<32>(x) + C with trunc<32>(x + zext<64>(C))
            "let w = x + 0xba7ea0cf; let n = trunc<32>(x) + 0xba7ea0cf; \
             (extract<16, 1>(n) == extract<16, 1>(w)) & (extract<0, 1>(w) == extract<0, 1>(w))",
            // zext_to_live_wide unifies zext<64>(trunc<32>(x)) and shifted narrow ops with live masked wide terms
            "let m = x & 0xffffffff; (zext<64>(trunc<32>(x)) ^ m) + m == m",
            "let s = (x & 0xffffffff) >>u 5; (zext<64>(trunc<32>(x) >>u 5) ^ s) + s == s",
        ] {
            let e = cx.parse(text, &opt).unwrap();
            let out = crate::prove::valid_under_with(&mut cx, e, None, &cfg, &prover).unwrap();
            assert!(
                matches!(out, crate::prove::Outcome::Proved(_)),
                "expected Proved for {text}, got {out:?}"
            );
        }
    }

    #[test]
    fn casts_rejects_unsound_select_and_trunc_identities() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        for text in [
            // Non-zero false arm does NOT satisfy K ^ 1 == K
            "let c = k == 0; let s1 = select(c, a, 0x1234:64); let s2 = select(c, b, 1:64); \
             select(c, a ^ b, 0x1234:64) == (s1 ^ s2)",
            // Different low 32-bit constants
            "trunc<32>(x) + 0x1234 == trunc<32>(x + 0x1235)",
            // Unmasked wide right-shift leaks bits >= 32, so zext<64>(trunc<32>(x) >>u 5) != x >>u 5
            "zext<64>(trunc<32>(x) >>u 5) == (x >>u 5)",
        ] {
            let e = cx.parse(text, &opt).unwrap();
            let out = crate::prove::valid_under_with(&mut cx, e, None, &cfg, &prover).unwrap();
            assert!(
                matches!(out, crate::prove::Outcome::Refuted(_)),
                "expected Refuted for {text}, got {out:?}"
            );
        }
    }

    #[test]
    fn concat_sign_extend_collapses_select_fill_and_respects_sharing() {
        use crate::engine::{Budget, Engine, Run, Strategy};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let o32 = ParseOptions::width(Width::W32);

        // 1. Shifted select-encoded sign extension collapses to `sext<64>(x) << 5` (no `select`).
        let mut cx = Context::new();
        let shifted = cx
            .parse(
                "concat(select(x <u 0x80000000:32, 0:27, -1:27), concat(x, 0:5))",
                &o32,
            )
            .unwrap();
        let (out_sh, deriv_sh) = engine
            .derive(
                &mut cx,
                shifted,
                Run::default().with_per_call(Budget::fuel(1 << 13)),
            )
            .unwrap();
        let rendered_sh = cx.display(out_sh.expr).to_string();
        assert!(
            !rendered_sh.contains("select") && rendered_sh.contains("sext"),
            "expected select-free sext shift, got: {rendered_sh}"
        );
        let rep_sh = deriv_sh.check(&crate::prove::Config::default()).unwrap();
        assert!(
            rep_sh.certified() && rep_sh.unproved.is_empty(),
            "{rep_sh:?}"
        );

        // 2. Direct select-encoded sign extension collapses to `sext<64>(x)`.
        let direct = cx
            .parse("concat(select(x <u 0x80000000:32, 0:32, -1:32), x)", &o32)
            .unwrap();
        let (out_dir, deriv_dir) = engine
            .derive(
                &mut cx,
                direct,
                Run::default().with_per_call(Budget::fuel(1 << 13)),
            )
            .unwrap();
        let rendered_dir = cx.display(out_dir.expr).to_string();
        assert_eq!(rendered_dir, "sext<64>(x)");
        let rep_dir = deriv_dir.check(&crate::prove::Config::default()).unwrap();
        assert!(
            rep_dir.certified() && rep_dir.unproved.is_empty(),
            "{rep_dir:?}"
        );
    }

    #[test]
    fn casts_broadcast_slice_and_dual_rot_coalescing() {
        let engine = crate::engine::Engine::standard();
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        let mut cx = Context::new();
        let x32 = cx.symbol("x", Width::W32).unwrap();
        let x128 = cx.zext(x32, Width::W128).unwrap();

        // 1. Shifted broadcast multiplier: k = (1 << 4) | (1 << 36), non-overlapping for 32-bit x.
        let k_sh = cx
            .constant_u128(Width::W128, (1u128 << 4) | (1u128 << 36))
            .unwrap();
        let prod_sh = cx.mul(x128, k_sh).unwrap();
        let lane = cx.extract(prod_sh, 36, Width::W8).unwrap();
        let lane_out = engine.simplify(&mut cx, lane).unwrap().expr;
        let expected_lane = cx.extract(x32, 0, Width::W8).unwrap();
        assert_eq!(lane_out, expected_lane);

        // Slice strictly below lowest set bit folds to zero.
        let zero_slice = cx.extract(prod_sh, 0, Width::W4).unwrap();
        let zero_out = engine.simplify(&mut cx, zero_slice).unwrap().expr;
        assert_eq!(zero_out, cx.constant_u64(Width::W4, 0).unwrap());

        // 2. Soundness guard: overlapping lanes (spacing 16 < width(x)=32) must stay equivalent!
        let k_ov = cx
            .constant_u128(Width::W128, (1u128 << 0) | (1u128 << 16))
            .unwrap();
        let prod_ov = cx.mul(x128, k_ov).unwrap();
        let ov_slice = cx.extract(prod_ov, 16, Width::W8).unwrap();
        let ov_out = engine.simplify(&mut cx, ov_slice).unwrap().expr;
        let eq_ov = cx.eq(ov_slice, ov_out).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq_ov, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        assert_ne!(ov_out, expected_lane);

        // 3. Nibble-assembled partial rotl32(a ^ b, 16) coalesces via `casts::rejoined`.
        let opt32 = ParseOptions::width(Width::W32);
        let nib_rot = cx
            .parse(
                "concat(\
                    concat(extract<4, 4>(a) ^ extract<4, 4>(b), extract<0, 4>(a) ^ extract<0, 4>(b)), \
                    concat(\
                        concat(extract<28, 4>(a) ^ extract<28, 4>(b), extract<24, 4>(a) ^ extract<24, 4>(b)), \
                        concat(extract<20, 4>(a) ^ extract<20, 4>(b), extract<16, 4>(a) ^ extract<16, 4>(b))))",
                &opt32,
            )
            .unwrap();
        let rot_out = engine.simplify(&mut cx, nib_rot).unwrap().expr;
        let eq_rot = cx.eq(nib_rot, rot_out).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq_rot, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        let rendered = cx.display(rot_out).to_string();
        assert!(
            rendered.contains("rotl") || rendered.contains("rotr"),
            "expected nibble-assembled XOR rotation to coalesce into rotl/rotr, got `{rendered}`"
        );
    }

    #[test]
    fn casts_obfuscated_sext_idioms_and_soundness() {
        use crate::engine::{Budget, Engine, Run, Strategy};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        let o32 = ParseOptions::width(Width::W32);

        // Positive idioms: all simplify cleanly to `sext<32>(v)` (or `sext<32>(v) + K` / `^ K`)
        // without leaving `select` or obfuscation masks behind.
        for (input, expected) in [
            (
                "(zext<32>(v:8) | select(-128 <=u v, 0x5e236100:32, 0x5e236200)) + 0xa1dc9e00",
                "sext<32>(v)",
            ),
            (
                "zext<32>(v:8) ^ select(v <u -128, 0:32, -256)",
                "sext<32>(v)",
            ),
            ("(zext<32>(v:8) - 128 & 255) - 128", "sext<32>(v)"),
            ("zext<32>(v:8) - 128 ^ -128", "sext<32>(v)"),
            (
                "(zext<32>(v:8) ^ 213) + select(-128 <=u v, 0x40612fd5:32, 0xbf9ed0d5) + 0x7fffff2b ^ 0x3f9ed0d5",
                "sext<32>(v)",
            ),
            (
                "(select(-128 <=u v:8, 0x95e2361:32, 0x95e2362) << 8 | zext<32>(v)) + 0xa1dc9e00",
                "sext<32>(v)",
            ),
            (
                "concat(trunc<24>(select(-128 <=u v:8, 0x95e2361:32, 0x95e2362)), v) + 0xa1dc9e00",
                "sext<32>(v)",
            ),
            ("zext<32>(v:8) | (sext<32>(-128 <=u v) << 8)", "sext<32>(v)"),
            (
                "zext<32>(v:8) | select(-128 <=u v, 0x7fffff00:32, 0x80000000)",
                "sext<32>(v) ^ 0x80000000",
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(input, &o32).unwrap();
            let (out, deriv) = engine
                .derive(
                    &mut cx,
                    e,
                    Run::default().with_per_call(Budget::fuel(1 << 14)),
                )
                .unwrap();
            let rendered = cx.display(out.expr).to_string();
            assert_eq!(rendered, expected, "input: {input}");
            let rep = deriv.check(&cfg).unwrap();
            assert!(
                rep.certified() && rep.unproved.is_empty(),
                "{input}: {rep:?}"
            );
        }

        // Width edge cases: k=1 -> W=8, k=7 -> W=8, k=64 -> W=128, k=127 -> W=128.
        let o128 = ParseOptions::width(Width::W128);
        for (opt, input, expected) in [
            (
                ParseOptions::width(Width::W8),
                "zext<8>(b:1) | select(b, 0x10:8, 0x12)",
                "18 - zext<8>(b)",
            ),
            (
                ParseOptions::width(Width::W16),
                "concat(select(x:7 <s 0, 0x154:9, 0x155:9), x)",
                "sext<16>(x) - 21888",
            ),
            (
                o128.clone(),
                "(zext<128>(x:64) - 0x8000000000000000:128) ^ 0xffffffffffffffff8000000000000000:128",
                "sext<128>(x)",
            ),
            (
                o128,
                "(zext<128>(x:127) - 0x40000000000000000000000000000000:128) ^ 0xc0000000000000000000000000000000:128",
                "sext<128>(x)",
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(input, &opt).unwrap();
            let (out, _) = engine
                .derive(
                    &mut cx,
                    e,
                    Run::default().with_per_call(Budget::fuel(1 << 14)),
                )
                .unwrap();
            let eq = cx.eq(e, out.expr).unwrap();
            assert!(
                matches!(
                    crate::prove::valid_under_with(&mut cx, eq, None, &cfg, &prover).unwrap(),
                    crate::prove::Outcome::Proved(_)
                ),
                "unsound rewrite for {input} -> {}",
                cx.display(out.expr)
            );
            assert_eq!(cx.display(out.expr).to_string(), expected, "input: {input}");
        }

        // Unsound near-misses must NOT be falsely rewritten to `sext`:
        // low bits nonzero on OR, wrong difference, wrong sign bit.
        for bad in [
            "(zext<32>(v:8) | select(-128 <=u v, 0x5e236101:32, 0x5e236201)) == (sext<32>(v) + 0x5e236201)",
            "(zext<32>(v:8) | select(-128 <=u v, 0x5e236000:32, 0x5e236200)) == (sext<32>(v) + 0x5e236200)",
            "(zext<32>(v:8) ^ select(-128 <=u v, 0x5e236101:32, 0x5e236201)) == (sext<32>(v) + 0x5e236201)",
            "(zext<32>(v:8) - 64 ^ -64) == sext<32>(v)",
        ] {
            let mut cx = Context::new();
            let e = cx.parse(bad, &o32).unwrap();
            let out = crate::prove::valid_under_with(&mut cx, e, None, &cfg, &prover).unwrap();
            assert!(
                matches!(out, crate::prove::Outcome::Refuted(_)),
                "expected Refuted for {bad}, got {out:?}"
            );
        }
    }

    #[test]
    fn casts_obfuscated_concat_sext_and_narrow_select_div_rem() {
        use crate::engine::{Budget, Engine, Run, Strategy};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        let o64 = ParseOptions::width(Width::W64);

        // 1. Direct XOR-obfuscated sign fill collapses to `sext<128>(x)`.
        let mut cx = Context::new();
        let e1 = cx
            .parse(
                "concat(select(0 <=s (x ^ 0xc6da4efd7b3baf58), -1, 0), x)",
                &o64,
            )
            .unwrap();
        let out1 = engine
            .run(
                &mut cx,
                &[e1],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap()
            .roots[0]
            .expr;
        assert_eq!(cx.display(out1).to_string(), "sext<128>(x)");
        let eq1 = cx.eq(e1, out1).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq1, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));

        // 2. Two-arm Select-paired sign fill from 376fda41 collapses to `sext<128>(lo)`.
        let mut cx = Context::new();
        let e2 = cx
            .parse(
                "let %3 = v128:64 & 0x4b06e00085f14030; \
                 let %4 = x ^ 0xc6da4efd7b3baf58; \
                 let %5 = select(c:1, %3, %4); \
                 let %6 = select(c, %3 ^ 0x8fd2780b52b80c8, %4) ^ 0xc6da4efd7b3baf58; \
                 concat(select(0 <=s %5, -1, 0), %6)",
                &o64,
            )
            .unwrap();
        let out2 = engine
            .run(
                &mut cx,
                &[e2],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap()
            .roots[0]
            .expr;
        let rendered2 = cx.display(out2).to_string();
        assert!(
            rendered2.starts_with("sext<128>(") && !rendered2.contains("concat"),
            "expected sext<128>(...), got: {rendered2}"
        );
        let eq2 = cx.eq(e2, out2).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq2, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));

        // 3. `trunc<64>(srem(sext<128>(a), select(b == 0, 1:128, sext<128>(b))))` narrows to 64-bit.
        let mut cx = Context::new();
        let e3 = cx
            .parse(
                "trunc<64>(srem(sext<128>(a), select(b == 0, 1:128, sext<128>(b))))",
                &o64,
            )
            .unwrap();
        let out3 = engine
            .run(
                &mut cx,
                &[e3],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap()
            .roots[0]
            .expr;
        assert_eq!(
            cx.display(out3).to_string(),
            "srem(a, select(b == 0, 1, b))"
        );
        let eq3 = cx.eq(e3, out3).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq3, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));

        // 4. `trunc<64>(sdiv(sext<128>(a), select(b == 0, 1:128, sext<128>(b))))` narrows
        // unconditionally (even for `a = INT64_MIN, b = -1`), whereas un-truncated `sdiv` stays
        // sound when `b` may be `-1`.
        let mut cx = Context::new();
        let e4 = cx
            .parse(
                "trunc<64>(sdiv(sext<128>(a), select(b == 0, 1:128, sext<128>(b))))",
                &o64,
            )
            .unwrap();
        let out4 = engine
            .run(
                &mut cx,
                &[e4],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap()
            .roots[0]
            .expr;
        assert_eq!(
            cx.display(out4).to_string(),
            "sdiv(a, select(b == 0, 1, b))"
        );
        let eq4 = cx.eq(e4, out4).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq4, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));

        // 5. Soundness guard: wrong MSB polarity (`0x46da...` has MSB 0) must NOT collapse to sext.
        let mut cx = Context::new();
        let bad = cx
            .parse(
                "concat(select(0 <=s (x ^ 0x46da4efd7b3baf58), -1, 0), x) == sext<128>(x)",
                &o64,
            )
            .unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, bad, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Refuted(_)
        ));

        // 6. End-to-end 0x180079500 expressions (`fc7840000a`, `88273c56b6`, `374f711797`):
        // all obfuscated `rotl`, 128-bit `concat`/`sext`, and upper-half `extract<32..39>` vanish.
        for (label, input, forbidden) in [
            (
                "fc7840000a",
                "let %0 = v719:64 * 1000;\n\
                 let %1 = 0x100000000 <=u %0 | v142:64;\n\
                 let %2 = v142 <s 1;\n\
                 let %3 = v128:64 & 0x4b06e00085f14030;\n\
                 let %4 = select(%1, %0 ^ 0xc6da4efd7b3baf58, %3);\n\
                 select(%1 | %2, select(%2, 0xcd7bd77855029425, trunc<64>(sdiv(concat(select(0 <=s %4, ~(rotl(%4, 51) & 0x4000000000000), 0), select(%1, %0, %3 ^ 0xce27697dce102f90)), select(v142 == 0, 1, sext<128>(v142)))) + 0xcd7bd77855029425), udiv(%0 & 0xffffffff, v142 & 0xffffffff) + 0xcd7bd77855029425) + 0x32842887aafd6bdb",
                &["rotl", "concat", "sext<128>", "v128", "0xcd7bd77855029425"][..],
            ),
            (
                "88273c56b6",
                "let %0 = v719:64 * 1000 | v142:64;\n\
                 let %1 = %0 <u 0x100000000;\n\
                 let %2 = extract<32, 8>(%0);\n\
                 select(%1, (zext<64>(~(%2 >>u 7 ^ extract<37, 8>(%0) ^ extract<33, 8>(%0) ^ extract<34, 8>(%0) ^ extract<35, 8>(%0) ^ %2 ^ extract<36, 8>(%0) ^ %2 >>u 6)) << 2 & 4 | (v19:64 & 0x3c7300 | %0 >>u 31 & 1 | zext<64>(%1) << 6)) + 0xcd700ca610029ae1, (v381:64 + 0x3100000000000000 ^ 0x4b9482f583ad92d8 | 0xa28012000624c604) & 0xf7ef9ece6f3ff79e) + 0x328ff359effd6521",
                &[
                    "extract<32",
                    "extract<33",
                    "extract<34",
                    "extract<35",
                    "extract<36",
                    "extract<37",
                ][..],
            ),
            (
                "374f711797",
                "let %0 = v719:64 * 1000;\n\
                 let %1 = %0 | v142:64;\n\
                 let %2 = trunc<32>(v142);\n\
                 let %3 = 0x100000000 <=u %1;\n\
                 let %4 = %0 ^ 0xc6da4efd7b3baf58;\n\
                 let %5 = select(%3, %4, v128:64 & 0x4b06e00085f14030);\n\
                 select((%1 <u 0x100000000) & (1 <=s v142), zext<64>(urem(trunc<32>(v719) * 1000, select(%2 == 0, 1, %2))) ^ 0xc1619664b12b713, select(v142 <s 1, 0xc1619664b12b713, select(v142 == -1, 0, trunc<64>(srem(zext<128>(select(0 <=s %5, ~(rotl(%5, 51) & 0x4000000000000), 0)) << 64 | zext<128>(select(%3, %4, ~((v128 ^ 0x4733cbd938dce934) & 0xff06e8668ff57035) & 0x4bffe780b5fbc0f8) ^ 0xc6da4efd7b3baf58), select(v142 == 0, 1, sext<128>(v142))))) ^ 0xc1619664b12b713))",
                &["rotl", "concat", "sext<128>", "v128"][..],
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(input, &o64).unwrap();
            let out = engine
                .run(
                    &mut cx,
                    &[e],
                    Run::default().with_per_call(Budget::fuel(1 << 16)),
                )
                .unwrap()
                .roots[0]
                .expr;
            let rendered = cx.display(out).to_string();
            for bad in forbidden {
                assert!(
                    !rendered.contains(bad),
                    "[{label}] unexpected `{bad}` left in output:\n{rendered}"
                );
            }
        }
    }
}

#[cfg(test)]
mod slice_word_tests {
    use crate::engine::{Budget, Engine, Run, Strategy};
    use crate::{BitVec, Context, ParseOptions, Width};

    /// Simplifies `text` with the deobfuscation strategy; the result rendered, after checking
    /// it agrees with `text` at boundary and pseudo-random values of every symbol.
    fn simplified(text: &str) -> String {
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let mut cx = Context::new();
        let e = cx.parse(text, &ParseOptions::width(Width::W64)).unwrap();
        let out = engine
            .run(
                &mut cx,
                &[e],
                Run::default().with_per_call(Budget::fuel(1 << 15)),
            )
            .unwrap();
        let got = out.roots[0].expr;
        let rendered = cx.display(got).to_string();
        let mut s = 0x2545_f491_4f6c_dd1du64;
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        let boundary = [
            0,
            u64::MAX,
            1,
            0x8000_0000_0000_0000,
            0x8000_0010_0000_0000,
            0x7fff_ffef_ffff_ffff,
            0xff,
            0x0000_000f_ffff_ffff,
        ];
        let points: Vec<(u64, u64)> = boundary
            .iter()
            .flat_map(|&a| boundary.iter().map(move |&b| (a, b)))
            .chain((0..64).map(|_| (next(), next())))
            .collect();
        for (av, bv) in points {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let first = matches!(k, crate::SymbolKey::Str(s) if s.as_ref() == "a");
                Some(BitVec::wrapping_from_u64(w, if first { av } else { bv }))
            });
            let vals = cx.eval(&[e, got], &env).unwrap();
            assert_eq!(
                vals[0], vals[1],
                "{text}: mismatch at a={av:#x}, b={bv:#x}: {rendered}"
            );
        }
        rendered
    }

    #[test]
    fn concat_read_slice_by_slice_is_the_word() {
        // The mask test is bit 36 of `y & (y >>u 27)`, the low half its other bits: the
        // `concat` is that word, and `~(y & y >>u 27) & (y | y >>u 27)` is `y ^ y >>u 27`.
        let y = "let y = (a ^ a >>u 30) * 0xbf58476d1ce4e5b9;";
        let word = simplified(&format!(
            "{y} ~zext<64>(concat(y & 0x8000001000000000 == 0x8000001000000000, \
             trunc<36>(y) & extract<27, 36>(y))) & (y | y >>u 27)"
        ));
        assert!(
            word.ends_with(";\n%0 ^ %0 >>u 27") && word.matches('\n').count() == 1,
            "{word}"
        );
        // Near misses: the test reads bit 37 (not bit 63), or wants a bit clear; neither is the
        // word's bit 36, and nothing folds them into it.
        for text in [
            "~zext<64>(concat(a & 0x2000001000000000 == 0x2000001000000000, \
             trunc<36>(a) & extract<27, 36>(a))) & (a | a >>u 27)",
            "~zext<64>(concat(a & 0x8000001000000000 == 0x8000000000000000, \
             trunc<36>(a) & extract<27, 36>(a))) & (a | a >>u 27)",
        ] {
            assert_ne!(simplified(text), "a ^ a >>u 27");
        }
    }

    #[test]
    fn bitwise_of_concats_splits_and_low_product_reads_the_wide_one() {
        // Every reader of the 128-bit value reads within one half: the halves are words of
        // their own, and the low byte of each product the existing 64-bit one.
        let text = "let p = (a ^ a >>u 30) * 0xbf58476d1ce4e5b9; \
                    let q = (b ^ b >>u 30) * 0xbf58476d1ce4e5b9; \
                    let v = concat(p >>u 27, q >>u 27) ^ concat(p, q); \
                    zext<64>(concat(extract<64, 8>(v) * -21 ^ extract<31, 8>(extract<64, 64>(v) * 0x94d049bb133111eb), \
                    trunc<8>(v) * -21 ^ extract<31, 8>(trunc<64>(v) * 0x94d049bb133111eb)))";
        let out = simplified(text);
        assert!(
            !out.contains("concat(p") && !out.contains("* -21") && !out.contains("extract<64"),
            "{out}"
        );
        assert_eq!(out.matches("0x94d049bb133111eb").count(), 2, "{out}");
        // The low byte of a product by a constant with another low byte stays its own product.
        let near = simplified(
            "let t = a ^ a >>u 27; trunc<8>(t) * -22 ^ extract<31, 8>(t * 0x94d049bb133111eb)",
        );
        assert!(near.contains("* -22"), "{near}");
        let folded = simplified(
            "let t = a ^ a >>u 27; trunc<8>(t) * -21 ^ extract<31, 8>(t * 0x94d049bb133111eb)",
        );
        assert_eq!(
            folded,
            "let %0 = (a >>u 27 ^ a) * 0x94d049bb133111eb;\ntrunc<8>(%0) ^ extract<31, 8>(%0)"
        );
    }
}
