//! Byte-zero predicates. A borrowing subtraction can set additional flags above
//! a zero byte, but the first set flag always identifies a genuine zero.

use super::{
    BinOp, BitVec, CmpOp, Context, Counter, Fin, OpCode, PassKind, Runner, Step, Stop, UnOp, Width,
    finish,
};

fn splat(w: Width, byte: u8) -> BitVec {
    let word = u64::from(byte) * 0x0101_0101_0101_0101;
    BitVec::wrapping_from_limbs(w, &[word; 8])
}

/// Matches one byte equality/inequality lane of a word: either `extract<8*i, 8>(x) ==/!= b`,
/// or a top-byte unsigned range comparison (`x <=u 0x00ff..ff`, `0xff00..00 <=u x`, and their
/// strict / negated counterparts).
fn byte_lane(cx: &Context, id: u32, any: bool) -> Option<(u32, u8, u16)> {
    let t = cx.node(id);
    let cmp = if any { OpCode::Eq } else { OpCode::Ne };
    if t.op == cmp && cx.wid(t.a) == 8 {
        let lane = cx.node(t.a);
        let k = cx.const_val(t.b)?;
        if lane.op == OpCode::Extract && lane.b.is_multiple_of(8) {
            return Some((lane.a, k.limbs()[0] as u8, (lane.b / 8) as u16));
        }
        return None;
    }
    if !matches!(t.op, OpCode::Ult | OpCode::Ule) {
        return None;
    }
    let (ka, kb) = (cx.const_val(t.a), cx.const_val(t.b));
    if ka.is_some() == kb.is_some() {
        return None;
    }
    let w = cx.width_of(t.a);
    let bits = w.bits();
    if bits < 32 || !bits.is_multiple_of(8) {
        return None;
    }
    let top = bits / 8 - 1;
    let lo_mask = crate::facts::known::low_mask(w, u32::from(bits - 8));
    let hi_min = BitVec::un_unchecked(UnOp::Not, &lo_mask);
    let one = BitVec::wrapping_from_u64(w, 1);
    let lo_hi = BitVec::bin_unchecked(BinOp::Add, &lo_mask, &one);
    let hi_prev = BitVec::bin_unchecked(BinOp::Sub, &hi_min, &one);
    match (t.op, ka, kb, any) {
        (OpCode::Ule, None, Some(k), true) if k == lo_mask => Some((t.a, 0, top)),
        (OpCode::Ult, None, Some(k), true) if k == lo_hi => Some((t.a, 0, top)),
        (OpCode::Ule, Some(k), None, true) if k == hi_min => Some((t.b, 0xff, top)),
        (OpCode::Ult, Some(k), None, true) if k == hi_prev => Some((t.b, 0xff, top)),
        (OpCode::Ult, Some(k), None, false) if k == lo_mask => Some((t.b, 0, top)),
        (OpCode::Ule, Some(k), None, false) if k == lo_hi => Some((t.b, 0, top)),
        (OpCode::Ult, None, Some(k), false) if k == hi_min => Some((t.a, 0xff, top)),
        (OpCode::Ule, None, Some(k), false) if k == hi_prev => Some((t.a, 0xff, top)),
        _ => None,
    }
}

/// All comparisons must cover the same complete word. A test of only a
/// subset of the bytes would observe borrows from bytes outside that subset.
fn joined(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let any = node.op == OpCode::Or;
    let cmp = if any { OpCode::Eq } else { OpCode::Ne };
    let plausible = |id| {
        let a = cx.node(id);
        a.op == node.op
            || (a.op == cmp && cx.wid(a.a) == 8)
            || matches!(a.op, OpCode::Ult | OpCode::Ule)
    };
    if !plausible(node.a)
        || !plausible(node.b)
        || cx.meta[n as usize].ops & (1u128 << (OpCode::Extract as u8)) == 0
    {
        return Ok(None);
    }
    let mut source = None;
    let mut lanes = 0u64;
    let mut todo = vec![n];
    for _ in 0..127 {
        let Some(id) = todo.pop() else { break };
        let t = cx.node(id);
        if t.op == node.op {
            todo.extend([t.a, t.b]);
            continue;
        }
        let Some((src, byte, lane_idx)) = byte_lane(cx, id, any) else {
            return Ok(None);
        };
        r.meter.charge(Counter::PassWork, 1)?;
        let key = (src, byte);
        if *source.get_or_insert(key) != key {
            return Ok(None);
        }
        lanes |= 1u64 << lane_idx;
    }
    let Some((x, byte)) = source else {
        return Ok(None);
    };
    let w = cx.width_of(x);
    if !todo.is_empty() || w.bits() < 32 || lanes.count_ones() * 8 != u32::from(w.bits()) {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let test = r.build(cx, |cx| {
        let word = if byte == 0 {
            x
        } else {
            let k = cx.mk_const(&splat(w, byte))?;
            cx.c_bin(BinOp::Xor, x, k)?
        };
        let low = cx.mk_const(&splat(w, 1))?;
        let high = cx.mk_const(&splat(w, 128))?;
        let diff = cx.c_bin(BinOp::Sub, word, low)?;
        let inv = cx.c_un(UnOp::Not, word)?;
        let flags = cx.c_bin(BinOp::And, diff, inv)?;
        let flags = cx.c_bin(BinOp::And, flags, high)?;
        let zero = cx.mk_const(&BitVec::zero(w))?;
        cx.c_cmp(if any { CmpOp::Ne } else { CmpOp::Eq }, flags, zero)
    })?;
    finish(r, cx, PassKind::Compares, n, test, before, &[x], Fin::FINAL).map(Some)
}

/// Match a masked `(x - 0x0101...) & ~x` including reassociated ANDs.
fn detector(cx: &Context, value: u32, mut mask: BitVec) -> Option<(u32, BitVec)> {
    let mut unmask = |mut i| {
        for _ in 0..2 {
            let a = cx.node(i);
            if a.op != OpCode::And {
                break;
            }
            let Some(m) = cx.const_val(a.b) else { break };
            mask = BitVec::bin_unchecked(BinOp::And, &mask, &m);
            i = a.a;
        }
        i
    };
    let pair = cx.node(unmask(value));
    if pair.op != OpCode::And {
        return None;
    }
    let (a, b) = (cx.node(unmask(pair.a)), cx.node(unmask(pair.b)));
    let (inv, diff) = if a.op == OpCode::Not { (a, b) } else { (b, a) };
    if inv.op != OpCode::Not || diff.a != inv.a || !matches!(diff.op, OpCode::Sub | OpCode::Add) {
        return None;
    }
    let mut sub = cx.const_val(diff.b)?;
    if diff.op == OpCode::Add {
        sub = BitVec::un_unchecked(UnOp::Neg, &sub);
    }
    (sub == splat(sub.width(), 1)).then_some((inv.a, mask))
}

/// A product by a repunit is a broadcast only for a byte-sized multiplicand.
fn broadcast(cx: &Context, word: u32) -> Option<u32> {
    let p = cx.node(word);
    if p.op != OpCode::Mul || cx.const_val(p.b)? != splat(cx.width_of(word), 1) {
        return None;
    }
    let src = cx.node(p.a);
    match src.op {
        OpCode::Zext if cx.wid(src.a) <= 8 => Some(src.a),
        OpCode::And if cx.const_val(src.b)?.to_u64()? == 255 => Some(p.a),
        _ => None,
    }
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let (value, bit, nonzero) = match node.op {
        OpCode::And | OpCode::Or => return joined(r, cx, n),
        OpCode::Eq | OpCode::Ne if cx.is_const(node.b) => (node.a, None, node.op == OpCode::Ne),
        OpCode::Extract if node.b % 8 == 7 => (node.a, Some(node.b), true),
        _ => return Ok(None),
    };
    if cx.node(value).op != OpCode::And {
        return Ok(None);
    }
    let w = cx.width_of(value);
    if !w.bits().is_multiple_of(8) {
        return Ok(None);
    }
    let observed = match bit {
        None => BitVec::ones(w),
        Some(i) => BitVec::bin_unchecked(
            BinOp::Shl,
            &BitVec::one(w),
            &BitVec::wrapping_from_u64(w, u64::from(i)),
        ),
    };
    let Some((x, mask)) = detector(cx, value, observed) else {
        return Ok(None);
    };
    r.meter
        .charge(Counter::PassWork, u64::from(w.bits().div_ceil(64)))?;
    let high = splat(w, 128);
    if mask.is_zero() || BitVec::bin_unchecked(BinOp::And, &mask, &high) != mask {
        return Ok(None);
    }
    let all = bit.is_none() && cx.const_val(node.b) == Some(mask);
    if !all && bit.is_none() && !cx.const_val(node.b).is_some_and(|v| v.is_zero()) {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let mut atom = x;
    let mut fin = Fin::FINAL;
    let test = if mask.limbs().iter().map(|v| v.count_ones()).sum::<u32>() == 1 {
        // The flag is set for byte 0 or for byte 1 with an incoming borrow.
        // Exactly the unsigned prefix ending at this byte is below 0x0101...
        let bits = BitVec::un_unchecked(UnOp::Ctz, &mask).limbs()[0] as u16 + 1;
        r.build(cx, |cx| {
            let lo = cx.c_extract(x, 0, bits)?;
            let bound = cx.mk_const(&splat(cx.width_of(lo), 1))?;
            if nonzero ^ all {
                cx.c_cmp(CmpOp::Ult, lo, bound)
            } else {
                cx.c_cmp(CmpOp::Ule, bound, lo)
            }
        })?
    } else if mask == high && all {
        // All flags set iff the low byte is zero and every later byte is
        // zero or one (each such byte passes the borrow on).
        r.build(cx, |cx| {
            let allowed = super::dec(&splat(w, 1));
            let forbidden = cx.mk_const(&BitVec::un_unchecked(UnOp::Not, &allowed))?;
            let bad = cx.c_bin(BinOp::And, x, forbidden)?;
            let zero = cx.mk_const(&BitVec::zero(w))?;
            cx.c_cmp(if nonzero { CmpOp::Ne } else { CmpOp::Eq }, bad, zero)
        })?
    } else if mask == high
        && let Some(src) = broadcast(cx, x)
    {
        atom = src;
        r.build(cx, |cx| {
            let zero = cx.mk_const(&BitVec::zero(cx.width_of(src)))?;
            cx.c_cmp(if nonzero { CmpOp::Eq } else { CmpOp::Ne }, src, zero)
        })?
    } else if mask == high && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n))) {
        // Only a test of the entire flag set has the same truth value as
        // "some byte is zero". A skipped lower byte could supply a borrow.
        let (bits, f) = super::super::known(r, cx, x)?;
        let Some(bits) = bits else {
            return Ok(Some(Step::Normal(f)));
        };
        fin = f;
        let (ones, zeros) = (bits.known_one(), bits.known_zero());
        let mut unknown = 0;
        let mut offset = 0;
        let mut found = false;
        for i in (0..w.bits()).step_by(8) {
            let limb = usize::from(i / 64);
            let m = 255u64 << (i % 64);
            if zeros.limbs()[limb] & m == m {
                found = true;
                break;
            }
            if ones.limbs()[limb] & m == 0 {
                unknown += 1;
                offset = i;
            }
        }
        if found || unknown == 0 {
            super::bool_const(r, cx, found == nonzero)?
        } else if unknown == 1 {
            r.build(cx, |cx| {
                let byte = cx.c_extract(x, offset, 8)?;
                let zero = cx.mk_const_u64(8, 0)?;
                cx.c_cmp(if nonzero { CmpOp::Eq } else { CmpOp::Ne }, byte, zero)
            })?
        } else {
            return Ok(None);
        }
    } else {
        return Ok(None);
    };
    finish(r, cx, PassKind::Compares, n, test, before, &[atom], fin).map(Some)
}
