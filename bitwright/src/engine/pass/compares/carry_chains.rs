//! Carries written limb by limb, read back as one comparison of the joined words.
//!
//! A comparison or subtraction lowered limb by limb writes the carry out of each limb as the
//! top bit of a sum one bit wider than the limb, `zext(x) + zext(y) + zext(c) <s 0` (or `<=s
//! -1`, or `extract<w, 1>` of the sum), with `c` the carry out of the limb below. For `v`-bit
//! `x'`, `y'` and `c` the carry out of `x' + y' + c'`,
//!
//! ```text
//! concat(x, x') + concat(y, y') + c' = (x + y + c)·2^v + (x' + y' + c' mod 2^v)
//! ```
//!
//! so the carry out of the upper limb is the carry out of the joined sum, and bit `k` of the
//! upper sum is bit `k + v` of the joined one. A comparison is such a carry too: `p <u q` is
//! the carry out of `~p + q`, and `p <=u q` that of `~p + q + 1`. So a chain of any length
//! joins one limb at a time, and once the lowest carry in is a constant it is a comparison of
//! the joined words, `~x <u y` (or `~x <=u y` with a carry in), whose complemented side is
//! spelled as the complement of each limb (`~extract<4, 4>(t)` beside `extract<0, 4>(t)` is
//! `extract<0, 8>(t)` once complemented).
//!
//! A limb joins the carry below it only where the two complemented sides are adjacent slices of
//! one value, the limbs of one word, and where nothing else reads that carry: digits of a sum
//! computed apart, or a ripple whose carries also feed its sum bits, are left to the passes
//! that read the limb sums whole, as is a carry with nothing below it.
//!
//! The borrow into bit `k` of `p - q`, written `extract<k, 1>(p ^ q ^ (p - q))` (the sign of
//! `extract<0, k + 1>` of the difference beside the two operand bits), is `trunc<k>(p) <u
//! trunc<k>(q)`, and the carry into bit `k` of `p + q` likewise `~trunc<k>(p) <u trunc<k>(q)`:
//! the lowest limb of such a chain.
//!
//! The top bit of a joined sum `~p + q` (`+ 1`) is its sign; where the known bits keep both
//! `p` and `q` below the sign bit, `q - p - 1` (`q - p`) cannot overflow and the sign is `q <=u
//! p` (`q <u p`).
//!
//! Every step is an identity of the sums; the result replaces the node only when smaller.

use super::zero_slices::{Bits, Reader, mask};
use super::{Context, Counter, Fin, OpCode, PassKind, Runner, Step, Stop, finish};
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, Width};

/// What enters a limb from below.
#[derive(Clone, Copy)]
pub(super) enum Carry {
    Const(bool),
    Node(u32),
}

/// A limb `x + y + c` at width `w`: `x` and `y` (absent ones 0) zero-extended to `w`.
#[derive(Clone, Copy)]
pub(super) struct Limb {
    pub(super) x: Option<u32>,
    pub(super) y: Option<u32>,
    pub(super) c: Carry,
    pub(super) w: u16,
}

/// A carry a limb can join with: the carry out of `~p + q` (`+ 1` unless `strict`), or out of
/// another limb.
#[derive(Clone, Copy)]
enum Low {
    Cmp { p: u32, q: u32, strict: bool },
    Sum(Limb),
}

/// The leaves of `s`, a sum of zero extensions of narrower values, values of its own width and
/// a constant 0 or 1, as a limb: the carry in is a 1-bit leaf, one [`low`] reads as a carry
/// where there is a choice. The limb is as wide as its widest operand: a bit narrower than
/// the sum for its carry to be read (see [`carry_out`]).
fn limb(cx: &Context, s: u32) -> Option<Limb> {
    let ws = cx.wid(s);
    if !(2..=512).contains(&ws) {
        return None;
    }
    let mut stack = [s, 0, 0, 0];
    let mut depth = 1;
    let mut leaves = [0u32; 3];
    let mut count = 0;
    let mut one = false;
    while depth > 0 {
        depth -= 1;
        let t = stack[depth];
        let node = cx.node(t);
        match node.op {
            OpCode::Add if depth + 2 <= stack.len() => {
                stack[depth] = node.a;
                stack[depth + 1] = node.b;
                depth += 2;
            }
            OpCode::Zext if count < 3 => {
                leaves[count] = node.a;
                count += 1;
            }
            OpCode::Const if !one => {
                let v = cx.const_val(t)?;
                if v.is_zero() {
                    continue;
                }
                if v.to_u64() != Some(1) {
                    return None;
                }
                one = true;
            }
            _ if count < 3 => {
                leaves[count] = t;
                count += 1;
            }
            _ => return None,
        }
    }
    let leaves = &mut leaves[..count];
    let mut c = if one {
        Carry::Const(true)
    } else {
        Carry::Const(false)
    };
    let mut rest = leaves.len();
    if !one && let Some(i) = pick_carry(cx, leaves) {
        c = Carry::Node(leaves[i]);
        leaves.swap(i, rest - 1);
        rest -= 1;
    }
    if rest == 0 || rest > 2 {
        return None;
    }
    let (x, y) = if rest == 2 {
        // The complemented side is written as complements: `~t` is `t` once complemented.
        if cx.node(leaves[1]).op == OpCode::Not && cx.node(leaves[0]).op != OpCode::Not {
            (leaves[1], Some(leaves[0]))
        } else {
            (leaves[0], Some(leaves[1]))
        }
    } else {
        (leaves[0], None)
    };
    let w = y.map_or(cx.wid(x), |y| cx.wid(x).max(cx.wid(y)));
    Some(Limb {
        x: Some(x),
        y,
        c,
        w,
    })
}

/// The 1-bit leaf that is the carry in, if any: the one [`low`] reads, else with three leaves
/// the remaining 1-bit one.
fn pick_carry(cx: &Context, leaves: &[u32]) -> Option<usize> {
    let bits = || (0..leaves.len()).filter(|&i| cx.wid(leaves[i]) == 1);
    bits()
        .find(|&i| low(cx, leaves[i]).is_some())
        .or_else(|| (leaves.len() == 3).then(|| bits().next_back()).flatten())
}

/// The sum `c` reads the carry out of, and whether it is negated: `s <s 0`, `s <=s -1`,
/// `extract<w, 1>(s)` and `0 <=s s` for `s` one bit wider than its limb.
pub(super) fn carry_out(cx: &Context, c: u32) -> Option<(Limb, bool)> {
    let node = cx.node(c);
    let is = |id: u32, f: fn(&crate::BitVec) -> bool| cx.const_val(id).is_some_and(|v| f(&v));
    let (s, neg) = match node.op {
        OpCode::Slt if is(node.b, |v| v.is_zero()) => (node.a, false),
        OpCode::Sle if is(node.b, |v| v.is_ones()) => (node.a, false),
        OpCode::Sle if is(node.a, |v| v.is_zero()) => (node.b, true),
        OpCode::Extract if node.width == 1 && node.b + 1 == u32::from(cx.wid(node.a)) => {
            (node.a, false)
        }
        _ => return None,
    };
    let l = limb(cx, s)?;
    (l.w + 1 == cx.wid(s)).then_some((l, neg))
}

/// `c` as a carry a limb above it joins with.
fn low(cx: &Context, c: u32) -> Option<Low> {
    let node = cx.node(c);
    match node.op {
        OpCode::Ult => Some(Low::Cmp {
            p: node.a,
            q: node.b,
            strict: true,
        }),
        OpCode::Ule => Some(Low::Cmp {
            p: node.a,
            q: node.b,
            strict: false,
        }),
        _ => match carry_out(cx, c)? {
            (l, false) => Some(Low::Sum(l)),
            (_, true) => None,
        },
    }
}

/// Whether the complemented sides of a limb and of the carry below it are adjacent slices of
/// one value (`~extract<4, 4>(t)` above `~extract<0, 4>(t)`, or above `p` in `p <u q` with `p`
/// the low bits of `t`): the limbs of one word, which the joined comparison reads as that
/// word. Limbs that are values of their own (the digits of a sum computed apart) join into a
/// concatenation nothing reads as one value, beside the readings of the limb sums that other
/// passes make whole.
fn adjacent(r: &mut Runner<'_, '_>, cx: &Context, top: &Limb, below: Low) -> Result<bool, Stop> {
    let Some(x) = top.x else {
        return Ok(false);
    };
    let mut rd = Reader { cx, work: 0 };
    let found = (|| {
        let w = top.w;
        let comp = complement(&mut rd, x, w)?;
        let &(v, s, _) = comp.terms.first()?;
        if u32::from(s) + u32::from(w) > u32::from(cx.wid(v)) {
            return Some(false);
        }
        if comp != rd.slice_of(v, s, w, w)? {
            return Some(false);
        }
        let (low, wl, negated) = match below {
            Low::Cmp { p, .. } => (p, cx.wid(p), false),
            Low::Sum(l) => match cx.node(l.x?) {
                n if n.op == OpCode::Not && n.width == l.w => (n.a, l.w, false),
                _ => (l.x?, l.w, true),
            },
        };
        if s < wl {
            return Some(false);
        }
        if negated {
            return Some(complement(&mut rd, low, wl)? == rd.slice_of(v, s - wl, wl, wl)?);
        }
        is_slice(&mut rd, low, v, s - wl)
    })();
    r.meter.charge(Counter::PassWork, rd.work as u64)?;
    Ok(found == Some(true))
}

/// `l` with its operands exchanged, the other one complemented when joined.
fn swapped(l: Limb) -> Option<Limb> {
    l.y.map(|y| Limb {
        x: Some(y),
        y: l.x,
        ..l
    })
}

/// The limb and the carry below it with the operands each complements chosen so that those
/// are [`adjacent`] (a limb's carry is the same whichever operand is complemented).
fn orient(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    top: &Limb,
    below: Low,
) -> Result<Option<(Limb, Low)>, Stop> {
    let lows = match below {
        Low::Sum(l) => [Some(below), swapped(l).map(Low::Sum)],
        Low::Cmp { .. } => [Some(below), None],
    };
    for t in [Some(*top), swapped(*top)].into_iter().flatten() {
        for b in lows.into_iter().flatten() {
            if adjacent(r, cx, &t, b)? {
                return Ok(Some((t, b)));
            }
        }
    }
    Ok(None)
}

/// `~zext<w>(x)`.
fn complement(rd: &mut Reader<'_>, x: u32, w: u16) -> Option<Bits> {
    let mut comp = Bits::new(w);
    comp.k = mask(w);
    let wx = rd.cx.wid(x);
    comp.add_scaled(&rd.slice_of(x, 0, wx, w)?, u64::MAX);
    Some(comp)
}

/// Whether `piece` is bits `[off, off + width)` of `v`, a concatenation piece by piece (a low
/// digit computed apart wraps at its own width, as the slice does).
fn is_slice(rd: &mut Reader<'_>, piece: u32, v: u32, off: u16) -> Option<bool> {
    let cx = rd.cx;
    let node = cx.node(piece);
    if node.op == OpCode::Concat {
        let lw = cx.wid(node.b);
        return Some(is_slice(rd, node.b, v, off)? && is_slice(rd, node.a, v, off + lw)?);
    }
    let w = node.width;
    if u32::from(off) + u32::from(w) > u32::from(cx.wid(v)) {
        return Some(false);
    }
    Some(rd.value(piece, w)? == rd.slice_of(v, off, w, w)?)
}

/// Whether the limb above is all that reads the carry `c` (as `n` counts readers: see
/// `few_readers`), and the finality of that. A carry other limbs or sums still read stays,
/// with the limbs below it, beside a joined comparison that spells them again: a ripple whose
/// carries also feed the sum bits is left as it is.
fn sole_reader(r: &mut Runner<'_, '_>, cx: &Context, n: u32, c: u32) -> Result<(bool, Fin), Stop> {
    let (one, fin) = super::super::few_readers(r, cx, n, c, 1)?;
    if one && !super::super::alone(r) && r.life.live.others.reach.contains(c) {
        // Another root reads it: a "no" sharing made.
        return Ok((false, Fin::PROVISIONAL));
    }
    Ok((one, fin))
}

/// The most limbs [`completes`] follows.
const MAX_CHAIN: usize = 64;

/// Whether the chain below a limb joins limb by limb down to a constant carry in, so that
/// joining it ends in one comparison of words. Ignoring sharing, a join that stops at a carry
/// it cannot read leaves a wide sum beside the limbs below, which pays only where those die,
/// a question of sharing; a chain that completes ends in a comparison of a few nodes however
/// its limbs are read.
fn completes(r: &mut Runner<'_, '_>, cx: &Context, mut below: Low) -> Result<bool, Stop> {
    for _ in 0..MAX_CHAIN {
        let Low::Sum(l) = below else {
            return Ok(true);
        };
        let Carry::Node(c) = l.c else {
            return Ok(true);
        };
        let Some(next) = low(cx, c) else {
            return Ok(false);
        };
        let Some((_, next)) = orient(r, cx, &l, next)? else {
            return Ok(false);
        };
        below = next;
    }
    Ok(false)
}

/// `t` zero-extended to `w`, or 0.
fn widen(r: &mut Runner<'_, '_>, cx: &mut Context, t: Option<u32>, w: u16) -> Result<u32, Stop> {
    match t {
        Some(t) => r.build(cx, |cx| cx.c_zext(t, w)),
        None => r.build(cx, |cx| cx.mk_const(&BitVec::zero(Width::new(w)?))),
    }
}

/// A limb and what is below it joined: the complement of the `x` side, the `y` side, the
/// carry into the lowest limb, and the bits below the upper limb.
fn join(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    top: &Limb,
    below: Option<Low>,
) -> Result<(u32, u32, Carry, u16), Stop> {
    let x = widen(r, cx, top.x, top.w)?;
    let nx = r.build(cx, |cx| cx.c_un(UnOp::Not, x))?;
    let y = widen(r, cx, top.y, top.w)?;
    let (nlow, ylow, c) = match below {
        None => return Ok((nx, y, top.c, 0)),
        Some(Low::Cmp { p, q, strict }) => (p, q, Carry::Const(!strict)),
        Some(Low::Sum(l)) => {
            let (nl, yl, c, _) = join(r, cx, &l, None)?;
            (nl, yl, c)
        }
    };
    let v = cx.wid(nlow);
    let nj = r.build(cx, |cx| cx.c_concat(nx, nlow))?;
    let yj = r.build(cx, |cx| cx.c_concat(y, ylow))?;
    Ok((nj, yj, c, v))
}

/// `~nx + y + c` at the width of `nx`.
fn sum(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    nx: u32,
    y: u32,
    c: Carry,
    wide: bool,
) -> Result<u32, Stop> {
    r.build(cx, |cx| {
        let w = cx.wid(nx) + u16::from(wide);
        let x = cx.c_un(UnOp::Not, nx)?;
        let (x, y) = if wide {
            (cx.c_zext(x, w)?, cx.c_zext(y, w)?)
        } else {
            (x, y)
        };
        let s = cx.c_bin(BinOp::Add, x, y)?;
        match c {
            Carry::Const(false) => Ok(s),
            Carry::Const(true) => {
                let one = cx.mk_const(&BitVec::one(Width::new(w)?))?;
                cx.c_bin(BinOp::Add, s, one)
            }
            Carry::Node(c) => {
                let c = cx.c_zext(c, w)?;
                cx.c_bin(BinOp::Add, s, c)
            }
        }
    })
}

/// The carry out of a limb sum, or a bit of it, joined with the carries below it into one
/// comparison or one sum; the borrow written through the operand bits of a difference.
pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    if node.width != 1 {
        return Ok(None);
    }
    if matches!(node.op, OpCode::Xor | OpCode::Extract | OpCode::Slt)
        && let Some(step) = borrow_bit(r, cx, n)?
    {
        return Ok(Some(step));
    }
    if let Some((top, neg)) = carry_out(cx, n) {
        // A carry with nothing below it is left to the passes that read limb sums whole.
        let Carry::Node(c) = top.c else {
            return Ok(None);
        };
        let Some(below) = low(cx, c) else {
            return Ok(None);
        };
        let Some((top, below)) = orient(r, cx, &top, below)? else {
            return Ok(None);
        };
        let (sole, fin) = sole_reader(r, cx, n, c)?;
        if !sole {
            return Ok(Some(Step::Normal(fin)));
        }
        if super::super::alone(r) && !completes(r, cx, below)? {
            return Ok(None);
        }
        let below = Some(below);
        let before = cx.len() as u32;
        let (nx, y, c, _) = join(r, cx, &top, below)?;
        let e = match c {
            Carry::Const(eq) => {
                let op = if eq { CmpOp::Ule } else { CmpOp::Ult };
                r.build(cx, |cx| cx.c_cmp(op, nx, y))?
            }
            Carry::Node(_) => {
                let s = sum(r, cx, nx, y, c, true)?;
                r.build(cx, |cx| {
                    let z = cx.mk_const(&BitVec::zero(cx.width_of(s)))?;
                    cx.c_cmp(CmpOp::Slt, s, z)
                })?
            }
        };
        let e = if neg {
            r.build(cx, |cx| cx.c_un(UnOp::Not, e))?
        } else {
            e
        };
        let atoms = super::stops_below(cx, n, e);
        return finish(r, cx, PassKind::Compares, n, e, before, &atoms, fin).map(Some);
    }
    // A bit of a limb sum below its carry: that bit of the joined sum.
    if node.op != OpCode::Extract {
        return Ok(None);
    }
    let k = node.b as u16;
    let Some(top) = limb(cx, node.a) else {
        return Ok(None);
    };
    let Carry::Node(c) = top.c else {
        return Ok(None);
    };
    if k >= top.w {
        return Ok(None);
    }
    let Some(below) = low(cx, c) else {
        return Ok(None);
    };
    let Some((top, below)) = orient(r, cx, &top, below)? else {
        return Ok(None);
    };
    let (sole, mut fin) = sole_reader(r, cx, n, c)?;
    if !sole {
        return Ok(Some(Step::Normal(fin)));
    }
    if super::super::alone(r) && !completes(r, cx, below)? {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let (nx, y, c, v) = join(r, cx, &top, Some(below))?;
    let at = k + v;
    let mut e = None;
    if at + 1 == cx.wid(nx)
        && let Carry::Const(one) = c
    {
        let (kx, fx) = super::super::known(r, cx, nx)?;
        let (ky, fy) = super::super::known(r, cx, y)?;
        if kx.is_some_and(|k| k.msb() == Some(false)) && ky.is_some_and(|k| k.msb() == Some(false))
        {
            fin = fin.and(fx).and(fy);
            let op = if one { CmpOp::Ult } else { CmpOp::Ule };
            e = Some(r.build(cx, |cx| cx.c_cmp(op, y, nx))?);
        }
    }
    let e = match e {
        Some(e) => e,
        None => {
            let s = sum(r, cx, nx, y, c, false)?;
            r.build(cx, |cx| cx.c_extract(s, at, 1))?
        }
    };
    let atoms = super::stops_below(cx, n, e);
    finish(r, cx, PassKind::Compares, n, e, before, &atoms, fin).map(Some)
}

/// The most leaves of an exclusive or [`borrow_bit`] reads.
const MAX_BITS: usize = 8;

/// The most nodes [`borrow_bit`] visits.
const MAX_STEPS: usize = 32;

/// A bit of `id` at `bit`, through the slices that select it.
fn resolve(cx: &Context, mut id: u32, mut bit: u16) -> (u32, u16) {
    loop {
        let node = cx.node(id);
        match node.op {
            OpCode::Extract => {
                bit += node.b as u16;
                id = node.a;
            }
            OpCode::Zext if bit < cx.wid(node.a) => id = node.a,
            _ => return (id, bit),
        }
    }
}

/// The bits whose exclusive or `t` (at `bit`) is, and the constant it is complemented by.
fn xor_bits(
    cx: &Context,
    t: u32,
    bit: u16,
    out: &mut Vec<(u32, u16)>,
    flip: &mut bool,
    steps: &mut usize,
) -> bool {
    *steps += 1;
    if *steps > MAX_STEPS {
        return false;
    }
    let (t, bit) = resolve(cx, t, bit);
    let node = cx.node(t);
    match node.op {
        OpCode::Xor => {
            xor_bits(cx, node.a, bit, out, flip, steps)
                && xor_bits(cx, node.b, bit, out, flip, steps)
        }
        OpCode::Not => {
            *flip = !*flip;
            xor_bits(cx, node.a, bit, out, flip, steps)
        }
        OpCode::Const => {
            *flip ^= cx.const_val(t).and_then(|v| v.bit(bit)).unwrap_or(false);
            true
        }
        OpCode::Slt if bit == 0 && cx.const_val(node.b).is_some_and(|v| v.is_zero()) => {
            xor_bits(cx, node.a, cx.wid(node.a) - 1, out, flip, steps)
        }
        _ if out.len() < MAX_BITS => {
            if let Some(i) = out.iter().position(|&b| b == (t, bit)) {
                out.swap_remove(i);
            } else {
                out.push((t, bit));
            }
            true
        }
        _ => false,
    }
}

/// `extract<k, 1>(p ^ q ^ (p - q))`, in any spelling of the exclusive or of the three bits, as
/// the borrow `trunc<k>(p) <u trunc<k>(q)`; with `p + q`, the carry `~trunc<k>(p) <u trunc<k>(q)`.
fn borrow_bit(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let mut bits = Vec::with_capacity(4);
    let mut flip = false;
    if !xor_bits(cx, n, 0, &mut bits, &mut flip, &mut 0) || bits.len() != 3 {
        return Ok(None);
    }
    for i in 0..3 {
        let (d, k) = bits[i];
        let dn = cx.node(d);
        let (p, q, add) = match dn.op {
            OpCode::Sub => (dn.a, dn.b, false),
            OpCode::Add if cx.node(dn.b).op == OpCode::Neg => (dn.a, cx.node(dn.b).a, false),
            OpCode::Add => (dn.a, dn.b, true),
            _ => continue,
        };
        if k == 0 || cx.is_const(p) || cx.is_const(q) {
            continue;
        }
        let (u, v) = (bits[(i + 1) % 3], bits[(i + 2) % 3]);
        let (bp, bq) = (resolve(cx, p, k), resolve(cx, q, k));
        if !((u == bp && v == bq) || (u == bq && v == bp)) {
            continue;
        }
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| {
            let tp = cx.c_extract(p, 0, k)?;
            let tq = cx.c_extract(q, 0, k)?;
            let tp = if add { cx.c_un(UnOp::Not, tp)? } else { tp };
            let b = cx.c_cmp(CmpOp::Ult, tp, tq)?;
            if flip { cx.c_un(UnOp::Not, b) } else { Ok(b) }
        })?;
        let atoms = super::stops_below(cx, n, e);
        return finish(r, cx, PassKind::Compares, n, e, before, &atoms, Fin::FINAL).map(Some);
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use crate::{BitVec, Context, FnEnv, ParseOptions, SymbolKey, Width};

    fn size(cx: &mut Context, e: crate::Expr) -> u32 {
        match cx.dag_size(&[e], 1 << 12).unwrap() {
            crate::expr::Bounded::Exact(n) | crate::expr::Bounded::AtLeast(n) => n,
        }
    }

    /// Values at the boundaries of every limb (0, all ones, sign bits, carries across limb
    /// edges) and seeded pseudo-random ones.
    fn values() -> Vec<u64> {
        let mut v = vec![
            0,
            1,
            2,
            3,
            4,
            15,
            16,
            0xff,
            0x100,
            0x3ff,
            0x400,
            u64::MAX,
            u64::MAX - 1,
        ];
        v.extend([1u64 << 59, 1 << 60, (1 << 60) - 1, 1 << 63, (1 << 63) - 1]);
        v.push(0x0fff_ffff_ffff_fffc);
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..48 {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            v.push(s);
            v.push(s & 0x3ff);
            v.push(s >> 4);
        }
        v
    }

    fn agree(cx: &mut Context, a: crate::Expr, b: crate::Expr, names: &[&str]) {
        let vals = values();
        for (i, &u) in vals.iter().enumerate() {
            for &v in vals.iter().skip(i % 7).step_by(5) {
                let env = FnEnv(|k: &SymbolKey, w| {
                    let SymbolKey::Str(s) = k else { return None };
                    let x = if &**s == names[0] {
                        u
                    } else if &**s == names[1] {
                        v
                    } else {
                        u ^ v
                    };
                    Some(BitVec::wrapping_from_u64(w, x))
                });
                let got = cx.eval(&[a, b], &env).unwrap();
                assert_eq!(got[0], got[1], "mismatch at {u:#x}, {v:#x}");
            }
        }
    }

    #[test]
    fn nibble_carry_chain_is_one_comparison() {
        let engine = crate::engine::Engine::standard();
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        // The sign of `~(x + 1) + zext(concat(extract<4, 2>(z + 1), concat(y + 1, trunc<4>(w))))`
        // computed nibble by nibble with 5-bit limb sums.
        let src = "let %0 = x:64 + 1; \
            ~extract<3, 1>(zext<5>(~extract<60, 4>(%0)) \
            + zext<5>(zext<49>(zext<5>(zext<5>(y:4 + 1) \
            + zext<5>(zext<5>(-2 - trunc<4>(x)) + zext<5>(trunc<4>(w:64)) <=s -1) \
            + zext<5>(~extract<4, 4>(%0)) <=s -1) + zext<5>(extract<4, 2>(z:64 + 1)) \
            + zext<5>(~extract<8, 4>(%0)) <=s -1) + zext<49>(~extract<12, 48>(%0)) <=s -1))";
        let e = cx.parse(src, &o).unwrap();
        let s = engine.simplify(&mut cx, e).unwrap().expr;
        assert!(size(&mut cx, s) <= 20, "got `{}`", cx.display(s));
        let want = cx
            .parse(
                "0 <=s ~(x:64 + 1) \
                 + zext<64>(concat(extract<4, 2>(z:64 + 1), concat(y:4 + 1, trunc<4>(w:64))))",
                &o,
            )
            .unwrap();
        agree(&mut cx, e, s, &["x", "w"]);
        agree(&mut cx, s, want, &["x", "z"]);
    }

    #[test]
    fn borrow_through_operand_bits_is_a_comparison() {
        let engine = crate::engine::Engine::standard();
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        // Bits 2..4 of `p - q` borrow into bit 4 exactly when `extract<2, 2>(p) <u
        // extract<2, 2>(q)`; the chain above joins limb by limb.
        let src = "let %0 = p:64 + 4; \
            zext<5>(~extract<4, 4>(%0)) + zext<5>(extract<4, 4>(q:64) + 1) \
            + zext<5>((extract<2, 3>(%0) - extract<2, 3>(q) <s 0) ^ extract<4, 1>(%0 ^ q)) <=s -1";
        let e = cx.parse(src, &o).unwrap();
        let s = engine.simplify(&mut cx, e).unwrap().expr;
        let (before, after) = (size(&mut cx, e), size(&mut cx, s));
        assert!(after < before && after <= 14, "got `{}`", cx.display(s));
        agree(&mut cx, e, s, &["p", "q"]);
    }

    #[test]
    fn carry_with_unrelated_low_bit_is_kept_exact() {
        // Near miss: the bit below is an opaque condition, not a carry of the limb below, so
        // the limbs must not join; whatever the engine does stays exact.
        let engine = crate::engine::Engine::standard();
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let src = "zext<5>(~extract<4, 4>(p:64)) + zext<5>(extract<4, 4>(q:64)) \
            + zext<5>(extract<3, 1>(p ^ q)) <=s -1";
        let e = cx.parse(src, &o).unwrap();
        let s = engine.simplify(&mut cx, e).unwrap().expr;
        agree(&mut cx, e, s, &["p", "q"]);
    }
}
