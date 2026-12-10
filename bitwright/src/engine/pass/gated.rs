//! Gated terms of an xor (called by the xor pass): the bilinear form
//! `⊕ (cᵢ · vⱼ & mᵢⱼ)` over GF(2), each `cᵢ` one bit of a node and each `vⱼ` a value.
//!
//! The xor form reads `select(c, t, e)` as an atom, so two selects of one value never meet in
//! it. But a select is affine in its condition, `e ⊕ (c · (t ⊕ e))`, and `c · v` is linear in
//! each of `c` and `v`: with the condition written as an xor of bits (`extract<i, 1>(x ^ y)`
//! is `x[i] ⊕ y[i]`, read through the xor forms of what it slices) and `t ⊕ e` as an xor
//! form, a select is a sum of products of one bit and one value, each with a mask. Products
//! of one bit and one value meet whichever select they came from, and their masks add as
//! the masks of an xor form's terms do. A value with no gate is the product with the
//! constant bit 1, and a gate with no value the product with the all-ones constant, so the
//! xor form is the part of this one in which no bit appears.
//!
//! This is what a carry-less product is: `clmul(a, b) = ⊕ᵢ (b[i] · (a << i))`. So the
//! products of one multiplicand add up by their multipliers,
//! `clmul(a, b) ^ clmul(a, c) ^ clmul(a, b ^ c ^ 1)` is `a`, and a mask split into xor shares
//! gates a value by the xor of the shares.
//!
//! The form is written out with each value gated once, by the xor of its bits, and the
//! values that one xor of bits gates under one select:
//! `select(p, x, 0) ^ select(q, x, 0)` is `select(p ^ q, x, 0)`, and
//! `select(p, x, 0) ^ select(p, y, 0)` is `select(p, x ^ y, 0)`. Only when two products met,
//! and, as every candidate, only when the region gets strictly smaller.

use super::forms::Parts;
use super::xor::{self, Form};
use super::{Fin, PassKind, Runner, Step, Stop, finish};
use crate::BitVec;
use crate::engine::budget::Counter;
use crate::expr::{Context, OpCode};
use crate::facts::known::{bv_and, bv_xor};
use crate::ops::{BinOp, UnOp};

/// The constant factor of a product: the bit 1, or the all-ones value.
const ONE: u32 = u32::MAX;

/// A bit of a node (`(ONE, 0)`: the constant 1).
type Bit = (u32, u16);

/// The bit 1.
const TRUE: Bit = (ONE, 0);

/// A product: a value (a node, or [`ONE`]) gated by a bit.
type Product = (u32, Bit);

/// The most bits a condition is the xor of, and the most products one select is read as: a
/// select over either stays an atom.
const MAX_BITS: usize = 16;
const MAX_PRODUCTS: usize = xor::MAX_TERMS;

/// The most products of a form.
const MAX_FORM: usize = super::forms::MAX_WHOLE_TERMS;

/// The 1-bit value `bit` of `node` as an xor of bits of atoms (sorted, `TRUE` among them for
/// a complement); `None` over [`MAX_BITS`]. Slices are read through, and so are xor forms: a
/// bit of an xor is the xor of that bit of its terms whose masks have it.
fn bits_of(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    node: u32,
    bit: u16,
    fin: &mut Fin,
) -> Result<Option<Vec<Bit>>, Stop> {
    let mut out: Vec<Bit> = Vec::new();
    let mut stack = vec![(node, bit)];
    while let Some((i, b)) = stack.pop() {
        r.meter.charge(Counter::PassWork, 1)?;
        let n = cx.node(i);
        match n.op {
            OpCode::Extract => stack.push((n.a, n.b as u16 + b)),
            OpCode::Zext => {
                if b < cx.wid(n.a) {
                    stack.push((n.a, b));
                }
            }
            OpCode::Sext => {
                let wa = cx.wid(n.a);
                stack.push((n.a, b.min(wa - 1)));
            }
            OpCode::Concat => {
                let wlo = cx.wid(n.b);
                if b < wlo {
                    stack.push((n.b, b));
                } else {
                    stack.push((n.a, b - wlo));
                }
            }
            OpCode::Bswap => {
                let bytes = n.width / 8;
                let src_byte = bytes - 1 - b / 8;
                stack.push((n.a, src_byte * 8 + (b % 8)));
            }
            OpCode::BitRev => stack.push((n.a, n.width - 1 - b)),
            OpCode::Shl | OpCode::LShr | OpCode::AShr | OpCode::RotL | OpCode::RotR
                if cx.is_const(n.b) =>
            {
                let Some(cnt) = cx.const_val(n.b) else {
                    out.push((i, b));
                    continue;
                };
                let w = u32::from(n.width);
                match n.op {
                    OpCode::Shl => {
                        let s = cnt.to_u64().map_or(w, |v| (v as u32).min(w));
                        if u32::from(b) >= s {
                            stack.push((n.a, (u32::from(b) - s) as u16));
                        }
                    }
                    OpCode::LShr => {
                        let s = cnt.to_u64().map_or(w, |v| (v as u32).min(w));
                        if u32::from(b) + s < w {
                            stack.push((n.a, (u32::from(b) + s) as u16));
                        }
                    }
                    OpCode::AShr => {
                        let s = cnt.to_u64().map_or(w, |v| (v as u32).min(w));
                        stack.push((n.a, ((u32::from(b) + s).min(w - 1)) as u16));
                    }
                    OpCode::RotL | OpCode::RotR => {
                        let s = crate::expr::count_mod(&cnt, n.width) as u32;
                        let src = if n.op == OpCode::RotL {
                            (u32::from(b) + w - s) % w
                        } else {
                            (u32::from(b) + s) % w
                        };
                        stack.push((n.a, src as u16));
                    }
                    _ => unreachable!(),
                }
            }
            OpCode::Xor | OpCode::Not | OpCode::And | OpCode::Or | OpCode::Const => {
                let form = full(r, cx, i)?;
                let (konst, terms, f) = form.parts();
                *fin = fin.and(f);
                if konst.bit(b) == Some(true) {
                    out.push(TRUE);
                }
                for &(a, m) in terms {
                    if m.bit(b) != Some(true) {
                        continue;
                    }
                    if a == i {
                        out.push((i, b));
                    } else {
                        stack.push((a, b));
                    }
                }
            }
            _ => out.push((i, b)),
        }
        if out.len() + stack.len() > 4 * MAX_BITS {
            return Ok(None);
        }
    }
    // Over GF(2) a bit that appears twice is gone.
    out.sort_unstable();
    let mut sum: Vec<Bit> = Vec::with_capacity(out.len());
    for b in out {
        if sum.last() == Some(&b) {
            sum.pop();
        } else {
            sum.push(b);
        }
    }
    Ok((sum.len() <= MAX_BITS).then_some(sum))
}

/// The xor form of `i` with the xors over the cap among its atoms taken apart (see
/// [`Whole`](super::forms::Whole)), where that is kept.
fn full(r: &mut Runner<'_, '_>, cx: &mut Context, i: u32) -> Result<Form, Stop> {
    let form = xor::form_of(r, cx, i)?;
    let whole = r.xor.whole.apart(&form, &mut |count| {
        r.xor
            .term_work
            .charge(&mut r.meter, count, xor::TERMS_PER_WORK)
    })?;
    Ok(whole.unwrap_or(form))
}

/// Detects a branchless constant-time mask gate `mask_of(c) & v` (`sext(c) & v`, `(-zext(c)) & v`,
/// or `(x >>s (W - 1)) & v`), returning `(cond_node, cond_bit, value_node)`.
fn branchless_gate(cx: &Context, id: u32) -> Option<(u32, u16, u32)> {
    let n = cx.node(id);
    if n.op != OpCode::And || n.width < 2 {
        return None;
    }
    let w = n.width;
    for (m_id, v_id) in [(n.a, n.b), (n.b, n.a)] {
        let mn = cx.node(m_id);
        match mn.op {
            OpCode::Sext if cx.wid(mn.a) == 1 => return Some((mn.a, 0, v_id)),
            OpCode::Neg => {
                let zn = cx.node(mn.a);
                if zn.op == OpCode::Zext && cx.wid(zn.a) == 1 {
                    return Some((zn.a, 0, v_id));
                }
            }
            OpCode::AShr
                if cx
                    .const_val(mn.b)
                    .and_then(|c| c.to_u64())
                    .is_some_and(|k| k >= u64::from(w - 1)) =>
            {
                return Some((mn.a, w - 1, v_id));
            }
            _ => {}
        }
    }
    None
}

/// The products of a `select` or branchless mask gate `s` under `mask`, added to `out`;
/// `false` (and nothing added) when it is to stay an atom.
fn products_of(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    s: u32,
    mask: &BitVec,
    out: &mut Vec<(Product, BitVec)>,
    fin: &mut Fin,
) -> Result<bool, Stop> {
    let n = cx.node(s);
    if n.op == OpCode::And {
        let Some((cond_node, cond_bit, val_node)) = branchless_gate(cx, s) else {
            return Ok(false);
        };
        let mut f = Fin::FINAL;
        let Some(gate) = bits_of(r, cx, cond_node, cond_bit, &mut f)? else {
            return Ok(false);
        };
        let val = xor::form_of(r, cx, val_node)?;
        let (vk, vt, vf) = val.parts();
        let values = vt.len() + usize::from(!vk.is_zero());
        if gate.len() * values > MAX_PRODUCTS {
            return Ok(false);
        }
        *fin = fin.and(f).and(vf);
        let mut push = |p: Product, m: &BitVec| {
            let m = bv_and(m, mask);
            if !m.is_zero() {
                out.push((p, m));
            }
        };
        for &g in &gate {
            push((ONE, g), vk);
            for (v, m) in vt {
                push((*v, g), m);
            }
        }
        return Ok(true);
    }
    let mut f = Fin::FINAL;
    let Some(gate) = bits_of(r, cx, n.a, 0, &mut f)? else {
        return Ok(false);
    };
    // select(c, t, e) = e ⊕ c · (t ⊕ e).
    let els = xor::form_of(r, cx, n.c)?;
    let then = xor::form_of(r, cx, n.b)?;
    let diff = then.xor(&els);
    let (dk, dt, df) = diff.parts();
    let (ek, et, ef) = els.parts();
    let values = dt.len() + usize::from(!dk.is_zero());
    if gate.len() * values + et.len() > MAX_PRODUCTS {
        return Ok(false);
    }
    *fin = fin.and(f).and(df).and(ef);
    let mut push = |p: Product, m: &BitVec| {
        let m = bv_and(m, mask);
        if !m.is_zero() {
            out.push((p, m));
        }
    };
    push((ONE, TRUE), ek);
    for (v, m) in et {
        push((*v, TRUE), m);
    }
    for &g in &gate {
        push((ONE, g), dk);
        for (v, m) in dt {
            push((*v, g), m);
        }
    }
    Ok(true)
}

/// The node of an xor of bits.
fn gate_node(r: &mut Runner<'_, '_>, cx: &mut Context, gate: &[Bit]) -> Result<u32, Stop> {
    let mut nodes = Vec::with_capacity(gate.len());
    for &(i, b) in gate.iter().filter(|&&g| g != TRUE) {
        nodes.push(r.build(cx, |cx| cx.c_extract(i, b, 1))?);
    }
    nodes.sort_by(|&x, &y| cx.order(x, y));
    let mut acc = nodes[0];
    for &x in &nodes[1..] {
        acc = r.build(cx, |cx| cx.c_bin(BinOp::Xor, acc, x))?;
    }
    if gate.contains(&TRUE) {
        acc = r.build(cx, |cx| cx.c_un(UnOp::Not, acc))?;
    }
    Ok(acc)
}

/// Whether a select or branchless mask gate is among the terms of the xor form of `n`, taken
/// apart however long it is: asked before any whole form is read, so that an xor without one
/// costs what it did.
fn reads_select(r: &mut Runner<'_, '_>, cx: &Context, n: u32) -> bool {
    let ops = cx.meta[n as usize].ops;
    let has_sel = ops & (1u128 << (OpCode::Select as u8)) != 0;
    let has_branchless = (ops & (1u128 << (OpCode::And as u8)) != 0)
        && (ops
            & ((1u128 << (OpCode::Sext as u8))
                | (1u128 << (OpCode::Neg as u8))
                | (1u128 << (OpCode::AShr as u8)))
            != 0);
    if !has_sel && !has_branchless {
        return false;
    }
    let mut stack = vec![n];
    while let Some(&i) = stack.last() {
        if r.gated.contains_key(&i) {
            stack.pop();
            continue;
        }
        let node = cx.node(i);
        let below: &[u32] = match node.op {
            OpCode::Select => {
                r.gated.insert(i, true);
                continue;
            }
            OpCode::And if branchless_gate(cx, i).is_some() => {
                r.gated.insert(i, true);
                continue;
            }
            OpCode::Not => &[node.a],
            OpCode::Xor | OpCode::And | OpCode::Or => &[node.a, node.b],
            _ => &[],
        };
        let mut any = false;
        let mut ready = true;
        for &c in below {
            match r.gated.get(&c) {
                Some(&g) => any |= g,
                None => {
                    stack.push(c);
                    ready = false;
                }
            }
        }
        if ready {
            r.gated.insert(i, any);
        }
    }
    r.gated[&n]
}

/// The gated-terms step at `n`, an xor: `None` when no two products meet in it and it has no
/// fewer selects than the form written out would.
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    if !reads_select(r, cx, n) {
        return Ok(None);
    }
    let form = full(r, cx, n)?;
    let (konst, terms, mut fin) = form.parts();
    let selects = terms
        .iter()
        .filter(|t| cx.node(t.0).op == OpCode::Select || branchless_gate(cx, t.0).is_some())
        .count();
    if selects == 0 || terms.len() < 2 {
        return Ok(None);
    }
    let w = cx.width_of(n);
    let mut read = 0usize;
    let mut products: Vec<(Product, BitVec)> = Vec::with_capacity(terms.len());
    if !konst.is_zero() {
        products.push(((ONE, TRUE), *konst));
    }
    for (a, m) in terms {
        r.meter.charge(Counter::PassWork, 1)?;
        if (cx.node(*a).op == OpCode::Select || branchless_gate(cx, *a).is_some())
            && products_of(r, cx, *a, m, &mut products, &mut fin)?
        {
            read += 1;
        } else {
            products.push(((*a, TRUE), *m));
        }
        if products.len() > 2 * MAX_FORM {
            return Ok(None);
        }
    }
    // Products of one bit and one value meet: their masks add.
    products.sort_unstable_by_key(|p| p.0);
    let mut met = false;
    let mut sum: Vec<(Product, BitVec)> = Vec::with_capacity(products.len());
    for (p, m) in products {
        match sum.last_mut() {
            Some(last) if last.0 == p => {
                last.1 = bv_xor(&last.1, &m);
                met = true;
            }
            _ => sum.push((p, m)),
        }
    }
    sum.retain(|p| !p.1.is_zero());
    if sum.len() > MAX_FORM {
        return Ok(None);
    }
    // Each value under one mask is gated once, by the xor of its bits (the products are in
    // the order of their values, then of their bits)...
    let mut gated: Vec<(Vec<Bit>, u32, BitVec)> = Vec::new();
    sum.sort_by(|a, b| (a.0.0, a.1.limbs(), a.0.1).cmp(&(b.0.0, b.1.limbs(), b.0.1)));
    for ((v, g), m) in sum {
        match gated.last_mut() {
            Some(last) if last.1 == v && last.2 == m => last.0.push(g),
            _ => gated.push((vec![g], v, m)),
        }
    }
    // ... and the values one xor of bits gates are one xor form under one select.
    gated.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
    let selects = (0..gated.len())
        .filter(|&k| gated[k].0 != [TRUE] && (k == 0 || gated[k - 1].0 != gated[k].0))
        .count();
    if !met && selects >= read {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let mut stops: Vec<u32> = Vec::new();
    let mut parts: Vec<u32> = Vec::new();
    let mut k = 0;
    while k < gated.len() {
        r.meter.charge(Counter::PassWork, 1)?;
        let end = k + gated[k..].iter().take_while(|g| g.0 == gated[k].0).count();
        let gate = gated[k].0.clone();
        let mut value_konst = BitVec::zero(w);
        let mut value_terms = Vec::with_capacity(end - k);
        for (_, v, m) in &gated[k..end] {
            if *v == ONE {
                value_konst = *m;
            } else {
                value_terms.push((*v, *m));
                stops.push(*v);
            }
        }
        let value = xor::emit(
            r,
            cx,
            &Form::from_parts(value_konst, value_terms, Fin::FINAL),
        )?;
        parts.push(if gate == [TRUE] {
            value
        } else {
            stops.extend(gate.iter().filter(|&&g| g != TRUE).map(|g| g.0));
            let c = gate_node(r, cx, &gate)?;
            r.build(cx, |cx| {
                let zero = cx.mk_const(&BitVec::zero(w))?;
                cx.c_select(c, value, zero)
            })?
        });
        k = end;
    }
    parts.sort_by(|&x, &y| cx.order(x, y));
    let e = match parts.split_first() {
        None => r.build(cx, |cx| cx.mk_const(&BitVec::zero(w)))?,
        Some((&first, rest)) => {
            let mut acc = first;
            for &p in rest {
                acc = r.build(cx, |cx| cx.c_bin(BinOp::Xor, acc, p))?;
            }
            acc
        }
    };
    stops.sort_unstable();
    stops.dedup();
    Ok(Some(finish(
        r,
        cx,
        PassKind::Xor,
        n,
        e,
        before,
        &stops,
        fin,
    )?))
}
