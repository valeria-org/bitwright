//! Constant, affine, piecewise-affine, low-bits affine, masked-XOR, and carried-sum recovery.

use crate::error::Error;
use crate::expr::{Context, Expr, OpCode};
use crate::{BitVec, Width};

use super::Family;
use super::probe::{Probe, mask, resize_expr};

/// One input's share of an affine sum: `a * (((x & m) ^ flip) >> shift)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Term {
    pub a: u64,
    pub m: u64,
    pub flip: u64,
    pub shift: u32,
}

impl Term {
    #[inline]
    pub(crate) fn at(self, x: u64, in_bits: u32) -> u64 {
        let x = x & mask(in_bits);
        (((x & self.m) ^ self.flip) >> self.shift).wrapping_mul(self.a)
    }
}

/// Fitted affine / masked-XOR / piecewise / low-bits form over `0..n` inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Form {
    Const(u64),
    Lin { k: u64, terms: Vec<Option<Term>> },
    Xor { k: u64, masks: Vec<u64> },
    Low { w: u32, high: u64, inner: Box<Form> },
    Pieces { k: u64, terms: Vec<(usize, Term)> },
}

impl Form {
    pub(crate) fn family(&self) -> Family {
        match self {
            Form::Const(_) => Family::Constant,
            Form::Lin { .. } => Family::Affine,
            Form::Xor { .. } => Family::MaskedXor,
            Form::Low { .. } => Family::LowAffine,
            Form::Pieces { .. } => Family::PiecewiseAffine,
        }
    }

    pub(crate) fn at(&self, point: &[u64], in_bits: &[u32], m: u64) -> u64 {
        match self {
            Form::Const(k) => *k & m,
            Form::Lin { k, terms } => {
                terms
                    .iter()
                    .enumerate()
                    .filter_map(|(i, t)| t.map(|t| t.at(point[i], in_bits[i])))
                    .fold(*k, u64::wrapping_add)
                    & m
            }
            Form::Xor { k, masks } => {
                masks
                    .iter()
                    .enumerate()
                    .fold(*k, |acc, (i, &mi)| acc ^ (point[i] & mask(in_bits[i]) & mi))
                    & m
            }
            Form::Low { w, high, inner } => (inner.at(point, in_bits, mask(*w)) | *high) & m,
            Form::Pieces { k, terms } => {
                terms.iter().fold(*k, |acc, &(i, t)| {
                    acc.wrapping_add(t.at(point[i], in_bits[i]))
                }) & m
            }
        }
    }

    pub(crate) fn pieces(&self) -> Option<(u64, Vec<(usize, Term)>)> {
        match self {
            Form::Lin { k, terms } => Some((
                *k,
                terms
                    .iter()
                    .enumerate()
                    .filter_map(|(i, t)| t.map(|t| (i, t)))
                    .collect(),
            )),
            Form::Pieces { k, terms } => Some((*k, terms.clone())),
            _ => None,
        }
    }

    /// Lower `self` into a clean bitwright `Expr` over `probe.inputs`.
    pub(crate) fn lower(&self, cx: &mut Context, probe: &Probe) -> Result<Expr, Error> {
        let w = probe.root_width;
        let bits = probe.root_bits;
        let m = probe.root_mask;
        let negative = |c: u64| bits > 1 && (c & m) > (m >> 1);
        let mk_k =
            |cx: &mut Context, w: Width, v: u64| cx.constant(&BitVec::wrapping_from_u64(w, v));

        match self {
            Form::Const(k) => mk_k(cx, w, *k & m),
            Form::Low {
                w: low_w,
                high,
                inner,
            } => {
                let sum = inner.lower(cx, probe)?;
                let km = mk_k(cx, w, mask(*low_w))?;
                let kept = cx.and(sum, km)?;
                if *high & m == 0 {
                    Ok(kept)
                } else {
                    let kh = mk_k(cx, w, *high & m)?;
                    cx.or(kept, kh)
                }
            }
            Form::Xor { k, masks } => {
                let mut acc: Option<Expr> = None;
                let mut covered = 0u64;
                for (i, &mi) in masks.iter().enumerate() {
                    let mi = mi & m;
                    if mi == 0 {
                        continue;
                    }
                    let iv = &probe.inputs[i];
                    let mut x = resize_expr(cx, iv.expr, w)?;
                    if mi != (m & mask(iv.in_bits)) {
                        let km = mk_k(cx, w, mi)?;
                        x = cx.and(x, km)?;
                    }
                    covered |= mi;
                    acc = Some(match acc {
                        None => x,
                        Some(a) => cx.xor(a, x)?,
                    });
                }
                let k = *k & m;
                match acc {
                    None => mk_k(cx, w, k),
                    Some(a) if k == 0 => Ok(a),
                    Some(a) => {
                        let kc = mk_k(cx, w, k)?;
                        if covered & k == 0 {
                            cx.or(a, kc)
                        } else {
                            cx.xor(a, kc)
                        }
                    }
                }
            }
            Form::Lin { .. } | Form::Pieces { .. } => {
                let (mut k, mut terms) = self.pieces().unwrap_or((0, Vec::new()));
                k &= m;
                let top = 1u64 << (bits - 1);
                let mut xor_top = false;
                if bits > 1 && k == top {
                    let plain = match terms.as_mut_slice() {
                        [(i, t)]
                            if t.a == 1
                                && t.shift == 0
                                && (t.m & top != 0)
                                && probe.inputs[*i].width == w =>
                        {
                            Some(t)
                        }
                        _ => None,
                    };
                    match plain {
                        Some(t) => t.flip ^= top,
                        None => xor_top = true,
                    }
                    k = 0;
                }

                let mut acc: Option<Expr> = None;
                for &(i, t) in &terms {
                    let iv = &probe.inputs[i];
                    let iw = iv.width;
                    let mut v = iv.expr;
                    let full_in = mask(iv.in_bits);
                    if (t.m & full_in) != full_in || iw.bits() > 64 {
                        let km = mk_k(cx, iw, t.m & full_in)?;
                        v = cx.and(v, km)?;
                    }
                    if t.flip != 0 {
                        let kf = mk_k(cx, iw, t.flip)?;
                        v = cx.xor(v, kf)?;
                    }
                    if t.shift != 0 {
                        let ks = mk_k(cx, iw, u64::from(t.shift))?;
                        v = cx.lshr(v, ks)?;
                    }
                    v = resize_expr(cx, v, w)?;
                    let neg = negative(t.a);
                    let a = if neg { t.a.wrapping_neg() & m } else { t.a & m };
                    if a != 1 {
                        if matches!(self, Form::Pieces { .. }) && a.is_power_of_two() {
                            let ks = mk_k(cx, w, u64::from(a.trailing_zeros()))?;
                            v = cx.shl(v, ks)?;
                        } else {
                            let ka = mk_k(cx, w, a)?;
                            v = cx.mul(v, ka)?;
                        }
                    }
                    acc = Some(match (acc, neg) {
                        (None, false) => v,
                        (None, true) => cx.neg(v)?,
                        (Some(prev), false) => cx.add(prev, v)?,
                        (Some(prev), true) => cx.sub(prev, v)?,
                    });
                }

                match acc {
                    None if xor_top => mk_k(cx, w, top),
                    None => mk_k(cx, w, k),
                    Some(a) if xor_top => {
                        let kt = mk_k(cx, w, top)?;
                        cx.xor(a, kt)
                    }
                    Some(a) if k == 0 => Ok(a),
                    Some(a) if negative(k) => {
                        let kc = mk_k(cx, w, k.wrapping_neg() & m)?;
                        cx.sub(a, kc)
                    }
                    Some(a) => {
                        let kc = mk_k(cx, w, k)?;
                        cx.add(a, kc)
                    }
                }
            }
        }
    }
}

/// Fit one input's single term from per-bit additive weights `weights[b]` (mod `m`):
/// every nonzero weight must equal `±a * 2^(b - shift)` for one scale `a` and shift `shift`.
pub(crate) fn term_of(weights: &[u64], m: u64) -> Option<Option<Term>> {
    let Some(b0) = weights.iter().position(|&w| w != 0) else {
        return Some(None);
    };
    let w0 = weights[b0];
    for shift in [0u32, b0 as u32] {
        let unit = |b: usize| -> Option<u64> {
            let e = (b as u32).checked_sub(shift)?;
            Some(if e >= 64 { 0 } else { 1u64 << e })
        };
        let Some(u0) = unit(b0) else {
            continue;
        };
        if u0 == 0 || !w0.is_multiple_of(u0) {
            continue;
        }
        let a0 = (w0 / u0) & m;
        let mut best: Option<Term> = None;
        for a in [a0, a0.wrapping_neg() & m] {
            let mut t = Term {
                a,
                m: 0,
                flip: 0,
                shift,
            };
            let mut fits = true;
            for (b, &w) in weights.iter().enumerate() {
                if w == 0 {
                    continue;
                }
                let Some(u) = unit(b) else {
                    fits = false;
                    break;
                };
                let plus = a.wrapping_mul(u) & m;
                let bit = 1u64 << b;
                if w == plus {
                    t.m |= bit;
                } else if w == (plus.wrapping_neg() & m) {
                    t.m |= bit;
                    t.flip |= bit;
                } else {
                    fits = false;
                    break;
                }
            }
            let rank = |t: &Term| (t.flip != 0, t.a > (m >> 1), t.flip.count_ones());
            if fits && best.is_none_or(|b| rank(&t) < rank(&b)) {
                best = Some(t);
            }
        }
        if let Some(t) = best {
            return Some(Some(t));
        }
    }
    None
}

/// Decompose per-bit additive weights into multiple shifted/scaled pieces when no single
/// [`Term`] covers all bits (e.g. byte swaps / rotations / split fields).
pub(crate) fn pieces_of(weights: &[u64], m: u64) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::new();
    for (b, &w) in (0u32..).zip(weights) {
        if w == 0 {
            continue;
        }
        let neg = w > (m >> 1) && w != (m >> 1) + 1;
        let size = if neg { w.wrapping_neg() & m } else { w };
        let e = size.trailing_zeros();
        let odd = size >> e;
        let (a, shift) = if b >= e {
            (odd, b - e)
        } else {
            (odd.wrapping_shl(e - b) & m, 0)
        };
        let bit = 1u64 << b;
        let flip = if neg { bit } else { 0 };
        match out.iter_mut().find(|t| t.a == a && t.shift == shift) {
            Some(t) => {
                t.m |= bit;
                t.flip |= flip;
            }
            None => out.push(Term {
                a,
                m: bit,
                flip,
                shift,
            }),
        }
    }
    out
}

/// Unit-bit evaluation table collected by [`fit_constant_or_affine`] and reused by `bitwise`.
pub(crate) struct UnitSamples {
    pub k0: u64,
    pub units: Vec<Vec<u64>>,
    pub moved: u64,
}

/// Try constant check first (cheapest: 1 + `check_points` evaluations).
pub(crate) fn fit_constant(
    cx: &mut Context,
    probe: &mut Probe,
    check_points: usize,
) -> Option<u64> {
    let base = probe.base_zero_point();
    let k0 = probe.eval(cx, &base)?;
    if probe.n_inputs() == 0 {
        return Some(k0);
    }
    for p in 0..check_points {
        let pt = probe.sample_point(p as u64, 0x101);
        if probe.eval(cx, &pt)? != k0 {
            return None;
        }
    }
    Some(k0)
}

/// Fit `Form::Xor`, `Form::Lin`, `Form::Pieces`, or `Form::Low`, returning the fitted form
/// alongside the collected unit-bit samples (for reuse by `bitwise::fit`).
pub(crate) fn fit_affine_and_xor(
    cx: &mut Context,
    probe: &mut Probe,
    check_points: usize,
    allow_xor: bool,
    allow_lin: bool,
    allow_pieces: bool,
    allow_low: bool,
) -> (Option<Form>, Option<UnitSamples>) {
    let n = probe.n_inputs();
    let m = probe.root_mask;
    let bits = probe.root_bits;
    let in_bits: Vec<u32> = probe.inputs.iter().map(|v| v.in_bits).collect();

    let mut point = probe.base_zero_point();
    let Some(k0) = probe.eval(cx, &point) else {
        return (None, None);
    };

    let agrees = |cx: &mut Context, probe: &mut Probe, form: &Form| -> Option<bool> {
        for p in 0..check_points {
            let pt = probe.sample_point(p as u64, 0);
            if probe.eval(cx, &pt)? != form.at(&pt, &in_bits, m) {
                return Some(false);
            }
        }
        Some(true)
    };

    // Masked XOR check (when n > 1 and all fixed_ones == 0 so `domain_mask` toggles cleanly).
    if allow_xor && n > 1 && probe.zero_is_legal() {
        let mut masks = Vec::with_capacity(n);
        let mut ok = true;
        for i in 0..n {
            point[i] = probe.inputs[i].domain_mask;
            match probe.eval(cx, &point) {
                Some(v) => masks.push((v ^ k0) & m),
                None => {
                    ok = false;
                    break;
                }
            }
            point[i] = 0;
        }
        if ok {
            let form = Form::Xor { k: k0, masks };
            if agrees(cx, probe, &form) == Some(true) {
                return (Some(form), None);
            }
        }
    }

    // Collect unit-bit evaluations around `base_zero_point`.
    let mut unit: Vec<Vec<u64>> = Vec::with_capacity(n);
    let mut moved = 0u64;
    for i in 0..n {
        let base_i = point[i];
        let free_i = probe.inputs[i].free_mask;
        let mut values = Vec::with_capacity(in_bits[i] as usize);
        for b in 0..in_bits[i] {
            if (free_i >> b) & 1 == 0 {
                values.push(k0);
                continue;
            }
            point[i] = base_i ^ (1u64 << b);
            let Some(v) = probe.eval(cx, &point) else {
                return (None, None);
            };
            moved |= v ^ k0;
            values.push(v);
        }
        point[i] = base_i;
        unit.push(values);
    }
    for p in 0..check_points {
        let pt = probe.sample_point(p as u64, 0);
        let Some(v) = probe.eval(cx, &pt) else {
            return (None, None);
        };
        moved |= (v ^ k0) & m;
    }

    let unit_samples = UnitSamples {
        k0,
        units: unit,
        moved,
    };

    if !(allow_lin || allow_pieces || allow_low) {
        return (None, Some(unit_samples));
    }

    let low = 64 - unit_samples.moved.leading_zeros();
    let widths_to_try: &[u32] = if allow_low && low > 0 && low < bits {
        &[bits, low]
    } else {
        &[bits]
    };

    let base_pt = probe.base_zero_point();
    for &w in widths_to_try {
        if w == 0 {
            continue;
        }
        let mw = mask(w);
        let mut pieces: Vec<(usize, Term)> = Vec::new();
        let mut single = true;
        for (i, values) in unit_samples.units.iter().enumerate() {
            let weights: Vec<u64> = values.iter().map(|v| v.wrapping_sub(k0) & mw).collect();
            match term_of(&weights, mw) {
                Some(t) => pieces.extend(t.map(|t| (i, t))),
                None => {
                    single = false;
                    if !allow_pieces {
                        break;
                    }
                    pieces.extend(pieces_of(&weights, mw).into_iter().map(|t| (i, t)));
                }
            }
        }
        if !single && !allow_pieces {
            continue;
        }
        if single && !allow_lin && w == bits {
            continue;
        }
        let k = pieces.iter().fold(k0, |acc, &(i, t)| {
            acc.wrapping_sub(t.at(base_pt[i], in_bits[i]))
        }) & mw;
        let lin = if single {
            Form::Lin {
                k,
                terms: (0..n)
                    .map(|i| pieces.iter().find(|(j, _)| *j == i).map(|&(_, t)| t))
                    .collect(),
            }
        } else {
            Form::Pieces { k, terms: pieces }
        };
        let form = if w < bits {
            Form::Low {
                w,
                high: k0 & !mw & m,
                inner: Box::new(lin),
            }
        } else {
            lin
        };
        if agrees(cx, probe, &form) == Some(true) {
            return (Some(form), Some(unit_samples));
        }
    }

    (None, Some(unit_samples))
}

/// Grey-box carried-sum recovery: checks whether `root` computes the carry-out or shifted sum
/// `trunc_or_zext(((zext(a) + zext(b)) >> shift))` (or `((a + b) >> shift)`) of an internal
/// `Add` node `(a, b)` inside `probe.order`.
pub(crate) fn fit_carried_sum(cx: &mut Context, probe: &mut Probe) -> Result<Option<Expr>, Error> {
    const PROBE_PTS: usize = 16;
    let w = probe.root_width;
    let m = probe.root_mask;

    // Collect distinct internal `Add` nodes of width `<= 64`.
    let mut add_pairs: Vec<(u32, u32, u32)> = Vec::new();
    for &id in &probe.order {
        if id == probe.root_id {
            continue;
        }
        let n = cx.node(id);
        if n.op == OpCode::Add && n.width > 1 && n.width <= 64 {
            add_pairs.push((n.a, n.b, u32::from(n.width)));
        }
        if add_pairs.len() >= 16 {
            break;
        }
    }
    if add_pairs.is_empty() {
        return Ok(None);
    }

    let pts: Vec<Vec<u64>> = (0..PROBE_PTS)
        .map(|p| probe.sample_point(p as u64, 0xca77))
        .collect();
    let mut root_vals = Vec::with_capacity(PROBE_PTS);
    for pt in &pts {
        let Some(v) = probe.eval(cx, pt) else {
            return Ok(None);
        };
        root_vals.push(v);
    }

    for (a_id, b_id, aw) in add_pairs {
        let am = mask(aw);
        let mut avs = Vec::with_capacity(PROBE_PTS);
        let mut bvs = Vec::with_capacity(PROBE_PTS);
        let mut ok = true;
        for pt in &pts {
            let Some(vals) = probe.eval_node_ids(cx, &[a_id, b_id], pt) else {
                ok = false;
                break;
            };
            avs.push(vals[0] & am);
            bvs.push(vals[1] & am);
        }
        if !ok {
            continue;
        }

        // Check carry-out bit `(u128(a) + u128(b)) >> aw` (equivalent to `(a + b) <u a`).
        if root_vals
            .iter()
            .enumerate()
            .all(|(k, &rv)| rv == (((u128::from(avs[k]) + u128::from(bvs[k])) >> aw) as u64 & m))
        {
            let a_e = cx.handle(a_id);
            let b_e = cx.handle(b_id);
            let sum = cx.add(a_e, b_e)?;
            let carry = cx.ult(sum, a_e)?;
            let cand = resize_expr(cx, carry, w)?;
            return Ok(Some(cand));
        }

        // Check wide shifted sum `((zext(a) + zext(b)) >> s)` for shifts up to `aw`.
        let Some(wide_w) = Width::new(u16::try_from(aw + 1).unwrap_or(128)).ok() else {
            continue;
        };
        for s in 1..aw {
            if root_vals.iter().enumerate().all(|(k, &rv)| {
                let wide_sum = (u128::from(avs[k]) + u128::from(bvs[k])) >> s;
                rv == (wide_sum as u64 & m)
            }) {
                let a_e = cx.zext(cx.handle(a_id), wide_w)?;
                let b_e = cx.zext(cx.handle(b_id), wide_w)?;
                let sum = cx.add(a_e, b_e)?;
                let ks = cx.constant(&BitVec::wrapping_from_u64(wide_w, u64::from(s)))?;
                let shifted = cx.lshr(sum, ks)?;
                let cand = resize_expr(cx, shifted, w)?;
                return Ok(Some(cand));
            }
        }
    }
    Ok(None)
}
