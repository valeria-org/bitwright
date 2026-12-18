//! The xor pass: `k ⊕ ⊕ᵢ (aᵢ & mᵢ)` over GF(2)^W.
//!
//! A node's form is computed from its operands' forms: `^`, `~x = x ⊕ ones`, `&` with a
//! constant (masks every term), `|` with a constant (`x | c = (x & ~c) ⊕ c`), and `|` of
//! operands the facts prove disjoint. Anything else is an atom with mask all-ones. Forms over
//! [`MAX_TERMS`] atoms are atomized; such an xor keeps its whole form
//! ([`Whole`](super::forms::Whole), up to 1024 terms), and an xor in which a term meets one
//! inside it is taken apart ([`sum_of`]), so terms cancel through xors of that length. The
//! form is re-emitted canonically (atoms in the context's order, a full mask as the bare atom,
//! the constant last, an all-ones constant as `~`) and replaces the node only when the region
//! above the atoms gets strictly smaller. Cancels boolean (xor) masking. Selects among the
//! terms are read as products of a bit and a value, which meet across selects (see
//! [`gated`](super::gated)).

use super::{Fin, PassKind, Runner, Step, Stop, disjoint, finish, worth_building};
use crate::BitVec;
use crate::engine::budget::Counter;
use crate::expr::{Context, OpCode};
use crate::facts::known::{bv_and, bv_not, bv_xor};
use crate::ops::{BinOp, UnOp};

/// The most terms a form keeps before its node is treated as an atom.
pub(crate) const MAX_TERMS: usize = 64;
/// One pass-work unit pays for eight XOR term reads.
pub(super) const TERMS_PER_WORK: usize = 8;

/// `konst ⊕ ⊕ (atom & mask)`, terms sorted by atom index, no zero masks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Form {
    konst: BitVec,
    terms: Vec<(u32, BitVec)>,
    pub(super) fin: Fin,
}

impl Form {
    /// The constant and the terms (atom, mask).
    pub(crate) fn konst_terms(&self) -> (&BitVec, &[(u32, BitVec)]) {
        (&self.konst, &self.terms)
    }
}

impl super::forms::Parts for Form {
    fn parts(&self) -> (&BitVec, &[(u32, BitVec)], Fin) {
        (&self.konst, &self.terms, self.fin)
    }

    fn from_parts(konst: BitVec, terms: Vec<(u32, BitVec)>, fin: Fin) -> Form {
        Form { konst, terms, fin }
    }
}

impl super::forms::Sum for Form {
    fn join(a: &BitVec, b: &BitVec) -> BitVec {
        bv_xor(a, b)
    }

    fn scale(outer: &BitVec, inner: &BitVec) -> BitVec {
        bv_and(outer, inner)
    }
}

impl Form {
    fn atom(n: u32, w: crate::Width) -> Form {
        Form {
            konst: BitVec::zero(w),
            terms: vec![(n, BitVec::ones(w))],
            fin: Fin::FINAL,
        }
    }

    pub(super) fn is_atom_of(&self, n: u32) -> bool {
        self.konst.is_zero()
            && self.terms.len() == 1
            && self.terms[0].0 == n
            && self.terms[0].1.is_ones()
    }

    fn mask(mut self, m: &BitVec) -> Form {
        self.konst = bv_and(&self.konst, m);
        self.terms.retain_mut(|(_, k)| {
            *k = bv_and(k, m);
            !k.is_zero()
        });
        self
    }

    pub(super) fn xor(&self, o: &Form) -> Form {
        let mut terms = Vec::with_capacity(self.terms.len() + o.terms.len());
        let (mut i, mut j) = (0, 0);
        while i < self.terms.len() || j < o.terms.len() {
            let pick = match (self.terms.get(i), o.terms.get(j)) {
                (Some(a), Some(b)) if a.0 == b.0 => {
                    i += 1;
                    j += 1;
                    (a.0, bv_xor(&a.1, &b.1))
                }
                (Some(a), Some(b)) if a.0 < b.0 => {
                    i += 1;
                    *a
                }
                (Some(a), None) => {
                    i += 1;
                    *a
                }
                (_, Some(b)) => {
                    j += 1;
                    *b
                }
                (None, None) => break,
            };
            if !pick.1.is_zero() {
                terms.push(pick);
            }
        }
        Form {
            konst: bv_xor(&self.konst, &o.konst),
            terms,
            fin: self.fin.and(o.fin),
        }
    }

    fn xor_const(mut self, c: &BitVec) -> Form {
        self.konst = bv_xor(&self.konst, c);
        self
    }
}

fn xor_node(cx: &Context, i: u32) -> bool {
    let n = cx.node(i);
    matches!(
        n.op,
        OpCode::Xor | OpCode::Not | OpCode::And | OpCode::Or | OpCode::Const
    ) || (matches!(n.op, OpCode::Add | OpCode::Sub) && (cx.is_const(n.a) || cx.is_const(n.b)))
}

pub(in crate::engine) fn form_of(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
) -> Result<Form, Stop> {
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((i, expanded)) = stack.pop() {
        if r.xor.cache.contains(i) {
            continue;
        }
        let node = cx.node(i);
        if !xor_node(cx, i)
            || (node.op == OpCode::And && !cx.is_const(node.a) && !cx.is_const(node.b))
        {
            r.xor.cache.insert(i, Form::atom(i, cx.width_of(i)));
            continue;
        }
        if !expanded {
            stack.push((i, true));
            for c in node.children() {
                if !r.xor.cache.contains(c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        r.meter.charge(Counter::PassWork, 1)?;
        let reads = node.children().map(|id| r.xor.cache.term_count(id)).sum();
        r.xor
            .term_work
            .charge(&mut r.meter, reads, TERMS_PER_WORK)?;
        let (f, met) = compute(r, cx, i)?;
        if f.terms.len() <= MAX_TERMS {
            r.xor.cache.insert(i, f);
            continue;
        }
        // Over the cap: an atom, which keeps its whole form for the xors over it.
        r.stats.passes.entry("xor").or_default().atomized += 1;
        let atom = Form {
            fin: f.fin,
            ..Form::atom(i, cx.width_of(i))
        };
        r.xor.whole.keep(i, f, met, &mut |count| {
            r.xor.term_work.charge(&mut r.meter, count, TERMS_PER_WORK)
        })?;
        r.xor.cache.insert(i, atom);
    }
    r.xor
        .term_work
        .charge(&mut r.meter, r.xor.cache.term_count(root), TERMS_PER_WORK)?;
    Ok(r.xor
        .cache
        .get(root)
        .expect("the root's form was just computed"))
}

/// The form of `i` from its operands' (cached) forms, and whether terms met in it (see
/// [`sum_of`]).
fn compute(r: &mut Runner<'_, '_>, cx: &mut Context, i: u32) -> Result<(Form, bool), Stop> {
    let node = cx.node(i);
    let w = cx.width_of(i);
    let get = |r: &Runner<'_, '_>, j: u32| {
        r.xor
            .cache
            .get(j)
            .expect("operands' forms are computed first")
    };
    let form = match node.op {
        OpCode::Const => Form {
            konst: cx.const_val(i).unwrap_or(BitVec::zero(w)),
            terms: Vec::new(),
            fin: Fin::FINAL,
        },
        OpCode::Xor => return sum_of(r, &get(r, node.a), &get(r, node.b)),
        OpCode::Not => get(r, node.a).xor_const(&BitVec::ones(w)),
        OpCode::And => match (cx.const_val(node.a), cx.const_val(node.b)) {
            (Some(m), _) => get(r, node.b).mask(&m),
            (_, Some(m)) => get(r, node.a).mask(&m),
            _ => Form::atom(i, w),
        },
        OpCode::Or => match (cx.const_val(node.a), cx.const_val(node.b)) {
            (Some(c), _) => get(r, node.b).mask(&bv_not(&c)).xor_const(&c),
            (_, Some(c)) => get(r, node.a).mask(&bv_not(&c)).xor_const(&c),
            _ => {
                let (disjoint, fina, finb) = disjoint(r, cx, node.a, node.b)?;
                if disjoint {
                    // The form relies on what proved the operands disjoint.
                    let (mut f, met) = sum_of(r, &get(r, node.a), &get(r, node.b))?;
                    f.fin = f.fin.and(fina).and(finb);
                    return Ok((f, met));
                }
                Form {
                    fin: fina.and(finb).unchanged(),
                    ..Form::atom(i, w)
                }
            }
        },
        OpCode::Add | OpCode::Sub => {
            let pair = match (node.op, cx.const_val(node.a), cx.const_val(node.b)) {
                (OpCode::Add, None, Some(c)) => Some((node.a, c, false)),
                (OpCode::Add, Some(c), None) => Some((node.b, c, false)),
                (OpCode::Sub, None, Some(c)) => {
                    Some((node.a, BitVec::un_unchecked(UnOp::Neg, &c), false))
                }
                (OpCode::Sub, Some(c), None) => Some((node.b, c, true)),
                _ => None,
            };
            if let Some((var_id, c_bv, neg_var)) = pair {
                let (kb_opt, kfin) = super::known(r, cx, var_id)?;
                let kb = kb_opt.unwrap_or_else(|| crate::facts::KnownBits::unknown(w));
                let flip_opt = if neg_var {
                    let kb_not = crate::facts::KnownBits::new(kb.known_one(), kb.known_zero())
                        .expect("known_one and known_zero are disjoint");
                    super::linear::add_const_bitwise_xor(&kb_not, &c_bv, true).map(|f| bv_not(&f))
                } else {
                    super::linear::add_const_bitwise_xor(&kb, &c_bv, false)
                };
                if let Some(flip) = flip_opt {
                    let mut f = get(r, var_id).xor_const(&flip);
                    f.fin = f.fin.and(kfin);
                    f
                } else {
                    Form {
                        fin: kfin.unchanged(),
                        ..Form::atom(i, w)
                    }
                }
            } else {
                Form::atom(i, w)
            }
        }
        _ => Form::atom(i, w),
    };
    Ok((form, false))
}

/// The xor of the forms `a` and `b` of a node's operands, and whether terms met in it: two
/// terms of one atom, in the forms themselves or out of sight, one of them inside an xor over
/// [`MAX_TERMS`] that is an atom here (see [`Whole`](super::forms::Whole)). Those xors are
/// then taken apart, so the terms cancel: `(v0 ^ … ^ v99) ^ v0` is the other 99 terms.
fn sum_of(r: &mut Runner<'_, '_>, a: &Form, b: &Form) -> Result<(Form, bool), Stop> {
    let f = a.xor(b);
    let met = f.terms.len() < a.terms.len() + b.terms.len();
    let whole = r.xor.whole.meeting(a, b, &f, &mut |count| {
        r.xor.term_work.charge(&mut r.meter, count, TERMS_PER_WORK)
    })?;
    Ok(match whole {
        Some(whole) => (whole, true),
        None => (f, met),
    })
}

/// one pair of equally placed slices in an XOR form merged:
/// `extract(a) ^ extract(b)` is `extract(a ^ b)`. The candidate has one
/// fewer live node, and is committed by the usual sharing-aware rule.
/// Obfuscated code may write one complement with `trunc(a ^ b)` and the
/// other with `trunc(a) ^ trunc(b)`.
fn merge_extract_pair(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    let mut pair = None;
    let mut next = std::collections::HashMap::new();
    for (i, (term, mask)) in form.terms.iter().enumerate().rev() {
        let a = cx.node(*term);
        if a.op == OpCode::Extract && mask.is_ones() {
            let key = (a.b, a.width, cx.wid(a.a));
            if let Some((j, b)) = next.insert(key, (i, a)) {
                pair = Some((i, j, a, b));
            }
        }
    }
    let Some((i, j, a, b)) = pair else {
        return Ok(None);
    };
    let before = cx.len() as u32;
    let merged = r.build(cx, |cx| {
        let inner = cx.c_bin(BinOp::Xor, a.a, b.a)?;
        cx.c_extract(inner, a.b as u16, a.width)
    })?;
    let mut next = form.clone();
    next.terms.remove(j);
    next.terms.remove(i);
    next = next.xor(&Form::atom(merged, cx.width_of(n)));
    let e = emit(r, cx, &next)?;
    let mut stops: Vec<u32> = form
        .terms
        .iter()
        .enumerate()
        .filter_map(|(k, (atom, _))| (k != i && k != j).then_some(*atom))
        .collect();
    stops.extend([a.a, b.a]);
    Ok(Some(finish(
        r,
        cx,
        PassKind::Xor,
        n,
        e,
        before,
        &stops,
        form.fin,
    )?))
}

/// Whether `form` is emitted as `(⊕ (aᵢ & (mᵢ | k))) | k`: its constant `k` misses every mask
/// (the terms are 0 where `k` is 1, so or and xor agree), and some mask covers everything `k`
/// does not, so that term needs no mask (`x | c`, read as `(x & ~c) ⊕ c`, comes back as itself).
fn or_form(form: &Form) -> bool {
    let k = &form.konst;
    !k.is_zero()
        && form.terms.iter().all(|(_, m)| bv_and(m, k).is_zero())
        && form
            .terms
            .iter()
            .any(|(_, m)| crate::facts::known::bv_or(m, k).is_ones())
}

pub(super) fn emit(r: &mut Runner<'_, '_>, cx: &mut Context, form: &Form) -> Result<u32, Stop> {
    let or = or_form(form);
    let mut terms = form.terms.clone();
    if or {
        for (_, m) in terms.iter_mut() {
            *m = crate::facts::known::bv_or(m, &form.konst);
        }
    }
    terms.sort_by(|a, b| cx.order(a.0, b.0));
    let mut acc: Option<u32> = None;
    for (a, m) in &terms {
        r.meter.charge(Counter::PassWork, 1)?;
        let t = if m.is_ones() {
            *a
        } else {
            let (a, m) = (*a, *m);
            r.build(cx, |cx| {
                let c = cx.mk_const(&m)?;
                cx.c_bin(BinOp::And, a, c)
            })?
        };
        acc = Some(match acc {
            None => t,
            Some(x) => r.build(cx, |cx| cx.c_bin(BinOp::Xor, x, t))?,
        });
    }
    let k = form.konst;
    r.meter.check()?;
    match acc {
        None => r.build(cx, |cx| cx.mk_const(&k)),
        Some(x) if k.is_zero() => Ok(x),
        Some(x) if or => r.build(cx, |cx| {
            let c = cx.mk_const(&k)?;
            cx.c_bin(BinOp::Or, x, c)
        }),
        Some(x) if k.is_ones() => r.build(cx, |cx| cx.c_un(UnOp::Not, x)),
        Some(x) => r.build(cx, |cx| {
            let c = cx.mk_const(&k)?;
            cx.c_bin(BinOp::Xor, x, c)
        }),
    }
}

/// The xor pass at `n`. What a candidate it declines contributes stays in the result (see the
/// linear pass's `step`).
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let op = cx.node(n).op;
    let mut declined = Fin::FINAL;
    // Bits of one word met as a parity before anything regroups them (see `parity`).
    if matches!(op, OpCode::Xor | OpCode::Not) && cx.wid(n) == 1 {
        let form = form_of(r, cx, n)?;
        match parity(r, cx, n, &form)? {
            Some(Step::Normal(f)) => declined = f,
            Some(step) => return Ok(step),
            None => {}
        }
    }
    // Multi-atom and cast-crossing GF(2)-affine maps through shifts, rotations, permutations,
    // slices, and extensions (see `gf2`).
    if super::gf2::can_root(cx, n) {
        match super::gf2::step(r, cx, n)? {
            Some(Step::Normal(f)) => declined = f,
            Some(step) => return Ok(step),
            None => {}
        }
    }
    if op == OpCode::Xor {
        let node = cx.node(n);
        let xor_pair = match (cx.const_val(node.a), cx.const_val(node.b)) {
            (None, Some(k)) => Some((node.a, k)),
            (Some(k), None) => Some((node.b, k)),
            _ => None,
        };
        if let Some((inner, k_bv)) = xor_pair {
            let inn = cx.node(inner);
            let add_pair = match inn.op {
                OpCode::Add => match (cx.const_val(inn.a), cx.const_val(inn.b)) {
                    (None, Some(c)) => Some((inn.a, c)),
                    (Some(c), None) => Some((inn.b, c)),
                    _ => None,
                },
                OpCode::Sub => cx
                    .const_val(inn.b)
                    .filter(|_| cx.const_val(inn.a).is_none())
                    .map(|c| (inn.a, BitVec::un_unchecked(UnOp::Neg, &c))),
                _ => None,
            };
            if let Some((p, c_bv)) = add_pair
                && !c_bv.is_ones()
            {
                let w = cx.width_of(n);
                let (kb_opt, kfin) = super::known(r, cx, p)?;
                if let Some(kb) = kb_opt {
                    let tz = crate::facts::known::trailing_zeros(&bv_not(&kb.known_zero()));
                    if tz > 0 && tz < u32::from(w.bits()) {
                        let low = crate::facts::known::low_mask(w, tz);
                        let c_lo = bv_and(&c_bv, &low);
                        let c_hi = bv_and(&c_bv, &bv_not(&low));
                        if !c_lo.is_zero() && !c_hi.is_zero() && bv_and(&k_bv, &low) == c_lo {
                            let new_k = bv_xor(&k_bv, &c_lo);
                            let before = cx.len() as u32;
                            let e = r.build(cx, |cx| {
                                let ch = cx.mk_const(&c_hi)?;
                                let sum = cx.c_bin(BinOp::Add, p, ch)?;
                                if new_k.is_zero() {
                                    Ok(sum)
                                } else if new_k.is_ones() {
                                    cx.c_un(UnOp::Not, sum)
                                } else {
                                    let nk = cx.mk_const(&new_k)?;
                                    cx.c_bin(BinOp::Xor, sum, nk)
                                }
                            })?;
                            match super::finish_with(
                                r,
                                cx,
                                PassKind::Xor,
                                n,
                                e,
                                before,
                                &[p],
                                kfin,
                                true,
                            )? {
                                Step::Normal(f) => declined = declined.and(f),
                                step => return Ok(step),
                            }
                        } else {
                            declined = declined.and(kfin.unchanged());
                        }
                    } else {
                        declined = declined.and(kfin.unchanged());
                    }
                } else {
                    declined = declined.and(kfin.unchanged());
                }
            } else if inn.op == OpCode::Concat {
                let (hi, lo) = (inn.a, inn.b);
                let wl = cx.width_of(lo);
                let wh = cx.width_of(hi);
                if let (Ok(k_lo), Ok(k_hi)) = (k_bv.extract(0, wl), k_bv.extract(wl.bits(), wh)) {
                    let cancel_extract = |cx: &Context, part: u32, kp: &BitVec| -> Option<u32> {
                        let pn = cx.node(part);
                        if pn.op != OpCode::Extract {
                            return None;
                        }
                        let off = u16::try_from(pn.b).ok()?;
                        let xi = cx.node(pn.a);
                        if xi.op != OpCode::Xor {
                            return None;
                        }
                        let (base, c_bv) = match (cx.const_val(xi.a), cx.const_val(xi.b)) {
                            (Some(c), None) => (xi.b, c),
                            (None, Some(c)) => (xi.a, c),
                            _ => return None,
                        };
                        (c_bv.extract(off, kp.width()).ok().as_ref() == Some(kp)).then_some(base)
                    };
                    let hi_ext_base = (!k_hi.is_zero())
                        .then(|| cancel_extract(cx, hi, &k_hi))
                        .flatten();
                    let lo_ext_base = (!k_lo.is_zero())
                        .then(|| cancel_extract(cx, lo, &k_lo))
                        .flatten();
                    if hi_ext_base.is_some() || lo_ext_base.is_some() {
                        let before = cx.len() as u32;
                        let part_xor =
                            |cx: &mut Context, p: u32, ext_base: Option<u32>, kp: &BitVec| {
                                if kp.is_zero() {
                                    Ok(p)
                                } else if let Some(base) = ext_base {
                                    let pn = cx.node(p);
                                    let off = pn.b as u16;
                                    let pw = pn.width;
                                    cx.c_extract(base, off, pw)
                                } else if kp.is_ones() {
                                    cx.c_un(UnOp::Not, p)
                                } else {
                                    let kc = cx.mk_const(kp)?;
                                    cx.c_bin(BinOp::Xor, p, kc)
                                }
                            };
                        let e = r.build(cx, |cx| {
                            let nh = part_xor(cx, hi, hi_ext_base, &k_hi)?;
                            let nl = part_xor(cx, lo, lo_ext_base, &k_lo)?;
                            cx.c_concat(nh, nl)
                        })?;
                        let stops = [hi_ext_base.unwrap_or(hi), lo_ext_base.unwrap_or(lo)];
                        match finish(r, cx, PassKind::Xor, n, e, before, &stops, Fin::FINAL)? {
                            Step::Normal(f) => declined = declined.and(f),
                            step => return Ok(step),
                        }
                    }
                }
            }
        }
    }
    if !matches!(op, OpCode::Xor | OpCode::Not | OpCode::And | OpCode::Or) {
        return Ok(Step::Normal(declined));
    }
    let form = form_of(r, cx, n)?;
    match merge_extract_pair(r, cx, n, &form)? {
        Some(Step::Normal(f)) => declined = declined.and(f),
        Some(step) => return Ok(step),
        None => {}
    }
    // Selects of one value, or under one condition, meet as products (see `gated`).
    match super::gated::step(r, cx, n)? {
        Some(Step::Normal(f)) => declined = declined.and(f),
        Some(step) => return Ok(step),
        None => {}
    }
    let last = if form.is_atom_of(n) {
        // An xor over the cap in which terms met is written out again, from its whole form.
        match r.xor.whole.met(n, |count| {
            r.xor.term_work.charge(&mut r.meter, count, TERMS_PER_WORK)
        })? {
            Some(whole) => plain(r, cx, n, whole)?,
            None => Step::Normal(form.fin),
        }
    } else {
        plain(r, cx, n, form)?
    };
    Ok(match last {
        Step::Normal(f) => Step::Normal(f.and(declined)),
        step => step,
    })
}

/// The xor pass at `n` over its form as computed.
fn plain(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32, mut form: Form) -> Result<Step, Stop> {
    // A pure XOR tree is flattened into disjoint occurrences of its atoms, with
    // pairs cancelled. If these atoms and their joining XORs already account for
    // the entire tree, at most terms.len() - 1 gates can die. Re-emission needs
    // that many, so a walk to count the dying gates cannot find a saving.
    const PURE_XOR: u128 = (1 << OpCode::Sym as u8) | (1 << OpCode::Xor as u8);
    let meta = &cx.meta[n as usize];
    if meta.ops & !PURE_XOR == 0 && meta.tree != u32::MAX && !form.terms.is_empty() {
        r.xor
            .term_work
            .charge(&mut r.meter, form.terms.len(), TERMS_PER_WORK)?;
        let joins = form.terms.len() as u64 - 1;
        let atoms: u64 = form
            .terms
            .iter()
            .map(|(i, _)| u64::from(cx.meta[*i as usize].tree))
            .sum();
        if atoms + joins == u64::from(meta.tree) {
            return Ok(Step::Normal(form.fin));
        }
    }
    let mut atoms: Vec<u32> = form.terms.iter().map(|t| t.0).collect();
    atoms.sort_unstable();
    // Upper bound (it follows `emit`): a constant and an and per partial mask (masks covering
    // the constant in the or form), an xor per extra term, and the constant (a `~` for
    // all-ones, a constant and an xor or an or otherwise).
    let t = form.terms.len() as u32;
    let or = or_form(&form);
    let masked = form
        .terms
        .iter()
        .filter(|(_, m)| {
            !if or {
                crate::facts::known::bv_or(m, &form.konst).is_ones()
            } else {
                m.is_ones()
            }
        })
        .count() as u32;
    let konst = if t == 0 {
        1
    } else if form.konst.is_zero() {
        0
    } else if form.konst.is_ones() {
        1
    } else {
        2
    };
    let estimate = 2 * masked + t.saturating_sub(1) + konst;
    // The constant goes into the arms of a select of two constants among the terms
    // (`select(c, k1, k2) ^ x ^ k` is `select(c, k1 ^ k, k2 ^ k) ^ x`): where that select
    // dies, the xor with the constant goes with it. Only where the other terms are read
    // nowhere else (as `n` counts readers: see `few_readers`): a word read again elsewhere
    // keeps `x ^ k` as the base its other readers (lane sums, carry chains) are taken
    // against, and new arms would split it. Nor into a select with a zero arm: that is the
    // condition's bits under a mask (`select(c, 16, 0)` is bit 4 of a word moved there), which
    // the bitwise passes read as such, and two arms that are not would hide it.
    let const_arms = |cx: &Context, a: u32| {
        let nd = cx.node(a);
        if nd.op != OpCode::Select {
            return None;
        }
        let (k1, k2) = (cx.const_val(nd.b)?, cx.const_val(nd.c)?);
        (!k1.is_zero() && !k2.is_zero()).then_some((nd.a, k1, k2))
    };
    if !or
        && !form.konst.is_zero()
        && let Some(i) = form
            .terms
            .iter()
            .position(|(a, m)| m.is_ones() && const_arms(cx, *a).is_some())
        && let Some((cond, k1, k2)) = const_arms(cx, form.terms[i].0)
        && {
            let mut once = true;
            for j in 0..form.terms.len() {
                if j != i {
                    let (one, fin) = super::few_readers(r, cx, n, form.terms[j].0, 1)?;
                    form.fin = form.fin.and(fin);
                    if !one {
                        once = false;
                        break;
                    }
                }
            }
            once
        }
    {
        let mut fatoms = atoms.clone();
        for a in fatoms.iter_mut() {
            if *a == form.terms[i].0 {
                *a = cond;
            }
        }
        fatoms.sort_unstable();
        fatoms.dedup();
        // The select and its two constants for the constant and its xor.
        let festimate = 2 * masked + t.saturating_sub(1) + 3;
        if worth_building(r, cx, n, &fatoms, festimate)?.is_none() {
            let before = cx.len() as u32;
            let k = form.konst;
            let s = r.build(cx, |cx| {
                let c1 = cx.mk_const(&bv_xor(&k1, &k))?;
                let c2 = cx.mk_const(&bv_xor(&k2, &k))?;
                cx.c_select(cond, c1, c2)
            })?;
            let mut folded = form.clone();
            folded.terms[i].0 = s;
            folded.konst = BitVec::zero(k.width());
            folded.terms.sort_by_key(|t| t.0);
            let e = emit(r, cx, &folded)?;
            r.explain_with(|| crate::engine::Explanation::Xor {
                konst: folded.konst,
                terms: folded
                    .terms
                    .iter()
                    .map(|&(a, m)| (cx.handle(a), m))
                    .collect(),
            });
            return finish(r, cx, PassKind::Xor, n, e, before, &fatoms, form.fin);
        }
    }
    // A constant always commits (see `shrinks`).
    if !form.terms.is_empty()
        && let Some(f) = worth_building(r, cx, n, &atoms, estimate)?
    {
        r.stats.passes.entry("xor").or_default().rejected_cost += 1;
        return Ok(Step::Normal(form.fin.and(f)));
    }
    let before = cx.len() as u32;
    let e = emit(r, cx, &form)?;
    r.explain_with(|| crate::engine::Explanation::Xor {
        konst: form.konst,
        terms: form.terms.iter().map(|&(a, m)| (cx.handle(a), m)).collect(),
    });
    finish(r, cx, PassKind::Xor, n, e, before, &atoms, form.fin)
}

/// The word and the bits of it whose parity the bit `a` is: `extract<i, 1>(x)`, or
/// `trunc<1>(popcnt(f))` of a field `f` of `x` (`x`, a slice of it, `x` under a mask).
fn parity_bits(cx: &Context, a: u32) -> Option<(u32, BitVec)> {
    let nd = cx.node(a);
    if nd.op != OpCode::Extract || nd.width != 1 {
        return None;
    }
    let lo = nd.b;
    let src = cx.node(nd.a);
    if src.op != OpCode::Popcnt || lo != 0 {
        let w = cx.width_of(nd.a);
        return (w.bits() <= 128).then(|| (nd.a, crate::facts::known::bv_shl(&BitVec::one(w), lo)));
    }
    let f = src.a;
    let fv = cx.node(f);
    match fv.op {
        OpCode::Extract if cx.wid(fv.a) <= 128 => {
            let w = cx.width_of(fv.a);
            let run = crate::facts::known::low_mask(w, u32::from(fv.width));
            Some((fv.a, crate::facts::known::bv_shl(&run, fv.b)))
        }
        OpCode::And => match (cx.const_val(fv.a), cx.const_val(fv.b)) {
            (None, Some(m)) => Some((fv.a, m)),
            (Some(m), None) => Some((fv.b, m)),
            _ => None,
        },
        _ if fv.width <= 128 && !cx.is_const(f) => Some((f, BitVec::ones(cx.width_of(f)))),
        _ => None,
    }
}

/// A bit's xor over bits of one word is their parity: `trunc<1>(popcnt(f))` for the field `f`
/// of those bits (the word, a slice of it, or the word under a mask), or the one bit left.
/// Parities of one word meet there too (a bit read twice cancels).
fn parity(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    use crate::facts::known::{leading_zeros, trailing_zeros};
    if cx.wid(n) != 1 || form.terms.len() < 2 {
        return Ok(None);
    }
    // The words, the bits of each the terms read (each once), and how many terms read it.
    let mut groups: Vec<(u32, BitVec, u32, Vec<u32>)> = Vec::new();
    let mut rest: Vec<u32> = Vec::new();
    for &(a, _) in &form.terms {
        match parity_bits(cx, a) {
            Some((x, m)) => match groups.iter_mut().find(|g| g.0 == x) {
                Some(g) => {
                    g.1 = bv_xor(&g.1, &m);
                    g.2 += 1;
                    g.3.push(a);
                }
                None => groups.push((x, m, 1, vec![a])),
            },
            None => rest.push(a),
        }
    }
    r.meter.charge(Counter::PassWork, form.terms.len() as u64)?;
    for g in groups.iter().filter(|g| g.2 < 2) {
        rest.extend(g.3.iter().copied());
    }
    groups.retain(|g| g.2 >= 2);
    if groups.is_empty() {
        return Ok(None);
    }
    // What each group's field is: the bit itself, the whole word, a run of it, or a mask.
    enum Field {
        None,
        Bit(u32),
        Whole,
        Run(u16, u16),
        Mask(BitVec),
    }
    let field_of = |cx: &Context, x: u32, m: &BitVec| -> Field {
        let w = u32::from(cx.wid(x));
        let ones = crate::facts::known::count_ones(m);
        if ones == 0 {
            return Field::None;
        }
        let lo = trailing_zeros(m);
        let hi = w - leading_zeros(m);
        if ones == 1 {
            return Field::Bit(lo);
        }
        if hi - lo == ones {
            if ones == w {
                return Field::Whole;
            }
            return Field::Run(lo as u16, ones as u16);
        }
        Field::Mask(*m)
    };
    let mut estimate = 0u32;
    let mut kept = 0u32;
    for g in &groups {
        let f = field_of(cx, g.0, &g.1);
        estimate += match f {
            Field::None => 0,
            Field::Bit(_) => 1,
            Field::Whole => 2,
            Field::Run(..) => 3,
            Field::Mask(_) => 4,
        };
        kept += u32::from(!matches!(f, Field::None));
    }
    let parts = kept + rest.len() as u32;
    estimate += parts.saturating_sub(1);
    if !form.konst.is_zero() {
        estimate += 1;
    }
    let mut atoms: Vec<u32> = groups
        .iter()
        .map(|g| g.0)
        .chain(rest.iter().copied())
        .collect();
    atoms.sort_unstable();
    atoms.dedup();
    if let Some(f) = worth_building(r, cx, n, &atoms, estimate)? {
        return Ok(Some(Step::Normal(form.fin.and(f))));
    }
    let before = cx.len() as u32;
    let mut acc: Option<u32> = None;
    for g in &groups {
        let x = g.0;
        let t = match field_of(cx, x, &g.1) {
            Field::None => continue,
            Field::Bit(b) => r.build(cx, |cx| cx.c_extract(x, b as u16, 1))?,
            field => r.build(cx, |cx| {
                let f = match &field {
                    Field::Run(lo, len) => cx.c_extract(x, *lo, *len)?,
                    Field::Mask(m) => {
                        let c = cx.mk_const(m)?;
                        cx.c_bin(BinOp::And, x, c)?
                    }
                    _ => x,
                };
                let p = cx.c_un(UnOp::Popcnt, f)?;
                cx.c_extract(p, 0, 1)
            })?,
        };
        acc = Some(match acc {
            None => t,
            Some(a) => r.build(cx, |cx| cx.c_bin(BinOp::Xor, a, t))?,
        });
    }
    for &t in &rest {
        acc = Some(match acc {
            None => t,
            Some(a) => r.build(cx, |cx| cx.c_bin(BinOp::Xor, a, t))?,
        });
    }
    let k = form.konst;
    let e = match acc {
        None => r.build(cx, |cx| cx.mk_const(&k))?,
        Some(a) if k.is_zero() => a,
        Some(a) => r.build(cx, |cx| cx.c_un(UnOp::Not, a))?,
    };
    Ok(Some(finish(
        r,
        cx,
        PassKind::Xor,
        n,
        e,
        before,
        &atoms,
        form.fin,
    )?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::Engine;
    use crate::engine::budget::{Budget, Meter};
    use crate::{BinOp, BitVec, Context, Width};

    #[test]
    fn merging_long_xor_forms_spends_term_fuel() {
        let engine = Engine::standard();
        let mut cx = Context::new();
        let mut root = cx.symbol("x0", Width::W64).unwrap();
        for i in 1..64 {
            let next = cx.symbol(format!("x{i}"), Width::W64).unwrap();
            root = cx.bin(BinOp::Xor, root, next).unwrap();
        }
        let root = root.index();
        // The chain has 63 XOR nodes, but processing their growing forms reads 2,079 terms.
        let meter = Meter::new(Budget::UNLIMITED.with_pass_work(128), None);
        let mut runner = Runner::new(&engine.inner, meter, None, None, None, &[root]);
        assert!(matches!(
            form_of(&mut runner, &mut cx, root),
            Err(Stop::Exhausted(crate::engine::Exhausted::PassWork))
        ));
        let expr = cx.handle(root);
        let form = engine.xor_form(&mut cx, expr);
        assert_eq!(form.unwrap().terms.len(), 64);
    }

    fn deobfuscated(src: &str) -> (Context, crate::Expr, crate::Expr, String) {
        let engine = Engine::builder()
            .builtin()
            .strategy(crate::engine::Strategy::deobfuscate())
            .build()
            .unwrap();
        let mut cx = Context::new();
        let e = cx
            .parse(src, &crate::ParseOptions::width(Width::W32))
            .unwrap();
        let out = engine.simplify(&mut cx, e).unwrap().expr;
        let text = cx.display(out).to_string();
        (cx, e, out, text)
    }

    /// The constant of `select(c, k1, k2) ^ v ^ k` goes into the select's arms; bits of one
    /// word xored together become their parity, and parities of one word meet.
    #[test]
    fn select_arms_take_the_constant_and_bits_become_parities() {
        let mut rng = crate::testutil::Rng(0x9a71);
        for (src, want) in [
            (
                "(select(c:1, 0x1234:16, 0x5678) ^ v:16 ^ 0xff00) + w:16",
                "(select(c, -4812:16, -22152) ^ v) + w",
            ),
            (
                "~(trunc<1>(v:32) ^ extract<1, 1>(v) ^ extract<2, 1>(v) ^ extract<3, 1>(v) ^ \
                 extract<4, 1>(v) ^ extract<5, 1>(v) ^ extract<6, 1>(v) ^ extract<7, 1>(v))",
                "~trunc<1>(popcnt(trunc<8>(v)))",
            ),
            (
                "extract<3, 1>(v:32) ^ extract<9, 1>(v) ^ extract<20, 1>(v) ^ w:1",
                "trunc<1>(popcnt(v & 0x100208)) ^ w",
            ),
            (
                "trunc<1>(popcnt(v:32 & 0x100208)) ^ extract<9, 1>(v)",
                "extract<20, 1>(v) ^ extract<3, 1>(v)",
            ),
        ] {
            let (mut cx, e, out, text) = deobfuscated(src);
            assert_eq!(text, want, "{src}");
            assert!(
                crate::engine::tests::equivalent(&mut cx, e, out, &mut rng),
                "{src}"
            );
        }
    }

    #[test]
    fn xor_const_over_extract_does_not_index_bit_offset_as_node_id() {
        let engine = Engine::standard();
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W64).unwrap();
        let hi = cx.extract(x, 32, Width::W32).unwrap();
        let c = cx
            .constant(&BitVec::wrapping_from_u64(Width::W32, 0x1234))
            .unwrap();
        let e = cx.bin(BinOp::Xor, hi, c).unwrap();
        let out = engine.simplify(&mut cx, e).unwrap().expr;
        assert_eq!(out, e);
    }
}
