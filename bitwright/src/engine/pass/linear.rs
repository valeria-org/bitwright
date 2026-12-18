//! The linear pass: `c + Σ kᵢ·aᵢ` over Z/2^W.
//!
//! A node's *form* is computed from its operands' forms: `+`, `−`, negation, `~a = −a − 1`,
//! multiplication by a constant, shifts left by a constant (scaling), `|`/`^` of operands the
//! facts prove disjoint (both are `+` then), `^` of operands one of which the facts prove to
//! have bits only where the other has them (a `−` then). Anything else is an *atom* with
//! coefficient 1.
//! Terms that read one value two ways are moved to one reading where the sum has both, so
//! they cancel ([`merge`]): `sext(c)` beside `zext(c)` of a 1-bit `c` is `−zext(c)`, an
//! extension of `~t` beside that of `t` is a constant less it, and `2^j·(x >>u j)` beside the
//! low field `x & (2^j − 1)` is `x` less that field.
//!
//! A form with more than [`MAX_TERMS`] terms is atomized: its node is an atom of the forms
//! over it, which keeps every form small. Such a sum keeps its *whole* form
//! ([`Whole`](super::forms::Whole), up to 1024 terms), and a sum in which a term meets one
//! inside it is taken apart ([`sum_of`]), so terms cancel through sums of that length:
//! `(v0 + … + v99) − v0` is the other 99 terms.
//!
//! The form is re-emitted canonically (terms in the context's canonical order, positive
//! coefficients first, power-of-two coefficients as shifts, the constant last), and the
//! emission replaces the node only when the region above the atoms gets strictly smaller.
//!
//! Around the forms: a sum of products with a common factor is factored ([`factor_sum`]),
//! terms that count bits of one value are one population count ([`bit_count`]), and a
//! product of three or more values is written with its factors in the context's order
//! ([`sort_chain`](super::sort_chain)), so two writings of one product are one atom.

use super::{Fin, PassKind, Runner, Step, Stop, disjoint, finish, within, worth_building};
use crate::BitVec;
use crate::engine::budget::Counter;
use crate::expr::{Context, Node, OpCode};
use crate::facts::known::count_ones;
use crate::ops::{BinOp, UnOp};

/// The most terms a form keeps before its node is treated as an atom.
pub(crate) const MAX_TERMS: usize = 64;

/// A linear form: `konst + Σ coeff·atom`, terms sorted by atom index, no zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Form {
    konst: BitVec,
    terms: Vec<(u32, BitVec)>,
    pub(super) fin: Fin,
}

impl Form {
    /// The constant and the terms (atom, coefficient).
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
        BitVec::bin_unchecked(BinOp::Add, a, b)
    }

    fn scale(outer: &BitVec, inner: &BitVec) -> BitVec {
        BitVec::bin_unchecked(BinOp::Mul, outer, inner)
    }
}

impl Form {
    /// `konst + Σ coeff·atom` (terms in any order; zero coefficients dropped, repeats merged).
    pub(super) fn of(konst: BitVec, terms: &[(u32, BitVec)]) -> Form {
        let mut f = Form {
            konst,
            terms: Vec::new(),
            fin: Fin::FINAL,
        };
        let w = konst.width();
        for &(a, k) in terms {
            let t = Form {
                konst: BitVec::zero(w),
                terms: if k.is_zero() {
                    Vec::new()
                } else {
                    vec![(a, k)]
                },
                fin: Fin::FINAL,
            };
            f = f.add(&t);
        }
        f
    }

    fn atom(n: u32, w: crate::Width) -> Form {
        Form {
            konst: BitVec::zero(w),
            terms: vec![(n, BitVec::one(w))],
            fin: Fin::FINAL,
        }
    }

    pub(super) fn is_atom_of(&self, n: u32) -> bool {
        self.konst.is_zero()
            && self.terms.len() == 1
            && self.terms[0].0 == n
            && self.terms[0].1 == BitVec::one(self.konst.width())
    }

    pub(super) fn scale(&self, k: &BitVec) -> Form {
        let terms = self
            .terms
            .iter()
            .map(|(a, c)| (*a, BitVec::bin_unchecked(BinOp::Mul, c, k)))
            .filter(|(_, c)| !c.is_zero())
            .collect();
        Form {
            konst: BitVec::bin_unchecked(BinOp::Mul, &self.konst, k),
            terms,
            fin: self.fin,
        }
    }

    pub(super) fn add(&self, o: &Form) -> Form {
        let mut terms = Vec::with_capacity(self.terms.len() + o.terms.len());
        let (mut i, mut j) = (0, 0);
        while i < self.terms.len() || j < o.terms.len() {
            let pick = match (self.terms.get(i), o.terms.get(j)) {
                (Some(a), Some(b)) if a.0 == b.0 => {
                    let c = BitVec::bin_unchecked(BinOp::Add, &a.1, &b.1);
                    i += 1;
                    j += 1;
                    (a.0, c)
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
            konst: BitVec::bin_unchecked(BinOp::Add, &self.konst, &o.konst),
            terms,
            fin: self.fin.and(o.fin),
        }
    }

    /// The form modulo `2^j` (`j` up to the width): the constant and coefficients by their low
    /// `j` bits, sign-extended, and terms whose coefficient that makes 0 dropped.
    pub(super) fn reduce(&self, j: crate::Width) -> Form {
        let w = self.konst.width();
        let low = |v: &BitVec| v.trunc(j).and_then(|t| t.sext(w)).unwrap_or(*v);
        let terms: Vec<(u32, BitVec)> = self.terms.iter().map(|&(a, k)| (a, low(&k))).collect();
        let mut f = Form::of(low(&self.konst), &terms);
        f.fin = self.fin;
        f
    }

    pub(super) fn neg(&self) -> Form {
        let w = self.konst.width();
        self.scale(&BitVec::ones(w))
    }
}

/// An upper bound on the nodes [`emit`] creates for `form`: a constant and an operator per scaled
/// term, an operator per extra term, a `~` for a term the constant is folded into, and the
/// constant with its operator (or a negation when no term is positive and there is no
/// constant).
pub(super) fn estimate(form: &Form) -> u32 {
    // Which term takes the constant in does not change the count.
    count(&plan(form, &form.terms))
}

/// What [`emit`] writes for a form: the constant and the terms `(atom, coefficient, under ~)`,
/// the whole complemented when `not`.
struct Plan {
    konst: BitVec,
    terms: Vec<(u32, BitVec, bool)>,
    not: bool,
}

/// The nodes [`emit`] creates for `plan`: a constant and an operator per scaled term, an
/// operator per extra term, a `~` per complemented term and for the whole, and the constant
/// with its operator (or a negation when no term is positive and there is no constant).
fn count(plan: &Plan) -> u32 {
    let (konst, terms) = (&plan.konst, &plan.terms);
    let w = konst.width();
    let one = BitVec::one(w);
    let t = terms.len() as u32;
    let scaled = terms
        .iter()
        .filter(|(_, k, _)| *k != one && BitVec::un_unchecked(UnOp::Neg, k) != one)
        .count() as u32;
    let nots = terms.iter().filter(|(_, _, not)| *not).count() as u32;
    let minus_one = BitVec::ones(w);
    // With no positive term and no constant, a negation only when every coefficient is −1.
    let negation = t > 0 && terms.iter().all(|(_, k, _)| *k == minus_one);
    let konst = match (t, konst.is_zero()) {
        (0, _) => 1,
        (_, true) => u32::from(negation),
        _ => 2,
    };
    2 * scaled + t.saturating_sub(1) + nots + konst + u32::from(plan.not)
}

/// What [`emit`] writes for `form`, terms in the given order: the cheapest of trading the
/// constant for complements (ties to the plain sum). The first term whose coefficient equals
/// the constant takes it in, `k·a + k = (−k)·~a`, when the constant is negative (`−x − 1` is
/// `~x`) or a power of two from 2 (`2·y + 2` is `~y·−2`, where the shift's amount would be a
/// second constant); a constant 1 goes into a term of coefficient 1 beside another term
/// (`a + t + 1` is `a − ~t`) or splits one of coefficient 2 (`2·t + 1` is `t − ~t`); and a
/// constant −1 complements the negated rest (`−1 − 2·x` is `~(x << 1)`).
fn plan(form: &Form, order: &[(u32, BitVec)]) -> Plan {
    let w = form.konst.width();
    let neg = |k: &BitVec| BitVec::un_unchecked(UnOp::Neg, k);
    let one = BitVec::one(w);
    let mut konst = form.konst;
    let mut terms: Vec<(u32, BitVec, bool)> = order.iter().map(|&(a, k)| (a, k, false)).collect();
    let pow2 = !konst.msb() && count_ones(&konst) == 1 && konst != one;
    if (konst.msb() || pow2)
        && let Some(t) = terms.iter_mut().find(|(_, k, _)| *k == konst)
    {
        t.1 = neg(&t.1);
        t.2 = true;
        konst = BitVec::zero(w);
    }
    let base = Plan {
        konst,
        terms,
        not: false,
    };
    let plain: Vec<(u32, BitVec, bool)> = order.iter().map(|&(a, k)| (a, k, false)).collect();
    let mut best = base;
    let consider = |p: Plan, best: &mut Plan| {
        if count(&p) < count(best) {
            *best = p;
        }
    };
    if form.konst == one {
        if plain.len() >= 2
            && let Some(i) = plain.iter().position(|(_, k, _)| *k == one)
        {
            let mut t = plain.clone();
            t[i] = (t[i].0, neg(&one), true);
            consider(
                Plan {
                    konst: BitVec::zero(w),
                    terms: t,
                    not: false,
                },
                &mut best,
            );
        }
        let two = BitVec::wrapping_from_u64(w, 2);
        if let Some(i) = plain.iter().position(|(_, k, _)| *k == two) {
            let mut t = plain.clone();
            let a = t[i].0;
            t[i] = (a, one, false);
            t.push((a, neg(&one), true));
            consider(
                Plan {
                    konst: BitVec::zero(w),
                    terms: t,
                    not: false,
                },
                &mut best,
            );
        }
    }
    if form.konst == BitVec::ones(w) && !plain.is_empty() {
        consider(
            Plan {
                konst: BitVec::zero(w),
                terms: plain.iter().map(|&(a, k, _)| (a, neg(&k), false)).collect(),
                not: true,
            },
            &mut best,
        );
    }
    best
}

/// Unwraps a repeated-squaring chain `s_k = base^(2^k)` (`Mul(a, a)`), returning `(base, k)`.
pub(super) fn squaring_chain(cx: &Context, mut id: u32) -> (u32, u32) {
    let mut k = 0u32;
    while k < 512 {
        let m = cx.node(id);
        if m.op == OpCode::Mul && m.a == m.b {
            id = m.a;
            k += 1;
        } else {
            break;
        }
    }
    (id, k)
}

/// Whether the node's operator can be part of a linear region.
fn linear_op(op: OpCode) -> bool {
    matches!(
        op,
        OpCode::Add
            | OpCode::Sub
            | OpCode::Neg
            | OpCode::Not
            | OpCode::Mul
            | OpCode::Shl
            | OpCode::Or
            | OpCode::Xor
            | OpCode::Const
            | OpCode::Concat
    )
}

/// The form of `root`, computing (iteratively) and caching the forms below it.
pub(in crate::engine) fn form_of(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
) -> Result<Form, Stop> {
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((i, expanded)) = stack.pop() {
        if r.linear.cache.contains(i) {
            continue;
        }
        let node = cx.node(i);
        if !linear_op(node.op) {
            r.linear.cache.insert(i, Form::atom(i, cx.width_of(i)));
            continue;
        }
        if !expanded {
            stack.push((i, true));
            for c in node.children() {
                if !r.linear.cache.contains(c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        r.meter.charge(Counter::PassWork, 1)?;
        let (f, met) = compute(r, cx, i)?;
        if f.terms.len() <= MAX_TERMS {
            r.linear.cache.insert(i, f);
            continue;
        }
        // Over the cap: an atom, which keeps its whole form for the sums over it.
        r.stats.passes.entry("linear").or_default().atomized += 1;
        let atom = Form {
            fin: f.fin,
            ..Form::atom(i, cx.width_of(i))
        };
        r.linear.cache.insert(i, atom);
        r.linear.whole.keep(i, f, met, &mut |count| {
            r.linear.term_work.charge(&mut r.meter, count, MAX_TERMS)
        })?;
    }
    Ok(r.linear
        .cache
        .get(root)
        .expect("the root's form was just computed"))
}

/// Low `bits` of `x`, when fixed, including any reliance on scoped facts.
fn fixed_low(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    bits: u16,
) -> Result<Option<(BitVec, Fin)>, Stop> {
    let (facts, fin) = super::known(r, cx, x)?;
    let Some(facts) = facts else { return Ok(None) };
    let mask = crate::facts::known::low_mask(cx.width_of(x), u32::from(bits));
    Ok((crate::facts::known::bv_and(&facts.known(), &mask) == mask)
        .then(|| (crate::facts::known::bv_and(&facts.known_one(), &mask), fin)))
}

/// Scaling a right shift by a multiple of 2^j discards the same wrapped
/// bits as scaling a right rotation. Both are `(k >> j) * (x - low_j(x))`.
fn scaled_high(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    atom: u32,
    k: &BitVec,
) -> Result<Option<Form>, Stop> {
    use crate::facts::known::{bv_lshr, trailing_zeros};
    let n = cx.node(atom);
    let w = u64::from(n.width);
    let (x, shift) = match n.op {
        OpCode::RotL | OpCode::RotR | OpCode::LShr => {
            let Some(j) = cx.const_val(n.b).and_then(|x| x.to_u64()) else {
                return Ok(None);
            };
            let shift = match n.op {
                OpCode::RotL => (w - j % w) % w,
                OpCode::RotR => j % w,
                _ => j,
            };
            (n.a, shift)
        }
        OpCode::Zext => {
            let field = cx.node(n.a);
            if field.op != OpCode::Extract
                || cx.wid(field.a) != n.width
                || field.b + u32::from(field.width) != u32::from(n.width)
            {
                return Ok(None);
            }
            (field.a, u64::from(field.b))
        }
        _ => return Ok(None),
    };
    if shift == 0 || shift >= w || k.is_zero() || shift > u64::from(trailing_zeros(k)) {
        return Ok(None);
    }
    let Some((lo, fin)) = fixed_low(r, cx, x, shift as u16)? else {
        return Ok(None);
    };
    let q = bv_lshr(k, shift as u32);
    let bias = BitVec::un_unchecked(UnOp::Neg, &BitVec::bin_unchecked(BinOp::Mul, &lo, &q));
    Ok(Some(Form {
        konst: bias,
        terms: vec![(x, q)],
        fin,
    }))
}

/// In `concat(h + Σ c_i·high(x_i), low)`, the implicit left shift cancels
/// each extraction. Narrow additions and products may wrap: that wrap
/// becomes a multiple of 2^W in the result.
fn aligned_concat(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    mut hi: Form,
    low: &BitVec,
    w: crate::Width,
) -> Result<Option<Form>, Stop> {
    let j = low.width().bits();
    if hi.terms.is_empty()
        || hi.terms.iter().any(|&(i, _)| {
            let n = cx.node(i);
            n.op != OpCode::Extract || n.b != u32::from(j) || cx.width_of(n.a) != w
        })
    {
        return Ok(None);
    }
    hi.konst = BitVec::concat(&hi.konst, low).expect("original concat width");
    for (atom, coeff) in &mut hi.terms {
        let x = cx.node(*atom).a;
        let Some((lo, fin)) = fixed_low(r, cx, x, j)? else {
            return Ok(None);
        };
        hi.fin = hi.fin.and(fin);
        *atom = x;
        *coeff = coeff.sext(w).expect("wider concat");
        let correction = BitVec::bin_unchecked(BinOp::Mul, &lo, coeff);
        hi.konst = BitVec::bin_unchecked(BinOp::Sub, &hi.konst, &correction);
    }
    // Different high fields with the same width and offset have different
    // sources (the context interns extracts). Only the ordering changes.
    hi.terms.sort_unstable_by_key(|t| t.0);
    Ok(Some(hi))
}

/// The form of `i` from its operands' (cached) forms, and whether terms met in it (see
/// [`sum_of`]).
fn compute(r: &mut Runner<'_, '_>, cx: &mut Context, i: u32) -> Result<(Form, bool), Stop> {
    let node = cx.node(i);
    let w = cx.width_of(i);
    let get = |r: &Runner<'_, '_>, j: u32| {
        r.linear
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
        OpCode::Add => return sum_of(r, cx, &get(r, node.a), &get(r, node.b)),
        OpCode::Sub => return sum_of(r, cx, &get(r, node.a), &get(r, node.b).neg()),
        OpCode::Neg => get(r, node.a).neg(),
        OpCode::Not => {
            let mut f = get(r, node.a).neg();
            f.konst = BitVec::bin_unchecked(BinOp::Sub, &f.konst, &BitVec::one(w));
            f
        }
        OpCode::Mul => match (cx.const_val(node.a), cx.const_val(node.b)) {
            (Some(k), _) => {
                let f = scaled_high(r, cx, node.b, &k)?.unwrap_or_else(|| get(r, node.b).scale(&k));
                strip_annihilated_terms(r, cx, i, f)?
            }
            (_, Some(k)) => {
                let f = scaled_high(r, cx, node.a, &k)?.unwrap_or_else(|| get(r, node.a).scale(&k));
                strip_annihilated_terms(r, cx, i, f)?
            }
            _ => Form::atom(i, w),
        },
        OpCode::Shl => match cx.const_val(node.b) {
            Some(k) => {
                let one = BitVec::one(w);
                // A count of W or more gives 0, and so does the scaling (2^k mod 2^W).
                let scale = BitVec::bin_unchecked(BinOp::Shl, &one, &k);
                scaled_high(r, cx, node.a, &scale)?.unwrap_or_else(|| get(r, node.a).scale(&scale))
            }
            None => Form::atom(i, w),
        },
        // `concat(trunc(x), c)` with `x` of the full width is `x·2^|c| + c`: the bits of `x`
        // the truncation drops shift out.
        OpCode::Concat => {
            let hi = cx.node(node.a);
            match cx.const_val(node.b) {
                Some(c) if hi.op == OpCode::Extract && hi.b == 0 && cx.width_of(hi.a) == w => {
                    let j = u32::from(cx.width_of(node.b).bits());
                    let scale = crate::facts::known::bv_shl(&BitVec::one(w), j);
                    let mut f = Form::atom(hi.a, w).scale(&scale);
                    let lo = c.zext(w).unwrap_or(BitVec::zero(w));
                    f.konst = BitVec::bin_unchecked(BinOp::Add, &f.konst, &lo);
                    f
                }
                Some(c) => aligned_concat(r, cx, get(r, node.a), &c, w)?
                    .unwrap_or_else(|| Form::atom(i, w)),
                _ => Form::atom(i, w),
            }
        }
        OpCode::Or | OpCode::Xor => {
            if node.op == OpCode::Xor && w.bits() > 1 {
                let smin = BitVec::smin(w);
                if cx.const_val(node.a) == Some(smin) || cx.const_val(node.b) == Some(smin) {
                    let (f, met) = sum_of(r, cx, &get(r, node.a), &get(r, node.b))?;
                    return Ok((f, met));
                }
            }
            let (disjoint, fina, finb) = disjoint(r, cx, node.a, node.b)?;
            if disjoint {
                // The sum relies on what proved the operands disjoint.
                let (mut f, met) = sum_of(r, cx, &get(r, node.a), &get(r, node.b))?;
                f.fin = f.fin.and(fina).and(finb);
                return Ok((f, met));
            }
            // Constant OR / XOR over bits whose values are completely known in the variable
            // operand (`(c & !known(x)) == 0`, or `((~c) & !known(x)) == 0` for XOR):
            // - `x | c == x + (c & kz_x)`
            // - `x ^ c == x + (c & kz_x) - (c & ko_x)`
            // - `x ^ c == (~x) ^ (~c) == (-1 + (~c & ko_x) - (~c & kz_x)) - x`
            let const_pair = match (cx.const_val(node.a), cx.const_val(node.b)) {
                (None, Some(c)) => Some((node.a, c)),
                (Some(c), None) => Some((node.b, c)),
                _ => None,
            };
            if let Some((x_id, c_bv)) = const_pair {
                let (kb_opt, xfin) = super::known(r, cx, x_id)?;
                if let Some(kb) = kb_opt {
                    let unk = kb.unknown_mask();
                    let kz = kb.known_zero();
                    let ko = kb.known_one();
                    if crate::facts::known::bv_and(&c_bv, &unk).is_zero() {
                        let add_part = crate::facts::known::bv_and(&c_bv, &kz);
                        let delta = if node.op == OpCode::Or {
                            add_part
                        } else {
                            let sub_part = crate::facts::known::bv_and(&c_bv, &ko);
                            BitVec::bin_unchecked(BinOp::Sub, &add_part, &sub_part)
                        };
                        let c_form = Form {
                            konst: delta,
                            terms: Vec::new(),
                            fin: xfin,
                        };
                        let (mut f, met) = sum_of(r, cx, &get(r, x_id), &c_form)?;
                        f.fin = f.fin.and(xfin);
                        return Ok((f, met));
                    }
                    if node.op == OpCode::Xor {
                        let nc = crate::facts::known::bv_not(&c_bv);
                        if crate::facts::known::bv_and(&nc, &unk).is_zero() {
                            let add_part = crate::facts::known::bv_and(&nc, &ko);
                            let sub_part = crate::facts::known::bv_and(&nc, &kz);
                            let bias = BitVec::bin_unchecked(
                                BinOp::Sub,
                                &BitVec::bin_unchecked(BinOp::Add, &BitVec::ones(w), &add_part),
                                &sub_part,
                            );
                            let c_form = Form {
                                konst: bias,
                                terms: Vec::new(),
                                fin: xfin,
                            };
                            let (mut f, met) = sum_of(r, cx, &c_form, &get(r, x_id).neg())?;
                            f.fin = f.fin.and(xfin);
                            return Ok((f, met));
                        }
                    }
                }
            }
            // A xor that only clears bits its other operand has set is their difference
            // (`c ^ t` with `t ⊆ c` is `c − t`: no borrow), so a sum cancels through it as it
            // does through the subtraction the rules write that way (`sub_within`).
            if node.op == OpCode::Xor {
                for (whole, part) in [(node.a, node.b), (node.b, node.a)] {
                    let (inside, finw, finp) = within(r, cx, whole, part)?;
                    if inside {
                        let (mut f, met) = sum_of(r, cx, &get(r, whole), &get(r, part).neg())?;
                        f.fin = f.fin.and(finw).and(finp);
                        return Ok((f, met));
                    }
                }
            }
            Form {
                fin: fina.and(finb).unchanged(),
                ..Form::atom(i, w)
            }
        }
        _ => Form::atom(i, w),
    };
    Ok((form, false))
}

/// Drop scaled linear terms `(atom, coef)` whose 2-adic valuation `ctz(coef) + ctz(atom) >= W`
/// makes `coef * atom ≡ 0 (mod 2^W)` for every input.
fn strip_annihilated_terms(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    owner: u32,
    mut f: Form,
) -> Result<Form, Stop> {
    if f.terms.is_empty() || !r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(owner))) {
        return Ok(f);
    }
    let wb = u32::from(f.konst.width().bits());
    let mut kept = Vec::with_capacity(f.terms.len());
    for &(atom, ref coef) in &f.terms {
        let tz_c = crate::facts::known::trailing_zeros(coef);
        if tz_c == 0 {
            kept.push((atom, *coef));
            continue;
        }
        let (kb_opt, kfin) = super::known(r, cx, atom)?;
        let tz_a = kb_opt.map_or(0, |kb| kb.trailing_known_zeros());
        if tz_c.saturating_add(tz_a) >= wb {
            f.fin = f.fin.and(kfin);
        } else {
            f.fin = f.fin.and(kfin.unchanged());
            kept.push((atom, *coef));
        }
    }
    if kept.len() != f.terms.len() {
        f.terms = kept;
    }
    Ok(f)
}

/// The sum of the forms `a` and `b` of a node's operands, and whether terms met in it: two
/// terms of one atom, in the forms themselves or out of sight, one of them inside a sum over
/// [`MAX_TERMS`] that is an atom here (see [`Whole`](super::forms::Whole)). Those sums are
/// then taken apart, so the terms cancel: `(v0 + … + v99) − v0` is the other 99 terms.
fn sum_of(r: &mut Runner<'_, '_>, cx: &Context, a: &Form, b: &Form) -> Result<(Form, bool), Stop> {
    let f = merge_assumed_offsets(r, merge_masks(r, cx, merge(cx, a.add(b))));
    let met = f.terms.len() < a.terms.len() + b.terms.len();
    let whole = r.linear.whole.meeting(a, b, &f, &mut |count| {
        r.linear.term_work.charge(&mut r.meter, count, MAX_TERMS)
    })?;
    Ok(match whole {
        // (`merge_fields` reads every term for each shifted one: within the cap only.)
        Some(whole) if whole.terms.len() <= MAX_TERMS => (merge(cx, whole), true),
        Some(whole) => (whole, true),
        None => (f, met),
    })
}

/// `form` with the terms that read one value two ways moved to one reading, so they cancel.
fn merge(cx: &Context, form: Form) -> Form {
    merge_umulhi(
        cx,
        merge_fields(cx, merge_complements(cx, merge_signs(cx, form))),
    )
}

/// An operand selected by the sign mask of the other multiplicand.
fn sign_correction(cx: &Context, atom: u32, sign_of: u32, value: u32) -> bool {
    let node = cx.node(atom);
    if node.op != OpCode::And {
        return false;
    }
    let mask = if node.a == value {
        node.b
    } else if node.b == value {
        node.a
    } else {
        return false;
    };
    let mask = cx.node(mask);
    let sign_bit = cx.wid(sign_of) - 1;
    match mask.op {
        OpCode::AShr => {
            mask.a == sign_of
                && cx.const_val(mask.b).and_then(|v| v.to_u64()) == Some(u64::from(sign_bit))
        }
        OpCode::Sext => {
            let bit = cx.node(mask.a);
            bit.op == OpCode::Extract
                && bit.width == 1
                && bit.a == sign_of
                && bit.b == u32::from(sign_bit)
        }
        _ => false,
    }
}

/// Signed multiplication subtracts (sign(x) * y + sign(y) * x) from the high unsigned word.
/// Match both corrections with their coefficients in the flattened sum, including x == y.
fn corrected_high_product(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    for &(high, scale) in &form.terms {
        let mul = cx.node(high);
        let (op, correction) = match mul.op {
            OpCode::SMulHi => (BinOp::UMulHi, scale),
            OpCode::UMulHi => (BinOp::SMulHi, BitVec::un_unchecked(UnOp::Neg, &scale)),
            _ => continue,
        };
        let coefficient = if mul.a == mul.b {
            BitVec::bin_unchecked(BinOp::Add, &correction, &correction)
        } else {
            correction
        };
        let find = |sign_of, value| {
            form.terms.iter().find_map(|&(atom, k)| {
                (k == coefficient && sign_correction(cx, atom, sign_of, value)).then_some(atom)
            })
        };
        r.meter
            .charge(Counter::PassWork, 2 * form.terms.len() as u64)?;
        let (Some(first), Some(second)) = (find(mul.a, mul.b), find(mul.b, mul.a)) else {
            continue;
        };
        if first == second && mul.a != mul.b {
            continue;
        }
        let before = cx.len() as u32;
        let replacement = r.build(cx, |cx| cx.c_bin(op, mul.a, mul.b))?;
        let mut rest = form.clone();
        rest.terms
            .retain(|(atom, _)| *atom != high && *atom != first && *atom != second);
        let mut stops: Vec<_> = rest.terms.iter().map(|t| t.0).collect();
        stops.extend([mul.a, mul.b]);
        let result = rest.add(&Form::atom(replacement, scale.width()).scale(&scale));
        let e = emit(r, cx, &result)?;
        return finish(r, cx, PassKind::Linear, n, e, before, &stops, form.fin).map(Some);
    }
    Ok(None)
}

/// Two-limb unsigned multiply carry-associativity on linear forms:
/// `k·B·umulhi(x, A) + k·umulhi(x·A, B) ≡ k·umulhi(A, B)·x + k·umulhi(x, (A·B) mod 2^W) (mod 2^W)`.
/// When `(A·B) mod 2^W` is `0` or `1` (notably modular-inverse pairs `A·B ≡ 1`), `umulhi(x, L) = 0`,
/// so both `umulhi` terms collapse directly into `(x, k·umulhi(A, B))` with no arena allocation.
fn merge_umulhi(cx: &Context, form: Form) -> Form {
    if form.terms.len() < 2 {
        return form;
    }
    let w = form.konst.width();
    let one = BitVec::one(w);
    let mul_const = |id: u32| -> Option<(u32, BitVec)> {
        let n = cx.node(id);
        match n.op {
            OpCode::Mul => match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(c)) => Some((n.a, c)),
                (Some(c), None) => Some((n.b, c)),
                _ => None,
            },
            OpCode::Shl => {
                let s = cx.const_val(n.b)?;
                Some((n.a, BitVec::bin_unchecked(BinOp::Shl, &one, &s)))
            }
            _ => None,
        }
    };
    let umulhi_const = |id: u32| -> Option<(u32, BitVec)> {
        let n = cx.node(id);
        if n.op != OpCode::UMulHi {
            return None;
        }
        match (cx.const_val(n.a), cx.const_val(n.b)) {
            (None, Some(c)) => Some((n.a, c)),
            (Some(c), None) => Some((n.b, c)),
            _ => None,
        }
    };
    let mut terms = form.terms;
    let mut extra: Vec<(u32, BitVec)> = Vec::new();
    let mut changed = false;
    for i in 0..terms.len() {
        let (u2_id, k2) = terms[i];
        if k2.is_zero() {
            continue;
        }
        let Some((prod_id, b_bv)) = umulhi_const(u2_id) else {
            continue;
        };
        let Some((x_id, a_bv)) = mul_const(prod_id) else {
            continue;
        };
        let ab_lo = BitVec::bin_unchecked(BinOp::Mul, &a_bv, &b_bv);
        if !(ab_lo.is_zero() || ab_lo == one) {
            continue;
        }
        let want_k1 = BitVec::bin_unchecked(BinOp::Mul, &k2, &b_bv);
        let Some(j) = (0..terms.len()).find(|&j| {
            j != i
                && terms[j].1 == want_k1
                && umulhi_const(terms[j].0).is_some_and(|(ux, ua)| ux == x_id && ua == a_bv)
        }) else {
            continue;
        };
        let ab_hi = BitVec::bin_unchecked(BinOp::UMulHi, &a_bv, &b_bv);
        let x_coeff = BitVec::bin_unchecked(BinOp::Mul, &k2, &ab_hi);
        terms[i].1 = BitVec::zero(w);
        terms[j].1 = BitVec::zero(w);
        if !x_coeff.is_zero() {
            extra.push((x_id, x_coeff));
        }
        changed = true;
    }
    if !changed {
        return Form { terms, ..form };
    }
    for (atom, c) in extra {
        match terms.iter_mut().find(|t| t.0 == atom) {
            Some(slot) => slot.1 = BitVec::bin_unchecked(BinOp::Add, &slot.1, &c),
            None => terms.push((atom, c)),
        }
    }
    terms.retain(|(_, c)| !c.is_zero());
    terms.sort_unstable_by_key(|t| t.0);
    Form { terms, ..form }
}

/// Under path `Assumptions`, merges linear terms `(atom, coef)` where `atom == base + offset`
/// whenever another term in `form` shares the same `base` (reducing term count without expanding
/// standalone occurrences of `atom`), recording the relied-upon constraint IDs in `form.fin`.
fn merge_assumed_offsets(r: &Runner<'_, '_>, form: Form) -> Form {
    let Some(assump) = r.assumptions else {
        return form;
    };
    let env = &assump.store.env;
    if env.offset_rels.is_empty() && env.root.is_empty() {
        return form;
    }
    if form.terms.len() < 2 {
        return form;
    }
    let w = form.konst.width();
    let mapped: Vec<(u32, BitVec, crate::Reliance)> = form
        .terms
        .iter()
        .map(|&(atom, _)| env.offset_of(atom, w))
        .collect();
    // Only substitute atoms whose canonical `base` appears at least twice across `form.terms`.
    let mut changed = false;
    let mut out = Form {
        konst: form.konst,
        terms: Vec::with_capacity(form.terms.len()),
        fin: form.fin,
    };
    for (idx, &(atom, ref coef)) in form.terms.iter().enumerate() {
        let (base, ref off, rel) = mapped[idx];
        let shared_base = mapped
            .iter()
            .enumerate()
            .any(|(j, &(b2, ..))| j != idx && b2 == base);
        if shared_base && (base != atom || !off.is_zero()) {
            changed = true;
            out.fin = out.fin.and(Fin::relying(rel));
            let bias = BitVec::bin_unchecked(BinOp::Mul, coef, off);
            out.konst = BitVec::bin_unchecked(BinOp::Add, &out.konst, &bias);
            match out.terms.iter_mut().find(|t| t.0 == base) {
                Some(slot) => slot.1 = BitVec::bin_unchecked(BinOp::Add, &slot.1, coef),
                None => out.terms.push((base, *coef)),
            }
        } else {
            match out.terms.iter_mut().find(|t| t.0 == atom) {
                Some(slot) => slot.1 = BitVec::bin_unchecked(BinOp::Add, &slot.1, coef),
                None => out.terms.push((atom, *coef)),
            }
        }
    }
    if !changed {
        return form;
    }
    out.terms.retain(|(_, c)| !c.is_zero());
    out.terms.sort_unstable_by_key(|t| t.0);
    out
}

/// `form` with each term `k·2^j·(x >>u j)` moved to `k·x − k·(x & (2^j − 1))` when the form
/// has that low field of `x` as a term too: `(x >>u 3)·24 + (x & 7)·3` is `x·3`. Only then, as
/// [`merge_signs`].
fn merge_fields(cx: &Context, form: Form) -> Form {
    let w = form.konst.width();
    let mut moves = Vec::new();
    let mut slice_moves = Vec::new();
    for &(a, k) in &form.terms {
        let n = cx.node(a);
        if n.op == OpCode::Zext {
            let en = cx.node(n.a);
            let lo = en.b;
            let len = u32::from(en.width);
            if en.op == OpCode::Extract
                && lo > 0
                && cx.wid(en.a) == w.bits()
                && crate::facts::known::trailing_zeros(&k) >= lo
            {
                let q = crate::facts::known::bv_lshr(&k, lo);
                let mask = crate::facts::known::bv_shl(&crate::facts::known::low_mask(w, len), lo);
                let masked = form.terms.iter().map(|t| t.0).find(|&t| {
                    let m = cx.node(t);
                    m.op == OpCode::And
                        && ((m.a == en.a && cx.const_val(m.b) == Some(mask))
                            || (m.b == en.a && cx.const_val(m.a) == Some(mask)))
                });
                if let Some(masked) = masked {
                    slice_moves.push((a, k, masked, q));
                }
            }
            continue;
        }
        if n.op != OpCode::LShr {
            continue;
        }
        let Some(j) = cx.const_val(n.b).and_then(|j| j.to_u64()) else {
            continue;
        };
        if j == 0 || j >= u64::from(w.bits()) {
            continue;
        }
        let j = j as u32;
        let q = crate::facts::known::bv_lshr(&k, j);
        if crate::facts::known::bv_shl(&q, j) != k {
            continue;
        }
        let mask = crate::facts::known::low_mask(w, j);
        let low = form.terms.iter().map(|t| t.0).find(|&t| {
            let m = cx.node(t);
            m.op == OpCode::And && m.a == n.a && cx.const_val(m.b) == Some(mask)
        });
        if let Some(low) = low {
            moves.push((a, k, n.a, low, q));
        }
    }
    if moves.is_empty() && slice_moves.is_empty() {
        return form;
    }
    let fin = form.fin;
    let neg = |v: &BitVec| BitVec::un_unchecked(UnOp::Neg, v);
    let mut f = form;
    for (a, k, x, low, q) in moves {
        f = f.add(&Form::of(
            BitVec::zero(w),
            &[(a, neg(&k)), (x, q), (low, neg(&q))],
        ));
    }
    for (a, k, masked, q) in slice_moves {
        f = f.add(&Form::of(BitVec::zero(w), &[(a, neg(&k)), (masked, q)]));
    }
    f.fin = fin;
    f
}

/// `form` with each term `k·sext(c)` of a 1-bit `c` (`0` or `−1`) moved to `−k·zext(c)` when
/// the form has that atom too, so the two readings of a condition cancel. Only then: building a
/// `zext` for a lone `sext` would make the emission look cheaper than it is.
fn merge_signs(cx: &Context, form: Form) -> Form {
    let w = form.konst.width();
    let mut moves = Vec::new();
    for &(a, k) in &form.terms {
        let n = cx.node(a);
        if n.op == OpCode::Sext
            && cx.width_of(n.a).bits() == 1
            && let Some(z) = cx.find(&Node::new(OpCode::Zext, w.bits(), n.a, 0, 0))
            && form.terms.binary_search_by_key(&z, |t| t.0).is_ok()
        {
            let minus_k = BitVec::un_unchecked(UnOp::Neg, &k);
            moves.push((a, z, minus_k));
        }
    }
    if moves.is_empty() {
        return form;
    }
    let fin = form.fin;
    let mut f = form;
    for (a, z, minus_k) in moves {
        f = f.add(&Form::of(BitVec::zero(w), &[(a, minus_k), (z, minus_k)]));
    }
    f.fin = fin;
    f
}

/// `form` with each term `k·zext(~t)` moved to `k·lowmask(W) − k·zext(t)` and each
/// `k·sext(~t)` to `−k − k·sext(t)` when the form has the extension of `t` as a term too, so
/// the two cancel: `sext(a) + sext(~a)` is `−1`. Only then, as [`merge_signs`]: the extension
/// found in the arena may be a dead node, and a rewrite over it would look cheaper than it is.
fn merge_complements(cx: &Context, form: Form) -> Form {
    let w = form.konst.width();
    let mut moves = Vec::new();
    for &(a, k) in &form.terms {
        let n = cx.node(a);
        if n.op == OpCode::Xor
            && let Some((base, c_id)) = with_const(cx, a)
            && let Some(cv) = cx.const_val(c_id)
            && cv.msb()
        {
            let pos_c = crate::facts::known::bv_not(&cv);
            if let Some(&(z, _)) = form.terms.iter().find(|&&(z, _)| {
                z != a
                    && cx.node(z).op == OpCode::Xor
                    && with_const(cx, z)
                        .is_some_and(|(zb, zc)| zb == base && cx.const_val(zc) == Some(pos_c))
            }) {
                moves.push((a, z, k, BitVec::ones(w)));
            }
            continue;
        }
        if !matches!(n.op, OpCode::Zext | OpCode::Sext) {
            continue;
        }
        let inner = cx.node(n.a);
        let z_match = if inner.op == OpCode::Not {
            cx.find(&Node::new(n.op, w.bits(), inner.a, 0, 0))
                .filter(|z| form.terms.binary_search_by_key(z, |t| t.0).is_ok())
        } else if inner.op == OpCode::Xor
            && let Some((base, c_id)) = with_const(cx, n.a)
            && let Some(cv) = cx.const_val(c_id)
            && cv.msb()
        {
            let pos_c = crate::facts::known::bv_not(&cv);
            form.terms.iter().map(|&(z, _)| z).find(|&z| {
                let zn = cx.node(z);
                z != a
                    && zn.op == n.op
                    && cx.node(zn.a).op == OpCode::Xor
                    && with_const(cx, zn.a)
                        .is_some_and(|(zb, zc)| zb == base && cx.const_val(zc) == Some(pos_c))
            })
        } else {
            None
        };
        if let Some(z) = z_match {
            let c = if n.op == OpCode::Zext {
                crate::facts::known::low_mask(w, u32::from(cx.width_of(n.a).bits()))
            } else {
                BitVec::ones(w)
            };
            moves.push((a, z, k, c));
        }
    }
    if moves.is_empty() {
        return form;
    }
    let fin = form.fin;
    let mut f = form;
    for (a, z, k, c) in moves {
        let minus_k = BitVec::un_unchecked(UnOp::Neg, &k);
        let kc = BitVec::bin_unchecked(BinOp::Mul, &k, &c);
        f = f.add(&Form::of(kc, &[(a, minus_k), (z, minus_k)]));
    }
    f.fin = fin;
    f
}

/// `a` and the constant node `c` when `i` is `a op c`.
fn with_const(cx: &Context, i: u32) -> Option<(u32, u32)> {
    let n = cx.node(i);
    match (cx.is_const(n.a), cx.is_const(n.b)) {
        (false, true) => Some((n.a, n.b)),
        (true, false) => Some((n.b, n.a)),
        _ => None,
    }
}

/// `form` with each term `k·(a ^ c)` and `k·(a | c)`, `c` a constant, written over `a & c`
/// when the form has that as a term too and gets no more terms by it: bit by bit `a ^ c` is
/// `a + c − 2·(a & c)` and `a | c` is `a + c − (a & c)`, so `(a ^ c) + 2·(a & c)` is `a + c`,
/// and a sum that spells an XOR with a constant (`x + y + c − 2·(x & c)`) meets the XOR
/// itself. Only then, as [`merge_signs`]: the conjunction found in the arena is a term of the
/// form, so the reading does not depend on what else was built.
fn merge_masks(r: &Runner<'_, '_>, cx: &Context, form: Form) -> Form {
    let w = form.konst.width();
    let mut f = form;
    // One term at a time, the first in the canonical order that the form allows (the result
    // does not depend on node indices); each takes an XOR or an OR out of the form and puts
    // in terms from below it only, so this ends.
    loop {
        let mut masks: Vec<(u32, BitVec)> = f
            .terms
            .iter()
            .filter(|t| matches!(cx.node(t.0).op, OpCode::Xor | OpCode::Or))
            .copied()
            .collect();
        if masks.is_empty() {
            return f;
        }
        masks.sort_by(|a, b| cx.order(a.0, b.0));
        let mut moved = None;
        for (t, k) in masks {
            let Some((a, c)) = with_const(cx, t) else {
                continue;
            };
            let and = |x: u32, y: u32| cx.find(&Node::new(OpCode::And, w.bits(), x, y, 0));
            let Some(m) = and(a, c).or_else(|| and(c, a)) else {
                continue;
            };
            if f.terms.binary_search_by_key(&m, |t| t.0).is_err() {
                continue;
            }
            let (Some(fa), Some(cv)) = (r.linear.cache.get(a), cx.const_val(c)) else {
                continue;
            };
            // `k·(a ^ c)` is `k·a + k·c − 2k·(a & c)`; `k·(a | c)` is `k·a + k·c − k·(a & c)`.
            let minus_k = BitVec::un_unchecked(UnOp::Neg, &k);
            let km = if cx.node(t).op == OpCode::Xor {
                BitVec::bin_unchecked(BinOp::Add, &minus_k, &minus_k)
            } else {
                minus_k
            };
            let kc = BitVec::bin_unchecked(BinOp::Mul, &k, &cv);
            let g = f
                .add(&Form::of(kc, &[(t, minus_k), (m, km)]))
                .add(&fa.scale(&k));
            if g.terms.len() <= f.terms.len() {
                moved = Some(g);
                break;
            }
        }
        match moved {
            Some(g) => f = g,
            None => return f,
        }
    }
}

/// `form` with a term `k·(a ^ c)` or `k·(a | c)`, `c` a constant, written over `a & c` (see
/// [`merge_masks`]) where that leaves it fewer terms, the conjunction built if it is not
/// there: `(a + c) − (a ^ c)` is `2·(a & c)`. For a form that is a question of its own (the
/// difference of a carry's sides), not for the form of a node: what is built does not enter
/// any other reading. `None` when no term is taken.
#[cfg(feature = "prove")]
pub(super) fn unmasked(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    form: &Form,
) -> Result<Option<Form>, Stop> {
    let mut f = form.clone();
    let mut any = false;
    // One term at a time, the first in the canonical order that the form allows; each takes
    // an XOR or an OR out and leaves fewer terms, so this ends.
    loop {
        let mut masks: Vec<(u32, BitVec)> = f
            .terms
            .iter()
            .filter(|t| matches!(cx.node(t.0).op, OpCode::Xor | OpCode::Or))
            .copied()
            .collect();
        masks.sort_by(|a, b| cx.order(a.0, b.0));
        let mut moved = None;
        for (t, k) in masks {
            let Some((a, c)) = with_const(cx, t) else {
                continue;
            };
            let Some(cv) = cx.const_val(c) else {
                continue;
            };
            let xor = cx.node(t).op == OpCode::Xor;
            let m = r.build(cx, |cx| cx.c_bin(BinOp::And, a, c))?;
            let (fa, fm) = (form_of(r, cx, a)?, form_of(r, cx, m)?);
            r.meter.charge(
                Counter::PassWork,
                (fa.terms.len() + fm.terms.len()) as u64 + 1,
            )?;
            // `k·(a ^ c)` is `k·a + k·c − 2k·(a & c)`; `k·(a | c)` is `k·a + k·c − k·(a & c)`.
            let minus_k = BitVec::un_unchecked(UnOp::Neg, &k);
            let km = if xor {
                BitVec::bin_unchecked(BinOp::Add, &minus_k, &minus_k)
            } else {
                minus_k
            };
            let kc = BitVec::bin_unchecked(BinOp::Mul, &k, &cv);
            let g = f
                .add(&Form::of(kc, &[(t, minus_k)]))
                .add(&fm.scale(&km))
                .add(&fa.scale(&k));
            if g.terms.len() < f.terms.len() {
                moved = Some(g);
                break;
            }
        }
        match moved {
            Some(g) => {
                f = g;
                any = true;
            }
            None => return Ok(any.then_some(f)),
        }
    }
}

/// `form` with its terms that spell an XOR or an OR with a constant written as that: for a
/// term `q·(a & c)`, `c` a constant, the form is `rest + k·(a ^ c)` with `k = −q/2` (either
/// half), and `rest + k·(a | c)` with `k = −q` (see [`merge_masks`]), and is written so where
/// that leaves it fewer terms (the terms of `a` cancel). With the nodes the commit rule's
/// region stops at; `None` when nothing is spelled so.
fn masked(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    form: &Form,
) -> Result<Option<(Form, Vec<u32>)>, Stop> {
    let w = form.konst.width();
    let mut ands: Vec<u32> = form
        .terms
        .iter()
        .map(|t| t.0)
        .filter(|&t| cx.node(t).op == OpCode::And && with_const(cx, t).is_some())
        .collect();
    if ands.is_empty() {
        return Ok(None);
    }
    ands.sort_by(|a, b| cx.order(*a, *b));
    let mut f = form.clone();
    let mut leaves: Vec<u32> = Vec::new();
    let mut taken: Vec<u32> = Vec::new();
    // Collapse pairs of disjoint constant-mask terms on the same base `a` (`cv1 & cv2 == 0`):
    // - `k · (a & cv1) + k · (a & cv2) == k · (a & (cv1 | cv2))`
    // - `k · (a & cv1) - k · (a & cv2) == k · ((a & (cv1 | cv2)) ^ cv2) - k · cv2`
    for i in 0..ands.len() {
        let m1 = ands[i];
        let Ok(at1) = f.terms.binary_search_by_key(&m1, |t| t.0) else {
            continue;
        };
        let k1 = f.terms[at1].1;
        let Some((a1, c1_id)) = with_const(cx, m1) else {
            continue;
        };
        let Some(cv1) = cx.const_val(c1_id) else {
            continue;
        };
        for &m2 in &ands[i + 1..] {
            let Ok(at2) = f.terms.binary_search_by_key(&m2, |t| t.0) else {
                continue;
            };
            let k2 = f.terms[at2].1;
            let Some((a2, c2_id)) = with_const(cx, m2) else {
                continue;
            };
            if a1 != a2 {
                continue;
            }
            let Some(cv2) = cx.const_val(c2_id) else {
                continue;
            };
            if !crate::facts::known::bv_and(&cv1, &cv2).is_zero() {
                continue;
            }
            let same_sign = k1 == k2;
            let opp_sign = !same_sign && BitVec::bin_unchecked(BinOp::Add, &k1, &k2).is_zero();
            if !same_sign && !opp_sign {
                continue;
            }
            let cv_union = crate::facts::known::bv_or(&cv1, &cv2);
            let atom = r.build(cx, |cx| {
                let cu = cx.mk_const(&cv_union)?;
                let masked_u = cx.c_bin(BinOp::And, a1, cu)?;
                if same_sign {
                    Ok(masked_u)
                } else {
                    cx.c_bin(BinOp::Xor, masked_u, c2_id)
                }
            })?;
            let minus_k1 = BitVec::un_unchecked(UnOp::Neg, &k1);
            let minus_k2 = BitVec::un_unchecked(UnOp::Neg, &k2);
            let bias = if same_sign {
                BitVec::zero(w)
            } else {
                BitVec::bin_unchecked(BinOp::Mul, &minus_k1, &cv2)
            };
            f = f.add(&Form::of(
                bias,
                &[(m1, minus_k1), (m2, minus_k2), (atom, k1)],
            ));
            leaves.push(a1);
            taken.push(m1);
            taken.push(m2);
            break;
        }
    }
    for m in ands {
        let Ok(at) = f.terms.binary_search_by_key(&m, |t| t.0) else {
            continue;
        };
        let q = f.terms[at].1;
        let Some((a, c)) = with_const(cx, m) else {
            continue;
        };
        let Some(cv) = cx.const_val(c) else {
            continue;
        };
        let fa = form_of(r, cx, a)?;
        r.meter
            .charge(Counter::PassWork, fa.terms.len() as u64 + 1)?;
        let minus_q = BitVec::un_unchecked(UnOp::Neg, &q);
        let mut options = vec![(BinOp::Or, minus_q)];
        if q.bit(0) == Some(false) && w.bits() > 1 {
            let half = crate::facts::known::bv_lshr(&minus_q, 1);
            let top = crate::facts::known::bv_shl(&BitVec::one(w), u32::from(w.bits()) - 1);
            options.push((BinOp::Xor, half));
            options.push((BinOp::Xor, crate::facts::known::bv_or(&half, &top)));
        }
        let mut best: Option<(Form, BinOp, BitVec)> = None;
        for (op, k) in options {
            // `form − k·(a + c) − q·(a & c)`.
            let minus_k = BitVec::un_unchecked(UnOp::Neg, &k);
            let kc = BitVec::bin_unchecked(BinOp::Mul, &minus_k, &cv);
            let rest = f
                .add(&fa.scale(&minus_k))
                .add(&Form::of(kc, &[(m, minus_q)]));
            // (Only where the sum's constant is the one the identity gives it: `x − 2·(x &
            // c)` is `(x ^ c) − c`, the spelling of a sign extension, and a constant left
            // beside the XOR hides a wider one from the passes that read known bits.)
            if rest.konst.is_zero()
                && rest.terms.len() + 1 < f.terms.len()
                && best
                    .as_ref()
                    .is_none_or(|b| rest.terms.len() < b.0.terms.len())
            {
                best = Some((rest, op, k));
            }
        }
        let Some((rest, op, k)) = best else {
            continue;
        };
        let atom = r.build(cx, |cx| cx.c_bin(op, a, c))?;
        f = rest.add(&Form::of(BitVec::zero(w), &[(atom, k)]));
        leaves.push(a);
        taken.push(m);
    }
    if taken.is_empty() {
        return Ok(None);
    }
    leaves.extend(
        form.terms
            .iter()
            .map(|t| t.0)
            .filter(|t| !taken.contains(t)),
    );
    leaves.sort_unstable();
    leaves.dedup();
    Ok(Some((f, leaves)))
}

/// Emits `form` canonically.
pub(super) fn emit(r: &mut Runner<'_, '_>, cx: &mut Context, form: &Form) -> Result<u32, Stop> {
    let mut order = form.terms.clone();
    order.sort_by(|a, b| cx.order(a.0, b.0));
    let Plan {
        konst,
        mut terms,
        not: complemented,
    } = plan(form, &order);
    let w = konst.width();
    for (a, _, not) in terms.iter_mut() {
        if *not {
            let x = *a;
            *a = r.build(cx, |cx| cx.c_un(UnOp::Not, x))?;
        }
    }
    terms.sort_by(|a, b| cx.order(a.0, b.0));
    // Positive (signed non-negative) coefficients first, in canonical order; then the negated.
    let (pos, neg): (Vec<_>, Vec<_>) = terms.into_iter().partition(|(_, k, _)| !k.msb());
    let term =
        |r: &mut Runner<'_, '_>, cx: &mut Context, a: u32, k: &BitVec| -> Result<u32, Stop> {
            r.meter.charge(Counter::PassWork, 1)?;
            if *k == BitVec::one(w) {
                return Ok(a);
            }
            if crate::facts::known::count_ones(k) == 1 {
                let sh = BitVec::apply_un(UnOp::Ctz, k).map_err(|e| Stop::Error(e.into()))?;
                return r.build(cx, |cx| {
                    let s = cx.mk_const(&sh)?;
                    cx.c_bin(BinOp::Shl, a, s)
                });
            }
            r.build(cx, |cx| {
                let c = cx.mk_const(k)?;
                cx.c_bin(BinOp::Mul, a, c)
            })
        };
    let mut acc: Option<u32> = None;
    for (a, k, _) in &pos {
        let t = term(r, cx, *a, k)?;
        acc = Some(match acc {
            None => t,
            Some(x) => r.build(cx, |cx| cx.c_bin(BinOp::Add, x, t))?,
        });
    }
    // With no positive term, the constant starts the sum (`5 − 3·x`), or else the first
    // negative term is a product by its (negative) coefficient, one node cheaper than negating
    // it (`y·−2` for `−(y << 1)`); a coefficient of −1 stays a negation.
    let mut konst_left = konst;
    let mut first = None;
    if acc.is_none() && !neg.is_empty() {
        if !konst.is_zero() {
            acc = Some(r.build(cx, |cx| cx.mk_const(&konst))?);
            konst_left = BitVec::zero(w);
        } else if let Some(i) = neg.iter().position(|(_, k, _)| *k != BitVec::ones(w)) {
            let (a, k, _) = neg[i];
            r.meter.charge(Counter::PassWork, 1)?;
            acc = Some(r.build(cx, |cx| {
                let c = cx.mk_const(&k)?;
                cx.c_bin(BinOp::Mul, a, c)
            })?);
            first = Some(i);
        }
    }
    for (i, (a, k, _)) in neg.iter().enumerate() {
        if first == Some(i) {
            continue;
        }
        let nk = BitVec::un_unchecked(UnOp::Neg, k);
        let t = term(r, cx, *a, &nk)?;
        acc = Some(match acc {
            None => r.build(cx, |cx| cx.c_un(UnOp::Neg, t))?,
            Some(x) => r.build(cx, |cx| cx.c_bin(BinOp::Sub, x, t))?,
        });
    }
    r.meter.check()?;
    let sum = match acc {
        None => r.build(cx, |cx| cx.mk_const(&konst_left)),
        Some(x) if konst_left.is_zero() => Ok(x),
        Some(x) => r.build(cx, |cx| {
            let c = cx.mk_const(&konst_left)?;
            cx.c_bin(BinOp::Add, x, c)
        }),
    }?;
    if complemented {
        r.build(cx, |cx| cx.c_un(UnOp::Not, sum))
    } else {
        Ok(sum)
    }
}

/// The leaves of the tree of `op` at `n`, left to right, when there are at most `N`. It reads
/// from the top and stops as soon as the nodes it holds must give more: a tree of `k` leaves
/// takes `2k − 1` steps and a larger one at most `2N`, however deep it is. (Read by recursion
/// to the bottom first, every node of a chain of 128 000 additions cost its depth, 29 s in
/// all, and one of 80 000 overflowed a 2 MiB stack.)
fn leaves<const N: usize>(cx: &Context, n: u32, op: OpCode) -> Option<([u32; N], usize)> {
    let mut out = [0; N];
    let mut len = 0;
    // The nodes still to read, the next one last. Each gives at least one leaf, so `len + top`
    // never passes `N`.
    let mut todo = [0; N];
    let mut top = 1;
    *todo.first_mut()? = n;
    while top > 0 {
        top -= 1;
        let i = todo[top];
        let node = cx.node(i);
        if node.op == op {
            if len + top + 2 > N {
                return None;
            }
            todo[top] = node.b;
            todo[top + 1] = node.a;
            top += 2;
        } else {
            out[len] = i;
            len += 1;
        }
    }
    Some((out, len))
}

/// multiplicative leaves of one term, bounded so factor search never turns a large
/// product into pass work proportional to its tree.
#[derive(Copy, Clone)]
struct Product {
    factors: [u32; MAX_PRODUCT_FACTORS],
    len: usize,
}

const MAX_PRODUCT_FACTORS: usize = 8;

fn product(cx: &Context, n: u32) -> Option<Product> {
    let (factors, len) = leaves(cx, n, OpCode::Mul)?;
    Some(Product { factors, len })
}

/// Additive terms of one sum, bounded for the same reason as [`Product`].
#[derive(Copy, Clone)]
struct Sum {
    terms: [u32; MAX_SUM_TERMS],
    len: usize,
}

const MAX_SUM_TERMS: usize = 16;

fn sum(cx: &Context, n: u32) -> Option<Sum> {
    let (terms, len) = leaves(cx, n, OpCode::Add)?;
    Some(Sum { terms, len })
}

/// A structurally shared factor and its position in every product, preferring a non-constant.
fn common_factor(cx: &Context, products: &[Product]) -> Option<(u32, [usize; MAX_SUM_TERMS])> {
    let first = products.first()?;
    for constants in [false, true] {
        for &factor in &first.factors[..first.len] {
            if cx.is_const(factor) != constants {
                continue;
            }
            let mut positions = [0; MAX_SUM_TERMS];
            let mut found = true;
            for (i, p) in products.iter().enumerate() {
                let Some(j) = p.factors[..p.len].iter().position(|&x| x == factor) else {
                    found = false;
                    break;
                };
                positions[i] = j;
            }
            if found {
                return Some((factor, positions));
            }
        }
    }
    None
}

/// `a·x + a·~x`, including extra factors shared by both products, is `-a` (and `-(a·x) - a·~x`
/// is `+a` when `negated` is `true`).
///
/// Do this directly rather than through [`factor_sum`]'s one-factor-at-a-time rewrite. When
/// both products are also used elsewhere, the intermediate factored form does not shrink the
/// live DAG and is correctly rejected before the complementary cofactors meet.
fn complementary_products(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    products: &[Product],
    negated: bool,
) -> Result<Option<Step>, Stop> {
    let [left, right] = products else {
        return Ok(None);
    };
    let mut used = [false; MAX_PRODUCT_FACTORS];
    let mut common = [0; MAX_PRODUCT_FACTORS];
    let mut common_len = 0;
    let mut left_only = None;
    for &factor in &left.factors[..left.len] {
        if let Some(i) = right.factors[..right.len]
            .iter()
            .enumerate()
            .position(|(i, other)| !used[i] && *other == factor)
        {
            used[i] = true;
            common[common_len] = factor;
            common_len += 1;
        } else if left_only.replace(factor).is_some() {
            return Ok(None);
        }
    }
    let mut right_only = None;
    for (i, &factor) in right.factors[..right.len].iter().enumerate() {
        if !used[i] && right_only.replace(factor).is_some() {
            return Ok(None);
        }
    }
    let Some((a, b)) = left_only.zip(right_only) else {
        return Ok(None);
    };
    if !cx.are_bitwise_complements(a, b) {
        return Ok(None);
    }

    let before = cx.len() as u32;
    let mut shared = match common[..common_len].split_first() {
        Some((&first, rest)) => {
            let mut out = first;
            for &factor in rest {
                out = r.build(cx, |cx| cx.c_bin(BinOp::Mul, out, factor))?;
            }
            out
        }
        None => {
            let one = BitVec::one(cx.width_of(n));
            r.build(cx, |cx| cx.mk_const(&one))?
        }
    };
    if !negated {
        shared = r.build(cx, |cx| cx.c_un(UnOp::Neg, shared))?;
    }
    let mut atoms = [0; MAX_PRODUCT_FACTORS * 2];
    let mut count = 0;
    for product in products {
        for &factor in &product.factors[..product.len] {
            if !atoms[..count].contains(&factor) {
                atoms[count] = factor;
                count += 1;
            }
        }
    }
    Ok(Some(finish(
        r,
        cx,
        PassKind::Linear,
        n,
        shared,
        before,
        &atoms[..count],
        Fin::FINAL,
    )?))
}

/// A product rebuilt without one of its factors.
fn without_factor(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    p: &Product,
    skip: usize,
) -> Result<u32, Stop> {
    if p.len == 1 {
        let one = BitVec::one(cx.width_of(p.factors[0]));
        return r.build(cx, |cx| cx.mk_const(&one));
    }
    let first = usize::from(skip == 0);
    let mut out = p.factors[first];
    for (i, &f) in p.factors[..p.len].iter().enumerate() {
        if i == skip || i == first {
            continue;
        }
        out = r.build(cx, |cx| cx.c_bin(BinOp::Mul, out, f))?;
    }
    Ok(out)
}

/// `a·x + a·y + …` written as `a·(x + y + …)`, including where products group more factors.
/// The commit rule keeps the rewrite only when it shrinks the live DAG. Factoring the whole
/// bounded sum avoids rejecting an intermediate pair when its product is shared elsewhere.
/// `None` when `n` is no such sum; a `Normal` step is what the candidates it declined
/// contribute.
fn factor_sum(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let un = cx.node(n);
    // Handle signed two-product complementary pairs:
    //   `-(a·x) - a·~x == a` (`Sub(Neg(p1), p2)`),
    //   `a·x - -(a·~x) == -a` (`Sub(p1, Neg(p2))`),
    //   `-(a·x) + -(a·~x) == a` (`Add(Neg(p1), Neg(p2))`).
    let signed_pair = match un.op {
        OpCode::Sub if cx.node(un.a).op == OpCode::Neg => Some((cx.node(un.a).a, un.b, true)),
        OpCode::Sub if cx.node(un.b).op == OpCode::Neg => Some((un.a, cx.node(un.b).a, false)),
        OpCode::Add if cx.node(un.a).op == OpCode::Neg && cx.node(un.b).op == OpCode::Neg => {
            Some((cx.node(un.a).a, cx.node(un.b).a, true))
        }
        _ => None,
    };
    if let Some((lhs, rhs, negated)) = signed_pair
        && let (Some(p1), Some(p2)) = (product(cx, lhs), product(cx, rhs))
        && let Some(step) = complementary_products(r, cx, n, &[p1, p2], negated)?
    {
        return Ok(Some(step));
    }
    let Some(sum) = sum(cx, n) else {
        return Ok(None);
    };
    if sum.len < 2 {
        return Ok(None);
    }
    let mut products = [Product {
        factors: [0; MAX_PRODUCT_FACTORS],
        len: 0,
    }; MAX_SUM_TERMS];
    for (slot, &term) in products.iter_mut().zip(&sum.terms[..sum.len]) {
        let Some(p) = product(cx, term) else {
            return Ok(None);
        };
        *slot = p;
    }
    let products = &products[..sum.len];
    let declined = match complementary_products(r, cx, n, products, false)? {
        Some(Step::Normal(f)) => f,
        Some(step) => return Ok(Some(step)),
        None => Fin::FINAL,
    };
    let Some((factor, positions)) = common_factor(cx, products) else {
        return Ok(Some(Step::Normal(declined)));
    };
    let before = cx.len() as u32;
    let mut extra_atoms: Vec<u32> = Vec::new();
    let mut rest = None;
    for (i, p) in products.iter().enumerate() {
        let q = without_factor(r, cx, p, positions[i])?;
        rest = Some(match rest {
            None => q,
            Some(a) => {
                // Fold `(c1 ± y) + c2` directly so `(-2 - y) * x + x` simplifies to `~y * x`
                // instead of building an unsimplified `((-2 - y) + 1) * x`.
                let fold_const_sum =
                    |cx: &mut Context, lhs: u32, c2: BitVec| -> Result<Option<u32>, crate::Error> {
                        let ln = cx.node(lhs);
                        if ln.op == OpCode::Sub
                            && let Some(c1) = cx.const_val(ln.a)
                        {
                            let c = BitVec::bin_unchecked(BinOp::Add, &c1, &c2);
                            return Ok(Some(if c.is_zero() {
                                cx.c_un(UnOp::Neg, ln.b)?
                            } else if c.is_ones() {
                                cx.c_un(UnOp::Not, ln.b)?
                            } else {
                                let ck = cx.mk_const(&c)?;
                                cx.c_bin(BinOp::Sub, ck, ln.b)?
                            }));
                        }
                        if ln.op == OpCode::Add
                            && let Some(c1) = cx.const_val(ln.b)
                        {
                            let c = BitVec::bin_unchecked(BinOp::Add, &c1, &c2);
                            return Ok(Some(if c.is_zero() {
                                ln.a
                            } else {
                                let ck = cx.mk_const(&c)?;
                                cx.c_bin(BinOp::Add, ln.a, ck)?
                            }));
                        }
                        Ok(None)
                    };
                let record_folded = |cx: &Context, id: u32, extra: &mut Vec<u32>| {
                    if id < before {
                        extra.push(id);
                    } else {
                        for c in cx.node(id).children() {
                            if c < before {
                                extra.push(c);
                            }
                        }
                    }
                };
                if let Some(cq) = cx.const_val(q) {
                    if let Some(folded) = r.build(cx, |cx| fold_const_sum(cx, a, cq))? {
                        record_folded(cx, folded, &mut extra_atoms);
                        folded
                    } else {
                        r.build(cx, |cx| cx.c_bin(BinOp::Add, a, q))?
                    }
                } else if let Some(ca) = cx.const_val(a) {
                    if let Some(folded) = r.build(cx, |cx| fold_const_sum(cx, q, ca))? {
                        record_folded(cx, folded, &mut extra_atoms);
                        folded
                    } else {
                        r.build(cx, |cx| cx.c_bin(BinOp::Add, a, q))?
                    }
                } else {
                    r.build(cx, |cx| cx.c_bin(BinOp::Add, a, q))?
                }
            }
        });
    }
    let Some(rest) = rest else {
        return Ok(Some(Step::Normal(declined)));
    };
    let factored = r.build(cx, |cx| cx.c_bin(BinOp::Mul, factor, rest))?;
    let mut atoms = [0; MAX_PRODUCT_FACTORS * MAX_SUM_TERMS + 8];
    let mut count = 0;
    for p in products {
        for a in &p.factors[..p.len] {
            if !atoms[..count].contains(a) {
                atoms[count] = *a;
                count += 1;
            }
        }
    }
    for a in extra_atoms {
        if a < before && count < atoms.len() && !atoms[..count].contains(&a) {
            atoms[count] = a;
            count += 1;
        }
    }
    Ok(Some(
        match finish(
            r,
            cx,
            PassKind::Linear,
            n,
            factored,
            before,
            &atoms[..count],
            Fin::FINAL,
        )? {
            Step::Normal(f) => Step::Normal(f.and(declined)),
            step => step,
        },
    ))
}

/// Evaluate the sum down matching arms of its selects. A shift inside an arm scales
/// its coefficient just as it would outside the select. Thus a select of `4*x` and
/// `4*y` cancels four times the select of `x` and `y`, even with nested choices or
/// pre-folded constant arms. Only walk choices already present in *every* remaining
/// term; never specialize an expression on an unrelated guard.
fn selected_constant(
    cx: &Context,
    terms: &[(u32, BitVec)],
    konst: BitVec,
    fuel: &mut u32,
) -> Option<BitVec> {
    let guard = cx.node(terms.first()?.0).a;
    if !terms.iter().all(|&(a, _)| {
        let n = cx.node(a);
        n.op == OpCode::Select && n.a == guard
    }) {
        return None;
    }
    let mut answer = None;
    for truth in [true, false] {
        let mut offset = konst;
        let mut out = [(0, BitVec::zero(konst.width())); SELECT_TERMS];
        let mut len = 0;
        for &(a, mut k) in terms {
            let s = cx.node(a);
            let mut v = if truth { s.b } else { s.c };
            loop {
                *fuel = fuel.checked_sub(1)?;
                let n = cx.node(v);
                if n.op == OpCode::Shl
                    && let Some(j) = cx.const_val(n.b)
                {
                    k = BitVec::bin_unchecked(BinOp::Shl, &k, &j);
                    v = n.a;
                } else if n.op == OpCode::Mul
                    && let Some((x, c)) = with_const(cx, v)
                {
                    k = BitVec::bin_unchecked(BinOp::Mul, &k, &cx.const_val(c)?);
                    v = x;
                } else {
                    break;
                }
            }
            if k.is_zero() {
                continue;
            }
            if let Some(c) = cx.const_val(v) {
                let d = BitVec::bin_unchecked(BinOp::Mul, &k, &c);
                offset = BitVec::bin_unchecked(BinOp::Add, &offset, &d);
            } else if let Some(i) = out[..len].iter().position(|(x, _)| *x == v) {
                let coef = BitVec::bin_unchecked(BinOp::Add, &out[i].1, &k);
                if coef.is_zero() {
                    len -= 1;
                    out[i] = out[len];
                } else {
                    out[i].1 = coef;
                }
            } else {
                out[len] = (v, k);
                len += 1;
            }
        }
        let value = if len == 0 {
            offset
        } else {
            selected_constant(cx, &out[..len], offset, fuel)?
        };
        if answer.is_some_and(|v| v != value) {
            return None;
        }
        answer = Some(value);
    }
    answer
}

const SELECT_TERMS: usize = 8;
const SELECT_WORK: u32 = 48;

/// The linear pass at `n`. It tries several candidates in turn, and what each one it declines
/// contributes stays in the result: a candidate rejected only because a part of the node has
/// another user is not rejected for good (the user may go), whichever candidate it was. Kept
/// of the last candidate alone, the node was remembered as final in a form the next call, in a
/// context without that memory, rewrote.
/// Canonicalize additive 2-bit selector tables into flat sums of 1-bit selects:
/// - `select(a, select(b, c10 + c01, c10), select(b, c01, 0))` -> `select(a, c10, 0) + select(b, c01, 0)`
/// - `select(a, s + k, s)` (where `s` is a constant-armed `select`) -> `s + select(a, k, 0)`
fn additive_select(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    if node.op != OpCode::Select {
        return Ok(None);
    }
    let w = cx.width_of(n);
    let zero = BitVec::zero(w);
    let (cond, t, f) = (node.a, node.b, node.c);

    let bit_key = |id: u32| -> (u32, u16) {
        let bn = cx.node(id);
        if bn.op == OpCode::Extract && bn.width == 1 {
            if bn.b == 0 && cx.node(bn.a).op == OpCode::LShr {
                let sn = cx.node(bn.a);
                if let Some(s) = cx.const_val(sn.b).and_then(|v| v.to_u64())
                    && s < u64::from(cx.wid(sn.a))
                {
                    return (sn.a, s as u16);
                }
            }
            return (bn.a, bn.b as u16);
        }
        (id, 0)
    };
    let scaled_bit_arm = |arm: u32| -> Option<((u32, u16), BitVec)> {
        let an = cx.node(arm);
        let one = BitVec::from_u64(w, 1).ok()?;
        let (unit, scale) = match an.op {
            OpCode::Sext if cx.wid(an.a) == 1 => return Some((bit_key(an.a), BitVec::ones(w))),
            OpCode::Mul => {
                if let Some(k) = cx.const_val(an.b) {
                    (an.a, k)
                } else {
                    (an.b, cx.const_val(an.a)?)
                }
            }
            OpCode::Shl => {
                let s = cx.const_val(an.b)?.to_u64()?;
                if s >= u64::from(w.bits()) {
                    return None;
                }
                (an.a, crate::facts::known::bv_shl(&one, s as u32))
            }
            _ => (arm, one),
        };
        let un = cx.node(unit);
        let is_one_const = |id: u32| cx.const_val(id).and_then(|v| v.to_u64()) == Some(1);
        let key = if un.op == OpCode::Zext && cx.wid(un.a) == 1 {
            bit_key(un.a)
        } else if un.op == OpCode::And && (is_one_const(un.a) || is_one_const(un.b)) {
            let v = if is_one_const(un.b) { un.a } else { un.b };
            let vn = cx.node(v);
            if vn.op == OpCode::LShr
                && let Some(s) = cx.const_val(vn.b).and_then(|v| v.to_u64())
                && s < u64::from(cx.wid(vn.a))
            {
                (vn.a, s as u16)
            } else {
                (v, 0)
            }
        } else {
            return None;
        };
        Some((key, scale))
    };

    // Pattern 1: `select(a, s + k, s)` or `select(a, s, s + k)` where `s` is a constant-armed
    // select or a 1-bit scaled arm (also matching disjoint `s | k` / `s ^ k`).
    let base_known_mask = |id: u32| -> Option<BitVec> {
        let sn = cx.node(id);
        if sn.op == OpCode::Select
            && let (Some(c1), Some(c0)) = (cx.const_val(sn.b), cx.const_val(sn.c))
        {
            return Some(BitVec::bin_unchecked(BinOp::Or, &c1, &c0));
        }
        scaled_bit_arm(id).map(|(_, scale)| scale)
    };
    let add_const_of = |sum_id: u32, base_id: u32, base_mask: &BitVec| -> Option<BitVec> {
        let sn = cx.node(sum_id);
        match sn.op {
            OpCode::Add if sn.a == base_id => cx.const_val(sn.b),
            OpCode::Add if sn.b == base_id => cx.const_val(sn.a),
            OpCode::Sub if sn.a == base_id => cx
                .const_val(sn.b)
                .map(|k| BitVec::un_unchecked(UnOp::Neg, &k)),
            OpCode::Or | OpCode::Xor if sn.a == base_id => cx
                .const_val(sn.b)
                .filter(|k| BitVec::bin_unchecked(BinOp::And, k, base_mask).is_zero()),
            OpCode::Or | OpCode::Xor if sn.b == base_id => cx
                .const_val(sn.a)
                .filter(|k| BitVec::bin_unchecked(BinOp::And, k, base_mask).is_zero()),
            _ => None,
        }
    };
    if let Some(mask) = base_known_mask(f)
        && let Some(k) = add_const_of(t, f, &mask)
    {
        let before = cx.len() as u32;
        let kv = r.build(cx, |cx| cx.mk_const(&k))?;
        let zv = r.build(cx, |cx| cx.mk_const(&zero))?;
        let e = r.build(cx, |cx| {
            let sel = cx.c_select(cond, kv, zv)?;
            cx.c_bin(BinOp::Add, f, sel)
        })?;
        let mut stops = vec![cond, f];
        if kv < before {
            stops.push(kv);
        }
        if zv < before {
            stops.push(zv);
        }
        return super::finish_with(
            r,
            cx,
            PassKind::Linear,
            n,
            e,
            before,
            &stops,
            Fin::FINAL,
            true,
        )
        .map(Some);
    }
    if let Some(mask) = base_known_mask(t)
        && let Some(k) = add_const_of(f, t, &mask)
    {
        let before = cx.len() as u32;
        let kv = r.build(cx, |cx| cx.mk_const(&k))?;
        let zv = r.build(cx, |cx| cx.mk_const(&zero))?;
        let e = r.build(cx, |cx| {
            let sel = cx.c_select(cond, zv, kv)?;
            cx.c_bin(BinOp::Add, t, sel)
        })?;
        let mut stops = vec![cond, t];
        if kv < before {
            stops.push(kv);
        }
        if zv < before {
            stops.push(zv);
        }
        return super::finish_with(
            r,
            cx,
            PassKind::Linear,
            n,
            e,
            before,
            &stops,
            Fin::FINAL,
            true,
        )
        .map(Some);
    }

    // Pattern 2: `select(a, select(b, c11, c10), select(b', f1, f0))` where `b' == b` or `~b`
    // and `c11 + c00 == c10 + c01 (mod 2^w)`.
    let (tn, fn_) = (cx.node(t), cx.node(f));
    if tn.op == OpCode::Select && fn_.op == OpCode::Select {
        let (Some(c11), Some(c10), Some(f1), Some(f0)) = (
            cx.const_val(tn.b),
            cx.const_val(tn.c),
            cx.const_val(fn_.b),
            cx.const_val(fn_.c),
        ) else {
            return Ok(None);
        };
        let b = tn.a;
        let (c01, c00) = if fn_.a == b {
            (f1, f0)
        } else if super::bitwise::complementary_conds(cx, fn_.a, b) {
            (f0, f1)
        } else {
            return Ok(None);
        };
        let lhs = BitVec::bin_unchecked(BinOp::Add, &c11, &c00);
        let rhs = BitVec::bin_unchecked(BinOp::Add, &c10, &c01);
        if lhs == rhs && cond != b && !super::bitwise::complementary_conds(cx, cond, b) {
            let split_consts = if c00.is_zero() {
                Some(((c10, zero), (c01, zero)))
            } else if c01.is_zero() {
                Some(((c11, zero), (zero, c00)))
            } else if c10.is_zero() {
                Some(((zero, c00), (c11, zero)))
            } else if c11.is_zero() {
                Some(((zero, c01), (zero, c10)))
            } else {
                let d = BitVec::bin_unchecked(BinOp::Sub, &c01, &c00);
                Some(((c10, c00), (d, zero)))
            };
            if let Some(((a_t, a_f), (b_t, b_f))) = split_consts {
                let before = cx.len() as u32;
                let ka_t = r.build(cx, |cx| cx.mk_const(&a_t))?;
                let ka_f = r.build(cx, |cx| cx.mk_const(&a_f))?;
                let kb_t = r.build(cx, |cx| cx.mk_const(&b_t))?;
                let kb_f = r.build(cx, |cx| cx.mk_const(&b_f))?;
                let e = r.build(cx, |cx| {
                    let s1 = cx.c_select(cond, ka_t, ka_f)?;
                    let s2 = cx.c_select(b, kb_t, kb_f)?;
                    cx.c_bin(BinOp::Add, s1, s2)
                })?;
                let mut stops = vec![cond, b];
                for c in [ka_t, ka_f, kb_t, kb_f] {
                    if c < before && !stops.contains(&c) {
                        stops.push(c);
                    }
                }
                return super::finish_with(
                    r,
                    cx,
                    PassKind::Linear,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )
                .map(Some);
            }
        }
    }

    // Pattern 2b: `select(a, select(b, c11, c10), f)` (or symmetric) where `f` is already a
    // canonical 1-bit scaled value of `b` equal to `c11 - c10` (e.g. `zext(b) * d`, `zext(b) << k`,
    // or `(x >>u lo & 1) * d` when `b` is `extract<lo, 1>(x)`), rewriting to `select(a, c10, 0) + f`.
    if tn.op == OpCode::Select
        && let (Some(c11), Some(c10)) = (cx.const_val(tn.b), cx.const_val(tn.c))
        && let Some((fkey, fscale)) = scaled_bit_arm(f)
        && fkey == bit_key(tn.a)
        && fscale == BitVec::bin_unchecked(BinOp::Sub, &c11, &c10)
    {
        let before = cx.len() as u32;
        let zv = r.build(cx, |cx| cx.mk_const(&zero))?;
        let k1 = r.build(cx, |cx| cx.mk_const(&c10))?;
        let e = r.build(cx, |cx| {
            let s1 = cx.c_select(cond, k1, zv)?;
            cx.c_bin(BinOp::Add, s1, f)
        })?;
        let mut stops = vec![cond, f];
        for c in [zv, k1] {
            if c < before && !stops.contains(&c) {
                stops.push(c);
            }
        }
        return super::finish_with(
            r,
            cx,
            PassKind::Linear,
            n,
            e,
            before,
            &stops,
            Fin::FINAL,
            true,
        )
        .map(Some);
    }
    if fn_.op == OpCode::Select
        && let (Some(c01), Some(c00)) = (cx.const_val(fn_.b), cx.const_val(fn_.c))
        && let Some((tkey, tscale)) = scaled_bit_arm(t)
        && tkey == bit_key(fn_.a)
        && tscale == BitVec::bin_unchecked(BinOp::Sub, &c01, &c00)
    {
        let before = cx.len() as u32;
        let zv = r.build(cx, |cx| cx.mk_const(&zero))?;
        let k0 = r.build(cx, |cx| cx.mk_const(&c00))?;
        let e = r.build(cx, |cx| {
            let s1 = cx.c_select(cond, zv, k0)?;
            cx.c_bin(BinOp::Add, s1, t)
        })?;
        let mut stops = vec![cond, t];
        for c in [zv, k0] {
            if c < before && !stops.contains(&c) {
                stops.push(c);
            }
        }
        return super::finish_with(
            r,
            cx,
            PassKind::Linear,
            n,
            e,
            before,
            &stops,
            Fin::FINAL,
            true,
        )
        .map(Some);
    }
    // Pattern 3: `select(c, k1 * base, k2 * base)` -> `base * select(c, k1, k2)`.
    // Works even when one arm's multiplier is even (where `scaled_base` shifts out trailing zeros
    // and halves the modulus) by dividing by the odd arm's pivot coefficient and verifying exact
    // equality modulo `2^w` on the other arm.
    #[cfg(feature = "mba")]
    if cx.const_val(t).is_none()
        && cx.const_val(f).is_none()
        && (linear_op(cx.node(t).op) || linear_op(cx.node(f).op))
    {
        let ft = form_of(r, cx, t)?;
        let ff = form_of(r, cx, f)?;
        if !ft.terms.is_empty()
            && ft.terms.len() <= BASE_TERMS
            && ft.terms.len() == ff.terms.len()
            && ft
                .terms
                .iter()
                .zip(&ff.terms)
                .all(|(&(a, _), &(b, _))| a == b)
        {
            type ScaledSelectMatch = (BitVec, BitVec, BitVec, Vec<(u32, BitVec)>);
            let matched = (|| -> Option<ScaledSelectMatch> {
                let (k0_t, k0_f) = (ft.terms[0].1, ff.terms[0].1);
                if k0_t == k0_f {
                    return None;
                }
                if let Some(inv) = crate::invert::mul_inverse(&k0_t) {
                    let base_k = BitVec::bin_unchecked(BinOp::Mul, &ft.konst, &inv);
                    let base: Vec<(u32, BitVec)> = ft
                        .terms
                        .iter()
                        .map(|&(a, k)| (a, BitVec::bin_unchecked(BinOp::Mul, &k, &inv)))
                        .collect();
                    if BitVec::bin_unchecked(BinOp::Mul, &base_k, &k0_f) == ff.konst
                        && base.iter().zip(&ff.terms).all(|(&(_, bk), &(_, fk))| {
                            BitVec::bin_unchecked(BinOp::Mul, &bk, &k0_f) == fk
                        })
                    {
                        return Some((k0_t, k0_f, base_k, base));
                    }
                }
                if let Some(inv) = crate::invert::mul_inverse(&k0_f) {
                    let base_k = BitVec::bin_unchecked(BinOp::Mul, &ff.konst, &inv);
                    let base: Vec<(u32, BitVec)> = ff
                        .terms
                        .iter()
                        .map(|&(a, k)| (a, BitVec::bin_unchecked(BinOp::Mul, &k, &inv)))
                        .collect();
                    if BitVec::bin_unchecked(BinOp::Mul, &base_k, &k0_t) == ft.konst
                        && base.iter().zip(&ft.terms).all(|(&(_, bk), &(_, tk))| {
                            BitVec::bin_unchecked(BinOp::Mul, &bk, &k0_t) == tk
                        })
                    {
                        return Some((k0_t, k0_f, base_k, base));
                    }
                }
                if ft.konst.is_zero()
                    && ff.konst.is_zero()
                    && let (Some((kt, bt)), Some((kf, bf))) = (scaled_base(&ft), scaled_base(&ff))
                    && bt == bf
                    && kt != kf
                {
                    return Some((kt, kf, zero, bt));
                }
                None
            })();
            if let Some((kt, kf, bk, bt)) = matched {
                let before = cx.len() as u32;
                let base = emit(r, cx, &Form::of(bk, &bt))?;
                let sel = r.build(cx, |cx| {
                    let c1 = cx.mk_const(&kt)?;
                    let c2 = cx.mk_const(&kf)?;
                    cx.c_select(cond, c1, c2)
                })?;
                let e = r.build(cx, |cx| cx.c_bin(BinOp::Mul, base, sel))?;
                let mut stops: Vec<u32> = bt.iter().map(|&(a, _)| a).collect();
                stops.push(cond);
                return finish(
                    r,
                    cx,
                    PassKind::Linear,
                    n,
                    e,
                    before,
                    &stops,
                    ft.fin.and(ff.fin),
                )
                .map(Some);
            }
        }
    }

    Ok(None)
}

/// Whether `part` is syntactically a bitwise subset of `whole` (`part & ~whole == 0`),
/// detected by checking if any `And`-conjunct of `part` is an `Or`-disjunct of `whole`.
fn syntactic_bitwise_subset(cx: &Context, part: u32, whole: u32) -> bool {
    let mut disjuncts = Vec::with_capacity(8);
    let mut stack = vec![whole];
    while let Some(i) = stack.pop() {
        if disjuncts.len() >= 16 {
            break;
        }
        let n = cx.node(i);
        if n.op == OpCode::Or {
            stack.push(n.a);
            stack.push(n.b);
        } else {
            disjuncts.push(i);
        }
    }
    let mut cstack = vec![part];
    let mut seen = 0usize;
    while let Some(i) = cstack.pop() {
        if disjuncts.contains(&i) {
            return true;
        }
        seen += 1;
        if seen >= 16 {
            break;
        }
        let n = cx.node(i);
        if n.op == OpCode::And {
            cstack.push(n.a);
            cstack.push(n.b);
        }
    }
    false
}

/// Exact bit-by-bit check whether `a + k + init_carry (mod 2^W)` has a deterministic carry at
/// every bit position `0..W` (allowing bit `W - 1` to flip since its carry-out is discarded).
/// When `Some(flip)` is returned, `a + k + init_carry == a ^ flip` identically across all `2^W`
/// inputs (for `init_carry == false`, `a + k == a ^ flip`; for `init_carry == true` on `~a`,
/// `k - a == (~a) ^ flip == a ^ (~flip)`).
pub(super) fn add_const_bitwise_xor(
    kb: &crate::facts::KnownBits,
    k: &BitVec,
    init_carry: bool,
) -> Option<BitVec> {
    let w = k.width();
    let wb = w.bits();
    if wb <= 64 {
        let mask = u64::MAX >> (64 - wb);
        let kz = kb.known_zero().limbs()[0] & mask;
        let ko = kb.known_one().limbs()[0] & mask;
        let kv = k.limbs()[0] & mask;
        let mut flip = 0u64;
        let mut carry = u8::from(init_carry);
        for i in 0..wb {
            let bit = 1u64 << i;
            let kbit = ((kv >> i) & 1) as u8;
            let is_0 = (kz & bit) != 0;
            let is_1 = (ko & bit) != 0;
            if is_0 || is_1 {
                let ab = u8::from(is_1);
                let s = ab + kbit + carry;
                if ((s & 1) ^ ab) != 0 {
                    flip |= bit;
                }
                carry = s >> 1;
            } else {
                let kc = kbit + carry;
                if i + 1 == wb {
                    if (kc & 1) != 0 {
                        flip |= bit;
                    }
                    carry = 0;
                } else {
                    match kc {
                        0 => carry = 0,
                        2 => carry = 1,
                        _ => return None,
                    }
                }
            }
        }
        return Some(BitVec::wrapping_from_u64(w, flip));
    }
    let mut limbs = [0u64; 8];
    let mut carry = u8::from(init_carry);
    for i in 0..wb {
        let kbit = u8::from(k.bit(i) == Some(true));
        let is_0 = kb.known_zero().bit(i) == Some(true);
        let is_1 = kb.known_one().bit(i) == Some(true);
        if is_0 || is_1 {
            let ab = u8::from(is_1);
            let s = ab + kbit + carry;
            if ((s & 1) ^ ab) != 0 {
                limbs[(i / 64) as usize] |= 1u64 << (i % 64);
            }
            carry = s >> 1;
        } else {
            let kc = kbit + carry;
            if i + 1 == wb {
                if (kc & 1) != 0 {
                    limbs[(i / 64) as usize] |= 1u64 << (i % 64);
                }
                carry = 0;
            } else {
                match kc {
                    0 => carry = 0,
                    2 => carry = 1,
                    _ => return None,
                }
            }
        }
    }
    Some(BitVec::wrapping_from_limbs(w, &limbs))
}

fn invert_known(kb: &crate::facts::KnownBits) -> crate::facts::KnownBits {
    crate::facts::KnownBits::new(kb.known_one(), kb.known_zero())
        .expect("swapping known_zero and known_one preserves disjointness")
}

fn build_xor_const(cx: &mut Context, x: u32, kv: &BitVec) -> Result<u32, crate::Error> {
    if kv.is_zero() {
        Ok(x)
    } else if kv.is_ones() {
        cx.c_un(UnOp::Not, x)
    } else {
        let kc = cx.mk_const(kv)?;
        cx.c_bin(BinOp::Xor, x, kc)
    }
}

pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let op = node.op;
    if op == OpCode::Select
        && let Some(step) = additive_select(r, cx, n)?
    {
        return Ok(step);
    }
    let mut pre_declined = Fin::FINAL;
    // Absorb a trailing high-byte constant add into an inner SWAR/lane adder
    // (e.g. `((%0 & 0x7f7e7f787f7e7e) + C ^ %0 & 0xff80818087808181) + 0xb100000000000000`).
    if matches!(op, OpCode::Add | OpCode::Sub)
        && let Some((inner, c_bv)) = match (op, cx.const_val(node.a), cx.const_val(node.b)) {
            (OpCode::Add, None, Some(c)) => Some((node.a, c)),
            (OpCode::Add, Some(c), None) => Some((node.b, c)),
            (OpCode::Sub, None, Some(c)) => Some((node.a, BitVec::un_unchecked(UnOp::Neg, &c))),
            _ => None,
        }
        && crate::facts::known::trailing_zeros(&c_bv) >= 8
        && matches!(cx.node(inner).op, OpCode::Xor | OpCode::Or)
        && let Some(step) = super::bitwise::packed_lane_add(r, cx, n)?
    {
        match step {
            Step::Normal(f) => pre_declined = pre_declined.and(f),
            done => return Ok(done),
        }
    }
    // Canonicalize `c - (x ^ k) -> (x ^ ~k) + (c + 1)` and `c - (a | (b ^ k)) -> ((a | b) ^ ~k) + (c + 1)`
    // (when `a & k == 0`, so `a | (b ^ k) == (a | b) ^ k`), normalizing negated-XOR pointer decoders
    // to the standard additive `(... ^ K2) + C2` form without introducing extra nodes.
    if op == OpCode::Sub
        && let Some(c_bv) = cx.const_val(node.a)
    {
        let bn = cx.node(node.b);
        let mut xk_fin = Fin::FINAL;
        let xk_match: Option<(u32, Option<u32>, BitVec)> = if bn.op == OpCode::Xor {
            match (cx.const_val(bn.a), cx.const_val(bn.b)) {
                (None, Some(k)) => Some((bn.a, None, k)),
                (Some(k), None) => Some((bn.b, None, k)),
                _ => None,
            }
        } else if bn.op == OpCode::Or {
            let mut found = None;
            for (xor_id, other_id) in [(bn.a, bn.b), (bn.b, bn.a)] {
                let xn = cx.node(xor_id);
                if xn.op != OpCode::Xor {
                    continue;
                }
                let inner = match (cx.const_val(xn.a), cx.const_val(xn.b)) {
                    (None, Some(k)) => Some((xn.a, k)),
                    (Some(k), None) => Some((xn.b, k)),
                    _ => None,
                };
                if let Some((x, k_bv)) = inner {
                    let (ko_opt, kfin) = super::known(r, cx, other_id)?;
                    if let Some(ko) = ko_opt
                        && BitVec::bin_unchecked(
                            BinOp::Or,
                            &ko.known_zero(),
                            &BitVec::un_unchecked(UnOp::Not, &k_bv),
                        )
                        .is_ones()
                    {
                        xk_fin = kfin;
                        found = Some((x, Some(other_id), k_bv));
                        break;
                    } else {
                        pre_declined = pre_declined.and(kfin.unchanged());
                    }
                }
            }
            found
        } else {
            None
        };
        if let Some((x, or_other, k_bv)) = xk_match {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let base_x = match or_other {
                    Some(other) => cx.c_bin(BinOp::Or, other, x)?,
                    None => x,
                };
                let not_k = BitVec::un_unchecked(UnOp::Not, &k_bv);
                let xored = build_xor_const(cx, base_x, &not_k)?;
                let c_plus_1 = BitVec::bin_unchecked(BinOp::Add, &c_bv, &BitVec::one(c_bv.width()));
                if c_plus_1.is_zero() {
                    Ok(xored)
                } else {
                    let kc = cx.mk_const(&c_plus_1)?;
                    cx.c_bin(BinOp::Add, xored, kc)
                }
            })?;
            let mut stops = Vec::with_capacity(2);
            if x < before && !cx.is_const(x) {
                stops.push(x);
            }
            if let Some(other) = or_other
                && other < before
                && !cx.is_const(other)
                && !stops.contains(&other)
            {
                stops.push(other);
            }
            match super::finish_with(r, cx, PassKind::Linear, n, e, before, &stops, xk_fin, true)? {
                Step::Normal(f) => pre_declined = pre_declined.and(f),
                done => return Ok(done),
            }
        }
    }
    // Borrow-free subtraction: whenever `b <=_bitwise a` at every bit (`known_zero(b) | known_one(a)
    // == all_ones`, covering both constant supersets `c - b` and general `(x | mask) - (y & mask)`),
    // `a - b == a ^ b` at any width with zero borrows.
    if op == OpCode::Sub && cx.const_val(node.b).is_none() {
        let (ka_opt, kfin_a) = super::known(r, cx, node.a)?;
        let (kb_opt, kfin_b) = super::known(r, cx, node.b)?;
        let kfin = kfin_a.and(kfin_b);
        if let (Some(ka), Some(kb)) = (ka_opt, kb_opt)
            && BitVec::bin_unchecked(BinOp::Or, &kb.known_zero(), &ka.known_one()).is_ones()
        {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| cx.c_bin(BinOp::Xor, node.a, node.b))?;
            let mut stops = vec![node.a, node.b];
            stops.sort_unstable();
            stops.dedup();
            match super::finish_with(r, cx, PassKind::Linear, n, e, before, &stops, kfin, true)? {
                Step::Normal(f) => pre_declined = pre_declined.and(f),
                done => return Ok(done),
            }
        } else {
            pre_declined = pre_declined.and(kfin.unchanged());
        }
    }
    // Borrow-free reassociation: `(a - b) + c == a + (b ^ c)` whenever `b <=_bitwise c`
    // (`known_zero(b) | c == all_ones`), turning `(x - (y & mask)) + const_superset` into
    // carry-free addition/or without borrows.
    if op == OpCode::Add
        && let Some((sub_id, c_id, c_bv)) = match (cx.const_val(node.a), cx.const_val(node.b)) {
            (None, Some(c)) if cx.node(node.a).op == OpCode::Sub => Some((node.a, node.b, c)),
            (Some(c), None) if cx.node(node.b).op == OpCode::Sub => Some((node.b, node.a, c)),
            _ => None,
        }
    {
        let sn = cx.node(sub_id);
        if cx.const_val(sn.b).is_none() {
            let (kb_opt, kfin) = super::known(r, cx, sn.b)?;
            if let Some(kb) = kb_opt
                && BitVec::bin_unchecked(BinOp::Or, &kb.known_zero(), &c_bv).is_ones()
            {
                let before = cx.len() as u32;
                let x = r.build(cx, |cx| cx.c_bin(BinOp::Xor, sn.b, c_id))?;
                let e = r.build(cx, |cx| cx.c_bin(BinOp::Add, sn.a, x))?;
                let mut stops = vec![sn.a, sn.b];
                if c_id < before {
                    stops.push(c_id);
                }
                stops.sort_unstable();
                stops.dedup();
                match super::finish_with(r, cx, PassKind::Linear, n, e, before, &stops, kfin, true)?
                {
                    Step::Normal(f) => pre_declined = pre_declined.and(f),
                    done => return Ok(done),
                }
            } else {
                pre_declined = pre_declined.and(kfin.unchanged());
            }
        }
    }
    if matches!(op, OpCode::Add | OpCode::Sub) {
        if op == OpCode::Add
            && let Some(step) = super::bitwise::merge_complementary_arms(
                r,
                cx,
                PassKind::Linear,
                n,
                node.a,
                node.b,
            )?
        {
            match step {
                Step::Normal(f) => pre_declined = pre_declined.and(f),
                done => return Ok(done),
            }
        }
        // Carry/borrow-free constant addition/subtraction -> XOR folding across all widths:
        // - `(x ^ c1) ± c2 -> x ^ k` and `c2 - (x ^ c1) -> x ^ k` (also with `select` constants)
        //   via `add_const_bitwise_xor` (strictly eliminates the arithmetic node).
        // - `a ± 2^{w-1} -> a ^ 2^{w-1}` (MSB carry-free flip, unconditional across all widths).
        let pairs: [(u32, u32, bool); 2] = if op == OpCode::Add {
            [(node.a, node.b, false), (node.b, node.a, false)]
        } else {
            // `a - b` (`neg_lhs = false`) and `a - b` viewed as `const - rhs` (`neg_lhs = true`).
            [(node.a, node.b, false), (node.b, node.a, true)]
        };
        for (var_id, other_id, neg_var) in pairs {
            if cx.const_val(var_id).is_some() {
                continue;
            }
            let xn = cx.node(var_id);
            let xor_inner = if xn.op == OpCode::Xor {
                match (cx.const_val(xn.a), cx.const_val(xn.b)) {
                    (None, Some(k)) => Some((xn.a, k)),
                    (Some(k), None) => Some((xn.b, k)),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(c2_bv) = cx.const_val(other_id) {
                let w = cx.width_of(n);
                if let Some((x, c1)) = xor_inner {
                    let (kb_opt, kfin) = super::known(r, cx, var_id)?;
                    let kb = kb_opt.unwrap_or_else(|| crate::facts::KnownBits::unknown(w));
                    let flip_opt = if neg_var {
                        let kb_not = invert_known(&kb);
                        add_const_bitwise_xor(&kb_not, &c2_bv, true)
                    } else {
                        let add_c = if op == OpCode::Sub {
                            BitVec::un_unchecked(UnOp::Neg, &c2_bv)
                        } else {
                            c2_bv
                        };
                        add_const_bitwise_xor(&kb, &add_c, false)
                    };
                    if let Some(flip) = flip_opt {
                        let kv = if neg_var {
                            crate::facts::known::bv_xor(&crate::facts::known::bv_not(&c1), &flip)
                        } else {
                            crate::facts::known::bv_xor(&c1, &flip)
                        };
                        let before = cx.len() as u32;
                        let e = r.build(cx, |cx| build_xor_const(cx, x, &kv))?;
                        match super::finish_with(
                            r,
                            cx,
                            PassKind::Linear,
                            n,
                            e,
                            before,
                            &[x],
                            kfin,
                            true,
                        )? {
                            Step::Normal(f) => pre_declined = pre_declined.and(f),
                            done => return Ok(done),
                        }
                    } else {
                        pre_declined = pre_declined.and(kfin.unchanged());
                    }
                } else if !neg_var && c2_bv == BitVec::smin(w) {
                    let before = cx.len() as u32;
                    let e = r.build(cx, |cx| build_xor_const(cx, var_id, &c2_bv))?;
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Linear,
                        n,
                        e,
                        before,
                        &[var_id],
                        Fin::FINAL,
                        true,
                    )? {
                        Step::Normal(f) => pre_declined = pre_declined.and(f),
                        done => return Ok(done),
                    }
                }
            } else if let Some((x, c1)) = xor_inner
                && cx.node(other_id).op == OpCode::Select
            {
                let sn = cx.node(other_id);
                if let (Some(tv_bv), Some(fv_bv)) = (cx.const_val(sn.b), cx.const_val(sn.c)) {
                    let (kb_opt, kfin) = super::known(r, cx, var_id)?;
                    let kb =
                        kb_opt.unwrap_or_else(|| crate::facts::KnownBits::unknown(cx.width_of(n)));
                    let fold_arm = |v: &BitVec| -> Option<BitVec> {
                        if neg_var {
                            let kb_not = invert_known(&kb);
                            add_const_bitwise_xor(&kb_not, v, true).map(|flip| {
                                crate::facts::known::bv_xor(
                                    &crate::facts::known::bv_not(&c1),
                                    &flip,
                                )
                            })
                        } else {
                            let add_c = if op == OpCode::Sub {
                                BitVec::un_unchecked(UnOp::Neg, v)
                            } else {
                                *v
                            };
                            add_const_bitwise_xor(&kb, &add_c, false)
                                .map(|flip| crate::facts::known::bv_xor(&c1, &flip))
                        }
                    };
                    if let (Some(kt), Some(kf)) = (fold_arm(&tv_bv), fold_arm(&fv_bv)) {
                        let before = cx.len() as u32;
                        let e = r.build(cx, |cx| {
                            let ct = cx.mk_const(&kt)?;
                            let cf = cx.mk_const(&kf)?;
                            let sel = cx.c_select(sn.a, ct, cf)?;
                            cx.c_bin(BinOp::Xor, x, sel)
                        })?;
                        let mut stops = vec![x, sn.a];
                        stops.sort_unstable();
                        stops.dedup();
                        match super::finish_with(
                            r,
                            cx,
                            PassKind::Linear,
                            n,
                            e,
                            before,
                            &stops,
                            kfin,
                            true,
                        )? {
                            Step::Normal(f) => pre_declined = pre_declined.and(f),
                            done => return Ok(done),
                        }
                    } else {
                        pre_declined = pre_declined.and(kfin.unchanged());
                    }
                }
            }
        }
    }
    // `-((-x) * y) -> x * y` and `-(x * (-y)) -> x * y`.
    if op == OpCode::Neg {
        let inner = cx.node(node.a);
        if inner.op == OpCode::Mul {
            let pair = if cx.node(inner.a).op == OpCode::Neg {
                Some((cx.node(inner.a).a, inner.b))
            } else if cx.node(inner.b).op == OpCode::Neg {
                Some((inner.a, cx.node(inner.b).a))
            } else {
                None
            };
            if let Some((x, y)) = pair {
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| cx.c_bin(BinOp::Mul, x, y))?;
                match finish(r, cx, PassKind::Linear, n, e, before, &[x, y], Fin::FINAL)? {
                    Step::Normal(_) => {}
                    step => return Ok(step),
                }
            }
        }
    }
    // Fold constant-armed `select(c, K1, K2)` through `*` and `<<` with a constant `K3`
    // (preserving `select(c, off1, off2) + base` spellings for single-zero-arm adds).
    if matches!(op, OpCode::Mul | OpCode::Shl) {
        let (na, nb) = (cx.node(node.a), cx.node(node.b));
        let sel_const = if na.op == OpCode::Select
            && cx.is_const(na.b)
            && cx.is_const(na.c)
            && cx.is_const(node.b)
        {
            Some((na, node.b, false))
        } else if nb.op == OpCode::Select
            && cx.is_const(nb.b)
            && cx.is_const(nb.c)
            && cx.is_const(node.a)
        {
            Some((nb, node.a, true))
        } else {
            None
        };
        if let Some((sn, k, const_on_left)) = sel_const
            && let (Some(c1), Some(c0), Some(ck)) =
                (cx.const_val(sn.b), cx.const_val(sn.c), cx.const_val(k))
        {
            let bin = op.as_bin().unwrap_or(BinOp::Add);
            let eval = |arm: &BitVec| {
                if const_on_left {
                    BitVec::bin_unchecked(bin, &ck, arm)
                } else {
                    BitVec::bin_unchecked(bin, arm, &ck)
                }
            };
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let t = cx.mk_const(&eval(&c1))?;
                let f = cx.mk_const(&eval(&c0))?;
                cx.c_select(sn.a, t, f)
            })?;
            let stops = if sn.a < before && !cx.is_const(sn.a) {
                vec![sn.a]
            } else {
                Vec::new()
            };
            match super::finish_with(
                r,
                cx,
                PassKind::Linear,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                true,
            )? {
                Step::Normal(f) => pre_declined = pre_declined.and(f),
                step => return Ok(step),
            }
        }
    }
    let mut declined = match factor_sum(r, cx, n)? {
        Some(Step::Normal(f)) => pre_declined.and(f),
        Some(step) => return Ok(step),
        None => pre_declined,
    };
    // A case split on a condition mask the node reads, first (see `cases`).
    match super::cases::split(r, cx, n)? {
        Some(Step::Normal(f)) => declined = declined.and(f),
        Some(step) => return Ok(step),
        None => {}
    }
    if !linear_op(op) || op == OpCode::Const {
        return Ok(Step::Normal(declined));
    }
    // A product of values, its factors in order (see `sort_chain`).
    if op == OpCode::Mul {
        if node.width == 1 {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| cx.c_bin(BinOp::And, node.a, node.b))?;
            let mut stops = vec![node.a, node.b];
            stops.sort_unstable();
            stops.dedup();
            match super::finish_with(
                r,
                cx,
                PassKind::Linear,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                true,
            )? {
                Step::Normal(f) => declined = declined.and(f),
                step => return Ok(step),
            }
        }
        // 0/1 boolean idempotence (`b * b == b`, `(x * b) * b == x * b`, `b * (b ^ c) == b * (c ^ 1)`,
        // and `(c0 + c1 * b) * b == (c0 + c1) * b`) when `b` is known to be 0 or 1 (`zero_bits(b, ~1)`).
        if node.width <= 64 && node.width > 1 {
            let high_mask = (u64::MAX >> (64 - node.width)) & !1u64;
            for (b_id, other_id) in [(node.a, node.b), (node.b, node.a)] {
                if cx.const_val(b_id).is_some() {
                    continue;
                }
                let (kw, bfin) = super::known_words(r, cx, b_id)?;
                if kw.is_some_and(|[z, _]| (z & high_mask) == high_mask) {
                    if other_id == b_id {
                        let before = cx.len() as u32;
                        match finish(r, cx, PassKind::Linear, n, b_id, before, &[b_id], bfin)? {
                            Step::Normal(f) => declined = declined.and(f),
                            step => return Ok(step),
                        }
                    } else {
                        let on = cx.node(other_id);
                        if on.op == OpCode::Mul && (on.a == b_id || on.b == b_id) {
                            let before = cx.len() as u32;
                            match finish(
                                r,
                                cx,
                                PassKind::Linear,
                                n,
                                other_id,
                                before,
                                &[other_id],
                                bfin,
                            )? {
                                Step::Normal(f) => declined = declined.and(f),
                                step => return Ok(step),
                            }
                        }
                        if on.op == OpCode::Xor {
                            let xor_c = if on.a == b_id {
                                cx.const_val(on.b)
                            } else if on.b == b_id {
                                cx.const_val(on.a)
                            } else {
                                None
                            };
                            if let Some(c_bv) = xor_c {
                                let c_flip = BitVec::bin_unchecked(
                                    BinOp::Xor,
                                    &c_bv,
                                    &BitVec::one(c_bv.width()),
                                );
                                let before = cx.len() as u32;
                                let e = r.build(cx, |cx| {
                                    let ck = cx.mk_const(&c_flip)?;
                                    cx.c_bin(BinOp::Mul, b_id, ck)
                                })?;
                                match finish(r, cx, PassKind::Linear, n, e, before, &[b_id], bfin)?
                                {
                                    Step::Normal(f) => declined = declined.and(f),
                                    step => return Ok(step),
                                }
                            }
                        }
                        let fo = form_of(r, cx, other_id)?;
                        if fo.terms.len() == 1 && fo.terms[0].0 == b_id {
                            let c_sum =
                                BitVec::bin_unchecked(BinOp::Add, &fo.konst, &fo.terms[0].1);
                            let before = cx.len() as u32;
                            let e = r.build(cx, |cx| {
                                let ck = cx.mk_const(&c_sum)?;
                                cx.c_bin(BinOp::Mul, b_id, ck)
                            })?;
                            match finish(
                                r,
                                cx,
                                PassKind::Linear,
                                n,
                                e,
                                before,
                                &[b_id],
                                bfin.and(fo.fin),
                            )? {
                                Step::Normal(f) => declined = declined.and(f),
                                step => return Ok(step),
                            }
                        }
                    }
                } else {
                    declined = declined.and(bfin.unchanged());
                }
            }
        }
        if node.a == node.b && node.width >= 2 {
            let (base, k) = squaring_chain(cx, n);
            let valid_bits = if k == 1 { 2 } else { k.saturating_add(2) };
            if u32::from(node.width) <= valid_bits {
                let before = cx.len() as u32;
                let w_n = cx.width_of(n);
                let e = r.build(cx, |cx| {
                    let one = cx.mk_const(&BitVec::one(w_n))?;
                    cx.c_bin(BinOp::And, base, one)
                })?;
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Linear,
                    n,
                    e,
                    before,
                    &[base],
                    Fin::FINAL,
                    k >= 2,
                )? {
                    Step::Normal(f) => declined = declined.and(f),
                    step => return Ok(step),
                }
            }
        }
        match super::sort_chain(r, cx, PassKind::Linear, n)? {
            Step::Normal(f) => declined = declined.and(f),
            step => return Ok(step),
        }
    }
    let form = form_of(r, cx, n)?;
    // Single-term affine function of a constant-armed `select(c, c1, c0)`:
    // `coeff * select(c, c1, c0) + konst == select(c, coeff*c1 + konst, coeff*c0 + konst)`.
    // Handles `(select << s) + C`, `select * K + C`, `-select + C`, and `select + C` (preserving
    // `select(c, off, 0) + base` when `coeff == 1` and neither new arm simplifies to `0` or `-1`).
    if form.terms.len() == 1
        && let (sel_id, coeff) = form.terms[0]
        && cx.node(sel_id).op == OpCode::Select
    {
        let sn = cx.node(sel_id);
        if let (Some(c1), Some(c0)) = (cx.const_val(sn.b), cx.const_val(sn.c)) {
            let w = form.konst.width();
            let one = BitVec::one(w);
            let tv = BitVec::bin_unchecked(
                BinOp::Add,
                &BitVec::bin_unchecked(BinOp::Mul, &coeff, &c1),
                &form.konst,
            );
            let fv = BitVec::bin_unchecked(
                BinOp::Add,
                &BitVec::bin_unchecked(BinOp::Mul, &coeff, &c0),
                &form.konst,
            );
            let should_fold = tv == fv
                || coeff != one
                || tv.is_zero()
                || fv.is_zero()
                || tv.is_ones()
                || fv.is_ones();
            if should_fold {
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| {
                    if tv == fv {
                        cx.mk_const(&tv)
                    } else {
                        let t = cx.mk_const(&tv)?;
                        let f = cx.mk_const(&fv)?;
                        cx.c_select(sn.a, t, f)
                    }
                })?;
                let stops = if tv != fv && sn.a < before && !cx.is_const(sn.a) {
                    vec![sn.a]
                } else {
                    Vec::new()
                };
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Linear,
                    n,
                    e,
                    before,
                    &stops,
                    form.fin,
                    true,
                )? {
                    Step::Normal(f) => declined = declined.and(f),
                    step => return Ok(step),
                }
            }
        } else if !form.konst.is_zero() && coeff == BitVec::one(form.konst.width()) {
            // Nested `Select` constant absorption: when every leaf of a `Select` tree (depth <= 3)
            // is a constant or `x ± c`, push `+ form.konst` into all leaves if the DAG strictly
            // shrinks (e.g. `select(c1, select(c2, K, x + K), y + K) - K -> select(c1, select(c2, 0, x), y)`).
            enum SelectAddPlan {
                Const(BitVec),
                Add(u32, BitVec),
                SubFrom(BitVec, u32),
                Select {
                    cond: u32,
                    t: Box<SelectAddPlan>,
                    f: Box<SelectAddPlan>,
                },
            }
            struct PlanStats {
                any_arith: bool,
                any_zero_or_ones: bool,
            }
            fn plan_select_add(
                cx: &Context,
                id: u32,
                k: &BitVec,
                depth: u8,
                stats: &mut PlanStats,
            ) -> Option<SelectAddPlan> {
                if let Some(c) = cx.const_val(id) {
                    let v = BitVec::bin_unchecked(BinOp::Add, &c, k);
                    stats.any_zero_or_ones |= v.is_zero() || v.is_ones();
                    return Some(SelectAddPlan::Const(v));
                }
                let nd = cx.node(id);
                match nd.op {
                    OpCode::Select if depth > 0 => {
                        let t = plan_select_add(cx, nd.b, k, depth - 1, stats)?;
                        let f = plan_select_add(cx, nd.c, k, depth - 1, stats)?;
                        Some(SelectAddPlan::Select {
                            cond: nd.a,
                            t: Box::new(t),
                            f: Box::new(f),
                        })
                    }
                    OpCode::Add => {
                        let (x, c) = match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                            (None, Some(c)) => (nd.a, c),
                            (Some(c), None) => (nd.b, c),
                            _ => return None,
                        };
                        stats.any_arith = true;
                        Some(SelectAddPlan::Add(
                            x,
                            BitVec::bin_unchecked(BinOp::Add, &c, k),
                        ))
                    }
                    OpCode::Sub => match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                        (None, Some(c)) => {
                            stats.any_arith = true;
                            Some(SelectAddPlan::Add(
                                nd.a,
                                BitVec::bin_unchecked(BinOp::Sub, k, &c),
                            ))
                        }
                        (Some(c), None) => {
                            stats.any_arith = true;
                            Some(SelectAddPlan::SubFrom(
                                BitVec::bin_unchecked(BinOp::Add, &c, k),
                                nd.b,
                            ))
                        }
                        _ => None,
                    },
                    _ => None,
                }
            }
            fn build_select_add(
                r: &mut Runner<'_, '_>,
                cx: &mut Context,
                plan: &SelectAddPlan,
                before: u32,
                stops: &mut Vec<u32>,
            ) -> Result<u32, Stop> {
                let mut push_stop = |id: u32| {
                    if id < before && !cx.is_const(id) && !stops.contains(&id) {
                        stops.push(id);
                    }
                };
                match plan {
                    SelectAddPlan::Const(v) => r.build(cx, |cx| cx.mk_const(v)),
                    SelectAddPlan::Add(x, off) => {
                        push_stop(*x);
                        if off.is_zero() {
                            Ok(*x)
                        } else {
                            r.build(cx, |cx| {
                                let c = cx.mk_const(off)?;
                                cx.c_bin(BinOp::Add, *x, c)
                            })
                        }
                    }
                    SelectAddPlan::SubFrom(c, x) => {
                        push_stop(*x);
                        if c.is_zero() {
                            r.build(cx, |cx| cx.c_un(UnOp::Neg, *x))
                        } else {
                            r.build(cx, |cx| {
                                let k = cx.mk_const(c)?;
                                cx.c_bin(BinOp::Sub, k, *x)
                            })
                        }
                    }
                    SelectAddPlan::Select { cond, t, f } => {
                        push_stop(*cond);
                        let tv = build_select_add(r, cx, t, before, stops)?;
                        let fv = build_select_add(r, cx, f, before, stops)?;
                        r.build(cx, |cx| cx.c_select(*cond, tv, fv))
                    }
                }
            }
            let mut stats = PlanStats {
                any_arith: false,
                any_zero_or_ones: false,
            };
            if let Some(plan) = plan_select_add(cx, sel_id, &form.konst, 3, &mut stats)
                && (stats.any_arith || stats.any_zero_or_ones)
            {
                let before = cx.len() as u32;
                let mut stops = Vec::with_capacity(8);
                let e = build_select_add(r, cx, &plan, before, &mut stops)?;
                match finish(r, cx, PassKind::Linear, n, e, before, &stops, form.fin)? {
                    Step::Normal(f) => declined = declined.and(f),
                    step => return Ok(step),
                }
            }
        }
    }
    if matches!(op, OpCode::Add | OpCode::Sub)
        && form.terms.len() >= 2
        && let Some(step) = corrected_high_product(r, cx, n, &form)?
    {
        match step {
            Step::Normal(f) => declined = declined.and(f),
            step => return Ok(step),
        }
    }
    #[cfg(feature = "mba")]
    if matches!(op, OpCode::Add | OpCode::Sub)
        && let Some(value) = super::mba::truncated_constant(r, cx, &form.terms, &form.konst)?
    {
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| cx.mk_const(&value))?;
        match finish(r, cx, PassKind::Linear, n, e, before, &[], form.fin)? {
            Step::Normal(f) => declined = declined.and(f),
            step => return Ok(step),
        }
    }
    if matches!(op, OpCode::Add | OpCode::Sub)
        && (2..=16).contains(&form.terms.len())
        && form
            .terms
            .iter()
            .any(|&(t, ref c)| cx.node(t).op == OpCode::Mul || !c.bit(0).unwrap_or(true))
        && form.terms.iter().any(|&(t, _)| {
            let tn = cx.node(t);
            tn.op == OpCode::Mul
                || (matches!(tn.op, OpCode::Add | OpCode::Sub | OpCode::Shl)
                    && tn.children().any(|ch| cx.node(ch).op == OpCode::Mul))
        })
    {
        let before = cx.len() as u32;
        if let Some(e) = super::poly::fold_vanishing(r, cx, n, cx.wid(n))? {
            let stops: &[u32] = if cx.is_const(e) {
                &[]
            } else {
                core::slice::from_ref(&e)
            };
            match finish(r, cx, PassKind::Linear, n, e, before, stops, Fin::FINAL)? {
                Step::Normal(f) => declined = declined.and(f),
                step => return Ok(step),
            }
        } else {
            super::discard(r, cx, before);
        }
    }
    if matches!(op, OpCode::Add | OpCode::Sub)
        && (2..=SELECT_TERMS).contains(&form.terms.len())
        && cx.node(form.terms[0].0).op == OpCode::Select
    {
        let mut fuel = SELECT_WORK;
        let value = selected_constant(cx, &form.terms, form.konst, &mut fuel);
        r.meter
            .charge(Counter::PassWork, u64::from(1 + SELECT_WORK - fuel))?;
        if let Some(value) = value {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| cx.mk_const(&value))?;
            match finish(r, cx, PassKind::Linear, n, e, before, &[], form.fin)? {
                Step::Normal(f) => declined = declined.and(f),
                step => return Ok(step),
            }
        }
    }
    let last = if form.is_atom_of(n) {
        // A sum over the cap in which terms met is written out again, from its whole form.
        match r.linear.whole.met(n, |count| {
            r.linear.term_work.charge(&mut r.meter, count, MAX_TERMS)
        })? {
            Some(whole) => plain(r, cx, n, whole)?,
            None => Step::Normal(form.fin),
        }
    } else {
        // Bits of one value counted, first (see `bit_count`).
        match bit_count(r, cx, n, &form)? {
            Some(Step::Normal(f)) => declined = declined.and(f),
            Some(step) => return Ok(step),
            None => {}
        }
        // Multi-variable Hamming-weight (`popcnt`) valuation algebra & BLSR identity.
        match popcnt_algebra(r, cx, n, &form)? {
            Some(Step::Normal(f)) => declined = declined.and(f),
            Some(step) => return Ok(step),
            None => {}
        }
        // Telescoping N-ary `<u` carry trees (`Σ [S_{A∪B} <u S_B] == floor(Σ T_i / 2^W)`).
        match fuse_carry_trees(r, cx, n, &form)? {
            Some(Step::Normal(f)) => declined = declined.and(f),
            Some(step) => return Ok(step),
            None => {}
        }
        // Terms reading one condition, merged first (see `conditions`).
        match super::conditions::step(r, cx, n, &form)? {
            Ok(step) => step,
            Err(f) => {
                declined = declined.and(f);
                if let Some(step) = merge_sext_pairs(r, cx, n, &form)? {
                    match step {
                        Step::To(x, fin) => return Ok(Step::To(x, fin)),
                        Step::Normal(fin) => declined = declined.and(fin),
                    }
                }
                // Limbs of one word, joined (see `limbs`).
                match super::limbs::step(r, cx, n, &form)? {
                    Ok(s) => return Ok(s),
                    Err(f) => declined = declined.and(f),
                }
                // A slice of a sum plus a constant, the constant taken into the sum (see
                // `limbs`).
                match super::limbs::folded(r, cx, n, &form)? {
                    Ok(s) => return Ok(s),
                    Err(f) => declined = declined.and(f),
                }
                // Combine nearly-complementary constant-XOR pairs `k1 * (x ^ c1) + k2 * (x ^ c2)`
                // using `(x ^ c1) + (x ^ c2) == (c1 ^ c2) + (((x ^ c1) & ~(c1 ^ c2)) << 1)` when
                // `~(c1 ^ c2)` has at most 1 unknown bit in `x`.
                if let Some(step) = merge_xor_pairs(r, cx, n, &form)? {
                    match step {
                        Step::To(x, fin) => return Ok(Step::To(x, fin)),
                        Step::Normal(fin) => declined = declined.and(fin),
                    }
                }
                if let Some(step) = merge_not_masks(r, cx, n, &form)? {
                    match step {
                        Step::To(x, fin) => return Ok(Step::To(x, fin)),
                        Step::Normal(fin) => declined = declined.and(fin),
                    }
                }
                if let Some(step) = merge_complementary_products(r, cx, n, &form)? {
                    match step {
                        Step::To(x, fin) => return Ok(Step::To(x, fin)),
                        Step::Normal(fin) => declined = declined.and(fin),
                    }
                }
                if let Some(step) = undistribute_products(r, cx, n, &form)? {
                    match step {
                        Step::To(x, fin) => return Ok(Step::To(x, fin)),
                        Step::Normal(fin) => declined = declined.and(fin),
                    }
                }
                // A sum that spells an XOR or an OR with a constant (see `masked`).
                let before = cx.len() as u32;
                if let Some((f, leaves)) = masked(r, cx, &form)? {
                    let e = emit(r, cx, &f)?;
                    match finish(r, cx, PassKind::Linear, n, e, before, &leaves, f.fin)? {
                        Step::To(x, fin) => return Ok(Step::To(x, fin)),
                        Step::Normal(fin) => declined = declined.and(fin),
                    }
                }
                plain(r, cx, n, form)?
            }
        }
    };
    // Fallback when linear cancellation declined: `a - b -> a ^ b` when `b` is syntactically
    // a bitwise subset of `a` (zero borrows; `Xor` ranks strictly below `Sub` in the termination
    // order). Running after `plain` ensures disjoint `(a | b) - b` still cancels to `a` first.
    if matches!(last, Step::Normal(_))
        && op == OpCode::Sub
        && cx.node(node.b).op == OpCode::And
        && syntactic_bitwise_subset(cx, node.b, node.a)
    {
        let (a, b) = (node.a, node.b);
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| cx.c_bin(BinOp::Xor, a, b))?;
        match super::finish_with(
            r,
            cx,
            PassKind::Linear,
            n,
            e,
            before,
            &[a, b],
            Fin::FINAL,
            true,
        )? {
            Step::Normal(_) => {}
            step => return Ok(step),
        }
    }
    Ok(match last {
        Step::Normal(f) => Step::Normal(f.and(declined)),
        step => step,
    })
}

/// The fewest bits of one value [`bit_count`] writes as a population count.
const COUNTED_BITS: u32 = 3;

/// The term `t` as a count of bits of a value, at `t`'s width: the value and the bits (among
/// its low 128). One bit (`extract<i, 1>(y)` extended, `y & 1`, `(y >>u i) & 1`, the top bit
/// shifted down) or a population count of a field (`popcnt(y & m)`, extended or truncated);
/// a bit of a slice or of a zero extension is a bit of its operand.
fn counted(cx: &Context, t: u32) -> Option<(u32, u128)> {
    let n = cx.node(t);
    let w = u32::from(n.width);
    let shift = |i: u32| cx.const_val(i).and_then(|k| k.to_u64());
    let masked = |a: u32, b: u32| match (cx.const_val(a), cx.const_val(b)) {
        (None, Some(k)) => Some((a, k.to_u128()?)),
        (Some(k), None) => Some((b, k.to_u128()?)),
        _ => None,
    };
    // A count of the bits `m` of `y`, before `y` is traced to the value it reads.
    let bit = |i: u32| (i < 128).then(|| 1u128 << i);
    // (A truncation of a population count to one bit is that count, not a bit of a value.)
    let truncated_count = n.op == OpCode::Extract && n.b == 0 && cx.node(n.a).op == OpCode::Popcnt;
    let (mut y, mut m): (u32, u128) = match n.op {
        OpCode::Extract if w == 1 && !truncated_count => (n.a, bit(n.b)?),
        OpCode::Extract | OpCode::Zext | OpCode::Popcnt => {
            // A population count through a cast, or a bit extended.
            let inner = match n.op {
                OpCode::Popcnt => t,
                OpCode::Extract if n.b != 0 => return None,
                _ => n.a,
            };
            let e = cx.node(inner);
            match e.op {
                OpCode::Extract if e.width == 1 && n.op == OpCode::Zext => (e.a, bit(e.b)?),
                OpCode::Popcnt => {
                    if cx.wid(e.a) > 128 {
                        return None;
                    }
                    let f = cx.node(e.a);
                    let ones = u128::MAX >> (128 - u32::from(f.width));
                    match (f.op == OpCode::And).then(|| masked(f.a, f.b)).flatten() {
                        Some((v, k)) => (v, k & ones),
                        None => (e.a, ones),
                    }
                }
                _ => return None,
            }
        }
        OpCode::And => {
            let (v, k) = masked(n.a, n.b)?;
            if k != 1 {
                return None;
            }
            let s = cx.node(v);
            match (s.op == OpCode::LShr).then(|| shift(s.b)).flatten() {
                Some(k) if k < u64::from(w) => (s.a, bit(k as u32)?),
                _ => (v, 1),
            }
        }
        OpCode::LShr if w > 1 && shift(n.b) == Some(u64::from(w) - 1) => (n.a, bit(w - 1)?),
        _ => return None,
    };
    loop {
        let s = cx.node(y);
        match s.op {
            OpCode::Extract => {
                if s.b >= 128 || m.leading_zeros() < s.b {
                    return None;
                }
                m <<= s.b;
                y = s.a;
            }
            // The extension's high bits are zero: they count nothing.
            OpCode::Zext => {
                m &= u128::MAX >> (128 - u32::from(cx.wid(s.a)).min(128));
                y = s.a;
            }
            OpCode::LShr => {
                let Some(k) = shift(s.b) else { break };
                let wa = u64::from(cx.wid(s.a)).min(128);
                let top_plus_1 = u64::from(128 - m.leading_zeros());
                if k >= wa || top_plus_1 + k > wa {
                    return None;
                }
                m <<= k;
                y = s.a;
            }
            _ => break,
        }
    }
    (m != 0).then_some((y, m))
}

/// The sum `n` (whose form is `form`) with its terms that count bits of one value, with one
/// coefficient and no bit twice, written as one term: the population count of those bits
/// (`Σ c·bitᵢ(x)` is `c·popcnt(x & m)`, the bits a slice of `x` where they are one run). The
/// operand of a parity flag is spelled this way, a bit at a time, and its low bit is then a
/// sum of eight slices at one bit. Three bits or more, from two terms or more.
fn bit_count(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    if form.terms.len() < 2 {
        return Ok(None);
    }
    // Per term: the value and the bits, where it counts some.
    let bits: Vec<Option<(u32, u128)>> = form.terms.iter().map(|&(t, _)| counted(cx, t)).collect();
    // The value and coefficient most such terms share.
    let mut best: Option<(usize, u32, BitVec)> = None;
    for (j, b) in bits.iter().enumerate() {
        let Some((x, _)) = *b else { continue };
        let k = form.terms[j].1;
        let count = bits
            .iter()
            .zip(&form.terms)
            .filter(|(b, t)| b.is_some_and(|(y, _)| y == x) && t.1 == k)
            .count();
        if best.as_ref().is_none_or(|(c, ..)| count > *c) {
            best = Some((count, x, k));
        }
    }
    let Some((_, x, k)) = best else {
        return Ok(None);
    };
    // Its bits (a term with a bit already counted stays a term), and the other terms.
    let (mut set, mut merged) = (0u128, 0usize);
    let mut rest: Vec<(u32, BitVec)> = Vec::new();
    for (b, &term) in bits.iter().zip(&form.terms) {
        match *b {
            Some((y, m)) if y == x && term.1 == k && set & m == 0 => {
                set |= m;
                merged += 1;
            }
            _ => rest.push(term),
        }
    }
    if merged < 2 || set.count_ones() < COUNTED_BITS {
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, form.terms.len() as u64)?;
    let lo = set.trailing_zeros();
    let span = 128 - set.leading_zeros() - lo;
    let run = set >> lo == u128::MAX >> (128 - span);
    if span > 64 && !run {
        return Ok(None);
    }
    let w = form.konst.width();
    let before = cx.len() as u32;
    let count = r.build(cx, |cx| {
        let mut field = cx.c_extract(x, lo as u16, span as u16)?;
        if !run {
            let mask = cx.mk_const_u64(cx.wid(field), (set >> lo) as u64)?;
            field = cx.c_bin(BinOp::And, field, mask)?;
        }
        let p = cx.c_un(UnOp::Popcnt, field)?;
        match cx.wid(p).cmp(&w.bits()) {
            core::cmp::Ordering::Less => cx.c_zext(p, w.bits()),
            core::cmp::Ordering::Equal => Ok(p),
            core::cmp::Ordering::Greater => cx.c_extract(p, 0, w.bits()),
        }
    })?;
    rest.push((count, k));
    let mut f = Form::of(form.konst, &rest);
    f.fin = form.fin;
    let e = emit(r, cx, &f)?;
    let mut leaves: Vec<u32> = rest.iter().map(|t| t.0).filter(|&t| t != count).collect();
    leaves.push(x);
    leaves.sort_unstable();
    leaves.dedup();
    finish(r, cx, PassKind::Linear, n, e, before, &leaves, f.fin).map(Some)
}

const POP_ATOMS: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

fn popcnt_arg(cx: &Context, t: u32) -> Option<u32> {
    let n = cx.node(t);
    let inner = match n.op {
        OpCode::Popcnt => t,
        OpCode::Zext => n.a,
        OpCode::Extract if n.b == 0 => n.a,
        _ => return None,
    };
    let pn = cx.node(inner);
    (pn.op == OpCode::Popcnt).then_some(pn.a)
}

fn blsr_base(cx: &Context, g: u32) -> Option<u32> {
    let n = cx.node(g);
    if n.op != OpCode::And {
        return None;
    }
    let is_minus_one_of = |cand: u32, x: u32| -> bool {
        let cn = cx.node(cand);
        match cn.op {
            OpCode::Sub => {
                cn.a == x
                    && cx
                        .const_val(cn.b)
                        .is_some_and(|k| k == BitVec::one(k.width()))
            }
            OpCode::Add => {
                (cn.a == x && cx.const_val(cn.b).is_some_and(|k| k.is_ones()))
                    || (cn.b == x && cx.const_val(cn.a).is_some_and(|k| k.is_ones()))
            }
            _ => false,
        }
    };
    if is_minus_one_of(n.b, n.a) {
        Some(n.a)
    } else if is_minus_one_of(n.a, n.b) {
        Some(n.b)
    } else {
        None
    }
}

fn collect_pop_bitwise(
    cx: &Context,
    id: u32,
    depth: u8,
    atoms: &mut Vec<u32>,
    consts: &mut Vec<BitVec>,
) -> bool {
    if let Some(c) = cx.const_val(id) {
        if !c.is_zero() && !c.is_ones() && !consts.contains(&c) {
            if consts.len() >= 8 {
                return false;
            }
            consts.push(c);
        }
        return true;
    }
    let n = cx.node(id);
    if depth > 0 && matches!(n.op, OpCode::Not | OpCode::And | OpCode::Or | OpCode::Xor) {
        for ch in n.children() {
            if !collect_pop_bitwise(cx, ch, depth - 1, atoms, consts) {
                return false;
            }
        }
        return true;
    }
    if !atoms.contains(&id) {
        if atoms.len() >= 6 {
            return false;
        }
        atoms.push(id);
    }
    true
}

fn eval_pop_bitwise(
    cx: &Context,
    id: u32,
    depth: u8,
    atoms: &[u32],
    class_mask: &BitVec,
    all_rows: u64,
) -> u64 {
    if let Some(c) = cx.const_val(id) {
        return if crate::facts::known::bv_and(&c, class_mask).is_zero() {
            0
        } else {
            all_rows
        };
    }
    let n = cx.node(id);
    if depth > 0 {
        match n.op {
            OpCode::Not => {
                return (!eval_pop_bitwise(cx, n.a, depth - 1, atoms, class_mask, all_rows))
                    & all_rows;
            }
            OpCode::And => {
                return eval_pop_bitwise(cx, n.a, depth - 1, atoms, class_mask, all_rows)
                    & eval_pop_bitwise(cx, n.b, depth - 1, atoms, class_mask, all_rows);
            }
            OpCode::Or => {
                return eval_pop_bitwise(cx, n.a, depth - 1, atoms, class_mask, all_rows)
                    | eval_pop_bitwise(cx, n.b, depth - 1, atoms, class_mask, all_rows);
            }
            OpCode::Xor => {
                return eval_pop_bitwise(cx, n.a, depth - 1, atoms, class_mask, all_rows)
                    ^ eval_pop_bitwise(cx, n.b, depth - 1, atoms, class_mask, all_rows);
            }
            _ => {}
        }
    }
    let idx = atoms.iter().position(|&a| a == id).unwrap_or(0);
    POP_ATOMS[idx] & all_rows
}

fn synth_pop_bool(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    tt: u64,
    atoms: &[u32],
    all_rows: u64,
    used_atoms: &mut Vec<u32>,
) -> Result<Option<u32>, Stop> {
    let rows = 1usize << atoms.len();
    for (k, &a) in atoms.iter().enumerate() {
        let vk = POP_ATOMS[k] & all_rows;
        if tt == vk {
            used_atoms.push(a);
            return Ok(Some(a));
        }
        if tt == ((!vk) & all_rows) {
            used_atoms.push(a);
            return r.build(cx, |cx| cx.c_un(UnOp::Not, a)).map(Some);
        }
    }
    // Prune to active atoms (`<= 3` for `super::bitwise::emit`).
    let mut active: Vec<(usize, u32)> = Vec::new();
    for (k, &a) in atoms.iter().enumerate() {
        let bit = 1usize << k;
        if (0..rows).any(|i| ((tt >> i) & 1) != ((tt >> (i ^ bit)) & 1)) {
            active.push((k, a));
        }
    }
    if active.is_empty() || active.len() > 3 {
        return Ok(None);
    }
    let mut tt8 = 0u8;
    for i in 0..8usize {
        let mut row = 0usize;
        for (pos, &(orig_k, _)) in active.iter().enumerate() {
            if ((i >> pos) & 1) != 0 {
                row |= 1usize << orig_k;
            }
        }
        if ((tt >> row) & 1) != 0 {
            tt8 |= 1u8 << i;
        }
    }
    let mut sub_atoms: Vec<u32> = active.into_iter().map(|(_, a)| a).collect();
    // Sort `sub_atoms` cleanly; remap `tt8` if order changes isn't needed since `bitwise::emit`
    // takes `atoms` in variable order (`0..sub_atoms.len()`).
    used_atoms.extend_from_slice(&sub_atoms);
    let e = super::bitwise::emit(r, cx, tt8, &sub_atoms)?;
    sub_atoms.clear();
    Ok(Some(e))
}

/// Multi-variable Hamming-weight (`popcnt`) valuation linear algebra (`1..=512` bits) and
/// `BLSR` (`popcnt(x) - popcnt(x & (x - 1)) == zext(x != 0)`) reduction.
fn popcnt_algebra(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    if form.terms.len() < 2 || form.terms.len() > 24 {
        return Ok(None);
    }
    let w = form.konst.width();
    let args: Vec<Option<u32>> = form.terms.iter().map(|&(t, _)| popcnt_arg(cx, t)).collect();
    if args.iter().flatten().count() < 2 {
        return Ok(None);
    }

    // 1. `BLSR` pairing: `popcnt(x & (x - 1)) == popcnt(x) - [x != 0]`.
    for (i, &ga) in args.iter().enumerate() {
        let Some(g_blsr) = ga else { continue };
        let Some(x) = blsr_base(cx, g_blsr) else {
            continue;
        };
        let Some(j) = args
            .iter()
            .enumerate()
            .position(|(idx, &gb)| idx != i && gb == Some(x))
        else {
            continue;
        };
        r.meter.charge(Counter::PassWork, 8)?;
        let (t_x, k_x) = form.terms[j];
        let k_blsr = form.terms[i].1;
        let k_sum = BitVec::bin_unchecked(BinOp::Add, &k_x, &k_blsr);
        let neg_k_blsr = BitVec::un_unchecked(UnOp::Neg, &k_blsr);
        let before = cx.len() as u32;
        let nz_cast = r.build(cx, |cx| {
            let xw = cx.width_of(x);
            let z = cx.mk_const(&BitVec::zero(xw))?;
            let ne = cx.c_cmp(crate::CmpOp::Ne, x, z)?;
            if w.bits() == 1 {
                Ok(ne)
            } else {
                cx.c_zext(ne, w.bits())
            }
        })?;
        let mut new_terms: Vec<(u32, BitVec)> = Vec::with_capacity(form.terms.len());
        let mut leaves: Vec<u32> = vec![x];
        for (idx, &(t, ref k)) in form.terms.iter().enumerate() {
            if idx == i {
                continue;
            }
            if idx == j {
                if !k_sum.is_zero() {
                    new_terms.push((t_x, k_sum));
                    leaves.push(t_x);
                }
            } else {
                new_terms.push((t, *k));
                leaves.push(t);
            }
        }
        new_terms.push((nz_cast, neg_k_blsr));
        let mut f = Form::of(form.konst, &new_terms);
        f.fin = form.fin;
        let e = emit(r, cx, &f)?;
        leaves.sort_unstable();
        leaves.dedup();
        return finish(r, cx, PassKind::Linear, n, e, before, &leaves, f.fin).map(Some);
    }

    // 2. Boolean valuation truth-table reduction over equal-width `popcnt` arguments (`1..=512`).
    let mut best_uw: Option<(usize, u16)> = None;
    for g in args.iter().flatten() {
        let uw = cx.wid(*g);
        let cnt = args
            .iter()
            .flatten()
            .filter(|&&g2| cx.wid(g2) == uw)
            .count();
        if cnt >= 2 && best_uw.is_none_or(|(bc, _)| cnt > bc) {
            best_uw = Some((cnt, uw));
        }
    }
    let Some((_, uw)) = best_uw else {
        return Ok(None);
    };
    let uw_width = crate::Width::new(uw).map_err(|e| Stop::Error(e.into()))?;
    let mut group_indices: Vec<usize> = Vec::new();
    let mut group_gs: Vec<u32> = Vec::new();
    let mut atoms: Vec<u32> = Vec::new();
    let mut consts: Vec<BitVec> = Vec::new();
    for (idx, &ga) in args.iter().enumerate() {
        let Some(g) = ga.filter(|&g| cx.wid(g) == uw) else {
            continue;
        };
        if group_indices.len() >= 16 {
            break;
        }
        let mut cand_atoms = atoms.clone();
        let mut cand_consts = consts.clone();
        if collect_pop_bitwise(cx, g, 12, &mut cand_atoms, &mut cand_consts) {
            atoms = cand_atoms;
            consts = cand_consts;
            group_indices.push(idx);
            group_gs.push(g);
        }
    }
    if group_indices.len() < 2 {
        return Ok(None);
    }
    atoms.sort_by(|&a, &b| cx.order(a, b));

    // Partition `BitVec::ones(uw_width)` by `consts` into at most 16 Venn bit-classes.
    let mut classes: Vec<BitVec> = vec![BitVec::ones(uw_width)];
    for c in &consts {
        let nc = crate::facts::known::bv_not(c);
        let mut next = Vec::with_capacity(classes.len() * 2);
        for cm in classes {
            let a = crate::facts::known::bv_and(&cm, c);
            if !a.is_zero() {
                next.push(a);
            }
            let b = crate::facts::known::bv_and(&cm, &nc);
            if !b.is_zero() {
                next.push(b);
            }
        }
        if next.len() > 16 {
            return Ok(None);
        }
        classes = next;
    }
    if classes.is_empty() {
        return Ok(None);
    }

    let rows = 1usize << atoms.len();
    let all_rows = if rows == 64 {
        u64::MAX
    } else {
        (1u64 << rows) - 1
    };
    r.meter.charge(
        Counter::PassWork,
        (classes.len() * group_gs.len() * rows.max(4) / 4 + 4) as u64,
    )?;

    let mut g_tables: Vec<Vec<u64>> = vec![Vec::with_capacity(group_gs.len()); classes.len()];
    let mut sigs: Vec<Vec<BitVec>> = Vec::with_capacity(classes.len());
    let mut all_const = true;
    let mut first_nonconst: Option<usize> = None;

    for (q, cm) in classes.iter().enumerate() {
        let mut row_vals = vec![BitVec::zero(w); rows];
        for (r_idx, &g) in group_gs.iter().enumerate() {
            let tt = eval_pop_bitwise(cx, g, 12, &atoms, cm, all_rows);
            g_tables[q].push(tt);
            let coeff = &form.terms[group_indices[r_idx]].1;
            let mut active = tt;
            while active != 0 {
                let a = active.trailing_zeros() as usize;
                row_vals[a] = BitVec::bin_unchecked(BinOp::Add, &row_vals[a], coeff);
                active &= active - 1;
            }
        }
        if row_vals[1..].iter().any(|v| *v != row_vals[0]) {
            all_const = false;
            if first_nonconst.is_none() {
                first_nonconst = Some(q);
            }
        }
        sigs.push(row_vals);
    }

    // Case 1: Every class is constant across all Boolean assignments -> fold entire group to a constant!
    if all_const {
        let mut c_add = form.konst;
        for (q, cm) in classes.iter().enumerate() {
            let card = BitVec::wrapping_from_u64(w, u64::from(crate::facts::known::count_ones(cm)));
            let prod = BitVec::bin_unchecked(BinOp::Mul, &card, &sigs[q][0]);
            c_add = BitVec::bin_unchecked(BinOp::Add, &c_add, &prod);
        }
        let mut rest: Vec<(u32, BitVec)> = Vec::new();
        let mut leaves: Vec<u32> = Vec::new();
        for (idx, &(t, ref k)) in form.terms.iter().enumerate() {
            if !group_indices.contains(&idx) {
                rest.push((t, *k));
                leaves.push(t);
            }
        }
        let before = cx.len() as u32;
        let mut f = Form::of(c_add, &rest);
        f.fin = form.fin;
        let e = emit(r, cx, &f)?;
        leaves.sort_unstable();
        leaves.dedup();
        return finish(r, cx, PassKind::Linear, n, e, before, &leaves, f.fin).map(Some);
    }

    // Case 2: Check if all non-constant classes are 2-valued with a uniform step `d` so the
    // group of >= 2 popcnts collapses to `C_total + d * popcnt(h)`.
    let q0 = first_nonconst.unwrap();
    let v0 = sigs[q0][0];
    let Some(&v1) = sigs[q0][1..].iter().find(|&&v| v != v0) else {
        return Ok(None);
    };
    if sigs[q0].iter().any(|&v| v != v0 && v != v1) {
        return Ok(None);
    }
    let d_pos = BitVec::bin_unchecked(BinOp::Sub, &v1, &v0);
    let d_neg = BitVec::un_unchecked(UnOp::Neg, &d_pos);
    let mag = |v: &BitVec| {
        let nv = BitVec::un_unchecked(UnOp::Neg, v);
        if BitVec::cmp_unchecked(crate::CmpOp::Ult, &nv, v) {
            nv
        } else {
            *v
        }
    };
    let candidates = if d_pos == d_neg {
        vec![d_pos]
    } else if BitVec::cmp_unchecked(crate::CmpOp::Ule, &mag(&d_pos), &mag(&d_neg)) {
        vec![d_pos, d_neg]
    } else {
        vec![d_neg, d_pos]
    };

    for d in candidates {
        let mut class_tt: Vec<Option<u64>> = Vec::with_capacity(classes.len());
        let mut class_base: Vec<BitVec> = Vec::with_capacity(classes.len());
        let mut ok = true;
        for sig_q in &sigs {
            let s0 = sig_q[0];
            if sig_q[1..].iter().all(|&v| v == s0) {
                class_tt.push(None);
                class_base.push(s0);
                continue;
            }
            let base_opt = if sig_q
                .iter()
                .all(|&v| v == s0 || v == BitVec::bin_unchecked(BinOp::Add, &s0, &d))
            {
                Some(s0)
            } else {
                let b_alt = BitVec::bin_unchecked(BinOp::Sub, &s0, &d);
                sig_q
                    .iter()
                    .all(|&v| v == b_alt || v == s0)
                    .then_some(b_alt)
            };
            let Some(base) = base_opt else {
                ok = false;
                break;
            };
            let mut tt = 0u64;
            for (a, &v) in sig_q.iter().enumerate() {
                if v != base {
                    tt |= 1u64 << a;
                }
            }
            class_tt.push(Some(tt));
            class_base.push(base);
        }
        if !ok {
            continue;
        }

        let before = cx.len() as u32;
        let mut used_stops: Vec<u32> = Vec::new();
        let mut c_add = form.konst;

        // First check if an existing `g_r` already matches `class_tt` on every non-constant
        // class and is `0` or `all_rows` on every constant class!
        let reused = (0..group_gs.len()).find(|&r_idx| {
            (0..classes.len()).all(|q| match class_tt[q] {
                Some(tt) => g_tables[q][r_idx] == tt,
                None => g_tables[q][r_idx] == 0 || g_tables[q][r_idx] == all_rows,
            })
        });

        let h_opt = if let Some(r_idx) = reused {
            for (q, cm) in classes.iter().enumerate() {
                let mut base = class_base[q];
                if class_tt[q].is_none() && g_tables[q][r_idx] == all_rows {
                    base = BitVec::bin_unchecked(BinOp::Sub, &base, &d);
                }
                let card =
                    BitVec::wrapping_from_u64(w, u64::from(crate::facts::known::count_ones(cm)));
                let prod = BitVec::bin_unchecked(BinOp::Mul, &card, &base);
                c_add = BitVec::bin_unchecked(BinOp::Add, &c_add, &prod);
            }
            let g_keep = group_gs[r_idx];
            used_stops.push(g_keep);
            Some(g_keep)
        } else {
            // Check if all non-constant classes share a single `tt_main`.
            let tt_main = class_tt.iter().flatten().copied().next().unwrap();
            if class_tt.iter().flatten().all(|&tt| tt == tt_main) {
                for (q, cm) in classes.iter().enumerate() {
                    let card = BitVec::wrapping_from_u64(
                        w,
                        u64::from(crate::facts::known::count_ones(cm)),
                    );
                    let prod = BitVec::bin_unchecked(BinOp::Mul, &card, &class_base[q]);
                    c_add = BitVec::bin_unchecked(BinOp::Add, &c_add, &prod);
                }
                if let Some(base_h) =
                    synth_pop_bool(r, cx, tt_main, &atoms, all_rows, &mut used_stops)?
                {
                    let has_const_class = class_tt.iter().any(Option::is_none);
                    if !has_const_class {
                        Some(base_h)
                    } else {
                        let mut m_main = BitVec::zero(uw_width);
                        for (q, cm) in classes.iter().enumerate() {
                            if class_tt[q].is_some() {
                                m_main = crate::facts::known::bv_or(&m_main, cm);
                            }
                        }
                        let masked_h = r.build(cx, |cx| {
                            let mc = cx.mk_const(&m_main)?;
                            cx.c_bin(BinOp::And, base_h, mc)
                        })?;
                        Some(masked_h)
                    }
                } else {
                    None
                }
            } else {
                None
            }
        };

        let Some(h) = h_opt else {
            super::discard(r, cx, before);
            continue;
        };

        let pop_h = r.build(cx, |cx| {
            let p = cx.c_un(UnOp::Popcnt, h)?;
            match cx.wid(p).cmp(&w.bits()) {
                core::cmp::Ordering::Less => cx.c_zext(p, w.bits()),
                core::cmp::Ordering::Equal => Ok(p),
                core::cmp::Ordering::Greater => cx.c_extract(p, 0, w.bits()),
            }
        })?;
        let mut rest: Vec<(u32, BitVec)> = Vec::new();
        let mut leaves: Vec<u32> = used_stops;
        for (idx, &(t, ref k)) in form.terms.iter().enumerate() {
            if !group_indices.contains(&idx) {
                rest.push((t, *k));
                leaves.push(t);
            }
        }
        rest.push((pop_h, d));
        let mut f = Form::of(c_add, &rest);
        f.fin = form.fin;
        let e = emit(r, cx, &f)?;
        leaves.sort_unstable();
        leaves.dedup();
        match finish(r, cx, PassKind::Linear, n, e, before, &leaves, f.fin)? {
            Step::Normal(_) => {
                super::discard(r, cx, before);
            }
            step => return Ok(Some(step)),
        }
    }
    Ok(None)
}

/// Combine `k1 * (x ^ c1) + k2 * (x ^ c2)` in `form` when `~(c1 ^ c2)` has at most 1 unknown
/// bit in `x`, eliminating at least one constant-XOR atom (both when `k1 == k2`).
fn merge_xor_pairs(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    let w = form.konst.width();
    if w.bits() == 0 || w.bits() > 64 || form.terms.len() < 2 || form.terms.len() > 16 {
        return Ok(None);
    }
    let mask = u64::MAX >> (64 - w.bits());
    let xor_or_base = |cx: &Context, id: u32| -> (u32, u64, bool) {
        let xn = cx.node(id);
        if xn.op == OpCode::Xor {
            match (cx.const_val(xn.a), cx.const_val(xn.b)) {
                (None, Some(k)) if let Some(c) = k.to_u64() => return (xn.a, c & mask, true),
                (Some(k), None) if let Some(c) = k.to_u64() => return (xn.b, c & mask, true),
                _ => {}
            }
        }
        (id, 0, false)
    };
    let mut declined = Fin::FINAL;
    for i in 0..form.terms.len() {
        let (x, c1, is_x1) = xor_or_base(cx, form.terms[i].0);
        for j in (i + 1)..form.terms.len() {
            let (x2, c2, is_x2) = xor_or_base(cx, form.terms[j].0);
            if (!is_x1 && !is_x2) || x != x2 || c1 == c2 {
                continue;
            }
            let diff = (c1 ^ c2) & mask;
            let same = (!diff) & mask;
            let (kw_opt, xfin) = super::known_words(r, cx, x)?;
            let (kz, ko) = kw_opt.map_or((0, 0), |[z, o]| (z & mask, o & mask));
            let known_mask = kz | ko;
            let rem_same = same & !known_mask;
            if rem_same.count_ones() > 1 {
                declined = declined.and(xfin.unchanged());
                continue;
            }
            let (t1, k1) = form.terms[i];
            let (t2, k2) = form.terms[j];
            // `(x ^ c1) + (x ^ c2)` = `pair_const + pair_var_coef * (x & rem_same)`.
            let known_same_ones = (ko ^ c1) & same & known_mask;
            let mut pair_const_u64 = diff.wrapping_add(known_same_ones.wrapping_shl(1)) & mask;
            let mut bit_coef_i64 = 0i64;
            if rem_same != 0 {
                if (c1 & rem_same) == 0 {
                    bit_coef_i64 = 2;
                } else {
                    pair_const_u64 = pair_const_u64.wrapping_add(rem_same.wrapping_shl(1)) & mask;
                    bit_coef_i64 = -2;
                }
            }
            let before = cx.len() as u32;
            // Choose which of `(t1, k1)` / `(t2, k2)` to eliminate (`elim` has coeff `ke`, `keep` has `kk - ke`);
            // always prefer keeping a bare `x` over `x ^ c`.
            let both_gone = k1 == k2;
            let (ke, kk_rem, keep_id) = if both_gone {
                (k1, BitVec::zero(w), t2)
            } else if !is_x1 {
                (k2, BitVec::bin_unchecked(BinOp::Sub, &k1, &k2), t1)
            } else if !is_x2 {
                (k1, BitVec::bin_unchecked(BinOp::Sub, &k2, &k1), t2)
            } else {
                super::refresh_uses(r, cx)?;
                let u1 = r.life.live.uses(t1).unwrap_or(1);
                let u2 = r.life.live.uses(t2).unwrap_or(1);
                if u1 <= u2 {
                    (k1, BitVec::bin_unchecked(BinOp::Sub, &k2, &k1), t2)
                } else {
                    (k2, BitVec::bin_unchecked(BinOp::Sub, &k1, &k2), t1)
                }
            };
            let pair_const_bv = BitVec::wrapping_from_u64(w, pair_const_u64);
            let add_konst = BitVec::bin_unchecked(BinOp::Mul, &ke, &pair_const_bv);
            let mut new_konst = BitVec::bin_unchecked(BinOp::Add, &form.konst, &add_konst);
            let mut new_terms: Vec<(u32, BitVec)> = form
                .terms
                .iter()
                .enumerate()
                .filter_map(|(idx, &tk)| (idx != i && idx != j).then_some(tk))
                .collect();
            if !kk_rem.is_zero() {
                new_terms.push((keep_id, kk_rem));
            }
            let mut used_x = false;
            if rem_same != 0 && bit_coef_i64 != 0 {
                let bit_node = r.build(cx, |cx| {
                    let mc = cx.mk_const_u64(w.bits(), rem_same)?;
                    cx.c_bin(BinOp::And, x, mc)
                })?;
                let two = BitVec::wrapping_from_u64(w, 2);
                let scale = if bit_coef_i64 > 0 {
                    BitVec::bin_unchecked(BinOp::Mul, &ke, &two)
                } else {
                    BitVec::un_unchecked(UnOp::Neg, &BitVec::bin_unchecked(BinOp::Mul, &ke, &two))
                };
                if !scale.is_zero() {
                    if let Some(c_bit) = cx.const_val(bit_node) {
                        new_konst = BitVec::bin_unchecked(
                            BinOp::Add,
                            &new_konst,
                            &BitVec::bin_unchecked(BinOp::Mul, &c_bit, &scale),
                        );
                    } else if let Some(slot) = new_terms.iter_mut().find(|(id, _)| *id == bit_node)
                    {
                        slot.1 = BitVec::bin_unchecked(BinOp::Add, &slot.1, &scale);
                        used_x = true;
                    } else {
                        new_terms.push((bit_node, scale));
                        used_x = true;
                    }
                }
            }
            new_terms.retain(|(_, k)| !k.is_zero());
            let mut f = Form::of(new_konst, &new_terms);
            f.fin = form.fin.and(xfin);
            let e = emit(r, cx, &f)?;
            let mut stops: Vec<u32> = form
                .terms
                .iter()
                .enumerate()
                .filter_map(|(idx, &(id, _))| (idx != i && idx != j).then_some(id))
                .collect();
            if used_x {
                stops.push(x);
            }
            if !both_gone {
                stops.push(keep_id);
            }
            stops.sort_unstable();
            stops.dedup();
            match super::finish_with(
                r,
                cx,
                PassKind::Linear,
                n,
                e,
                before,
                &stops,
                f.fin,
                both_gone || !is_x1 || !is_x2,
            )? {
                Step::Normal(df) => declined = declined.and(df),
                done => return Ok(Some(done)),
            }
        }
    }
    Ok((declined != Fin::FINAL).then_some(Step::Normal(declined)))
}

/// Rewrite `k * (~x & M)` terms in `form` as `k * M - k * (x & M)` when `form` already carries a
/// constant offset or `x & M`, eliminating `~x` and unifying `K + (~x & M)` with `(K + M) - (x & M)`.
fn merge_not_masks(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    if form.terms.len() < 2 || form.terms.len() > 16 {
        return Ok(None);
    }
    let not_mask_of = |cx: &Context, id: u32| -> Option<(u32, u32, BitVec)> {
        let an = cx.node(id);
        if an.op != OpCode::And {
            return None;
        }
        let (not_id, m_id, m_bv) = match (cx.const_val(an.a), cx.const_val(an.b)) {
            (None, Some(m)) if !m.is_zero() && !m.is_ones() => (an.a, an.b, m),
            (Some(m), None) if !m.is_zero() && !m.is_ones() => (an.b, an.a, m),
            _ => return None,
        };
        let nn = cx.node(not_id);
        (nn.op == OpCode::Not).then_some((nn.a, m_id, m_bv))
    };
    let mut found: Vec<(usize, u32, u32, BitVec)> = Vec::new();
    for (idx, &(tid, _)) in form.terms.iter().enumerate() {
        if let Some((x, m_id, m_bv)) = not_mask_of(cx, tid) {
            let w_bits = form.konst.width().bits();
            let pos_exists = cx
                .find(&Node::new(OpCode::And, w_bits, x, m_id, 0))
                .or_else(|| cx.find(&Node::new(OpCode::And, w_bits, m_id, x, 0)))
                .is_some_and(|pid| form.terms.binary_search_by_key(&pid, |t| t.0).is_ok());
            if !form.konst.is_zero() || pos_exists {
                found.push((idx, x, m_id, m_bv));
            }
        }
    }
    if found.is_empty() {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let mut new_konst = form.konst;
    let mut new_terms: Vec<(u32, BitVec)> = Vec::with_capacity(form.terms.len());
    let mut stops: Vec<u32> = Vec::new();
    for (idx, &(tid, k)) in form.terms.iter().enumerate() {
        if let Some(&(_, x, m_id, ref m_bv)) = found.iter().find(|&&(i, ..)| i == idx) {
            let add_k = BitVec::bin_unchecked(BinOp::Mul, &k, m_bv);
            new_konst = BitVec::bin_unchecked(BinOp::Add, &new_konst, &add_k);
            let pos_and = r.build(cx, |cx| cx.c_bin(BinOp::And, x, m_id))?;
            let neg_k = BitVec::un_unchecked(UnOp::Neg, &k);
            new_terms.push((pos_and, neg_k));
            stops.push(x);
            stops.push(m_id);
        } else {
            new_terms.push((tid, k));
            stops.push(tid);
        }
    }
    let mut f = Form::of(new_konst, &new_terms);
    f.fin = form.fin;
    let e = emit(r, cx, &f)?;
    stops.sort_unstable();
    stops.dedup();
    finish(r, cx, PassKind::Linear, n, e, before, &stops, f.fin).map(Some)
}

/// Folds `c·(F·x) + c·(F·~x) -> -c·F` across multi-term linear forms, even when the products
/// have multiple factors or other live uses in the DAG.
fn merge_complementary_products(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    if form.terms.len() < 2 {
        return Ok(None);
    }
    let mul_count = form
        .terms
        .iter()
        .filter(|&&(t, _)| cx.node(t).op == OpCode::Mul)
        .take(2)
        .count();
    if mul_count < 2 {
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, form.terms.len() as u64)?;
    let decomposed: Vec<Option<(BitVec, Vec<u32>)>> = form
        .terms
        .iter()
        .map(|&(tid, ref k)| {
            if cx.node(tid).op != OpCode::Mul {
                return None;
            }
            let (sc, factors) = scaled_factors(cx, tid)?;
            (factors.len() >= 2).then(|| (BitVec::bin_unchecked(BinOp::Mul, k, &sc), factors))
        })
        .collect();

    let diff_complement = |fa: &[u32], fb: &[u32]| -> Option<Vec<u32>> {
        if fa.len() != fb.len() {
            return None;
        }
        let mut common = Vec::with_capacity(fa.len() - 1);
        let mut only_a: Option<u32> = None;
        let mut only_b: Option<u32> = None;
        let (mut i, mut j) = (0usize, 0usize);
        while i < fa.len() || j < fb.len() {
            match (fa.get(i), fb.get(j)) {
                (Some(&a), Some(&b)) if a == b => {
                    common.push(a);
                    i += 1;
                    j += 1;
                }
                (Some(&a), Some(&b)) if a < b => {
                    if only_a.replace(a).is_some() {
                        return None;
                    }
                    i += 1;
                }
                (Some(&a), None) => {
                    if only_a.replace(a).is_some() {
                        return None;
                    }
                    i += 1;
                }
                (_, Some(&b)) => {
                    if only_b.replace(b).is_some() {
                        return None;
                    }
                    j += 1;
                }
                (None, None) => break,
            }
        }
        let (a, b) = only_a.zip(only_b)?;
        cx.are_bitwise_complements(a, b).then_some(common)
    };

    let mut used = vec![false; form.terms.len()];
    let mut pairs: Vec<(usize, usize, BitVec, Vec<u32>)> = Vec::new();
    for i in 0..form.terms.len() {
        if used[i] {
            continue;
        }
        let Some((ref eff_i, ref fi)) = decomposed[i] else {
            continue;
        };
        if eff_i.is_zero() {
            continue;
        }
        for j in (i + 1)..form.terms.len() {
            if used[j] {
                continue;
            }
            let Some((ref eff_j, ref fj)) = decomposed[j] else {
                continue;
            };
            if eff_i != eff_j {
                continue;
            }
            if let Some(common) = diff_complement(fi, fj) {
                used[i] = true;
                used[j] = true;
                pairs.push((i, j, *eff_i, common));
                break;
            }
        }
    }
    if pairs.is_empty() {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let mut new_konst = form.konst;
    let mut new_terms: Vec<(u32, BitVec)> = Vec::with_capacity(form.terms.len() - pairs.len());
    let mut stops: Vec<u32> = Vec::new();
    for (idx, &(tid, ref k)) in form.terms.iter().enumerate() {
        if !used[idx] {
            new_terms.push((tid, *k));
            stops.push(tid);
        }
    }
    for (i, j, eff, common) in pairs {
        if let Some((_, ref fi)) = decomposed[i] {
            stops.extend_from_slice(fi);
        }
        if let Some((_, ref fj)) = decomposed[j] {
            stops.extend_from_slice(fj);
        }
        let neg_eff = BitVec::un_unchecked(UnOp::Neg, &eff);
        if let Some((&first, rest)) = common.split_first() {
            let mut prod = first;
            for &f in rest {
                prod = r.build(cx, |cx| cx.c_bin(BinOp::Mul, prod, f))?;
            }
            new_terms.push((prod, neg_eff));
        } else {
            new_konst = BitVec::bin_unchecked(BinOp::Add, &new_konst, &neg_eff);
        }
    }
    let mut f = merge(cx, Form::of(new_konst, &new_terms));
    f.fin = form.fin;
    let e = emit(r, cx, &f)?;
    stops.sort_unstable();
    stops.dedup();
    finish(r, cx, PassKind::Linear, n, e, before, &stops, f.fin).map(Some)
}

/// Recombines distributed terms `Σ_m (c·scale_A·k_m)·(P·Q·t_m) + (c·scale_A·k_0)·(P·Q)` back
/// into `c·(A·Q)` whenever `A = scale_A · (k_0 + Σ_m k_m·t_m) · P` is already a node in `n`'s
/// cone (for instance when an affine product atom `A` used inside bitwise gates was multiplied
/// out in the surrounding arithmetic sum).
fn undistribute_products(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    if form.terms.len() < 2 {
        return Ok(None);
    }
    if form
        .terms
        .iter()
        .filter(|&&(t, _)| cx.node(t).op == OpCode::Mul)
        .take(2)
        .count()
        < 2
    {
        return Ok(None);
    }
    let w = form.konst.width();
    // Collect existing `Mul` nodes `A` in `n`'s bounded cone that have exactly one `Add`/`Sub`
    // factor alongside one or more other factors `P`.
    let mut cands: Vec<(u32, BitVec, u32, Vec<u32>)> = Vec::new();
    {
        let mut seen = crate::hash::IdMap::<u32, ()>::default();
        let mut stack: Vec<u32> = cx.node(n).children().collect();
        while let Some(i) = stack.pop() {
            if seen.insert(i, ()).is_some() {
                continue;
            }
            if seen.len() > 384 {
                break;
            }
            let nd = cx.node(i);
            if nd.op == OpCode::Mul
                && cx.width_of(i) == w
                && let Some((sc_a, fa)) = scaled_factors(cx, i)
                && fa.len() >= 2
                && sc_a.bit(0) == Some(true)
            {
                let mut sum_idx: Option<usize> = None;
                let mut multi_sum = false;
                for (pos, &f) in fa.iter().enumerate() {
                    if matches!(cx.node(f).op, OpCode::Add | OpCode::Sub)
                        && sum_idx.replace(pos).is_some()
                    {
                        multi_sum = true;
                        break;
                    }
                }
                if !multi_sum && let Some(pos) = sum_idx {
                    let s_id = fa[pos];
                    let mut p = fa;
                    p.remove(pos);
                    cands.push((i, sc_a, s_id, p));
                }
            }
            stack.extend(nd.children());
        }
    }
    if cands.is_empty() {
        return Ok(None);
    }
    let decomposed: Vec<Option<(BitVec, Vec<u32>)>> = form
        .terms
        .iter()
        .map(|&(tid, ref k)| {
            let (sc, factors) = scaled_factors(cx, tid)?;
            Some((BitVec::bin_unchecked(BinOp::Mul, k, &sc), factors))
        })
        .collect();

    let multiset_sub = |sup: &[u32], sub: &[u32]| -> Option<Vec<u32>> {
        if sub.len() > sup.len() {
            return None;
        }
        let mut rem = Vec::with_capacity(sup.len() - sub.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < sup.len() && j < sub.len() {
            match sup[i].cmp(&sub[j]) {
                core::cmp::Ordering::Less => {
                    rem.push(sup[i]);
                    i += 1;
                }
                core::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
                core::cmp::Ordering::Greater => return None,
            }
        }
        if j < sub.len() {
            return None;
        }
        rem.extend_from_slice(&sup[i..]);
        Some(rem)
    };

    cands.retain(|(_, _, _, p_factors)| {
        decomposed
            .iter()
            .filter_map(|d| d.as_ref())
            .filter(|(_, tf)| multiset_sub(tf, p_factors).is_some())
            .take(2)
            .count()
            >= 2
    });
    if cands.is_empty() {
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, form.terms.len() as u64)?;

    let mut used = vec![false; form.terms.len()];
    let mut replacements: Vec<(u32, Vec<u32>, BitVec)> = Vec::new();
    let mut fin = form.fin;

    for (a_id, sc_a, s_id, p_factors) in cands {
        let fs = form_of(r, cx, s_id)?;
        let parts_len = fs.terms.len() + usize::from(!fs.konst.is_zero());
        if !(2..=8).contains(&parts_len) || fs.terms.is_empty() {
            continue;
        }
        // Decompose each term of `fs` into `(effective_coeff_with_sc_a, leaf_factors)`.
        let mut fs_parts: Vec<(BitVec, Vec<u32>)> = Vec::with_capacity(parts_len);
        let mut ok_parts = true;
        for &(tm, ref km) in &fs.terms {
            let Some((sc_m, fm)) = scaled_factors(cx, tm) else {
                ok_parts = false;
                break;
            };
            let c_part = BitVec::bin_unchecked(
                BinOp::Mul,
                &sc_a,
                &BitVec::bin_unchecked(BinOp::Mul, km, &sc_m),
            );
            if !c_part.is_zero() {
                let mut p_and_fm = p_factors.clone();
                p_and_fm.extend_from_slice(&fm);
                p_and_fm.sort_unstable();
                fs_parts.push((c_part, p_and_fm));
            }
        }
        if !ok_parts {
            continue;
        }
        if !fs.konst.is_zero() {
            let c_k = BitVec::bin_unchecked(BinOp::Mul, &sc_a, &fs.konst);
            if !c_k.is_zero() {
                fs_parts.push((c_k, p_factors.clone()));
            }
        }
        if fs_parts.len() < 2 {
            continue;
        }
        // Pick an anchor component with an odd coefficient so `c` is uniquely determined mod 2^W.
        let Some((anchor_idx, (anchor_k, anchor_base))) = fs_parts
            .iter()
            .enumerate()
            .find(|(_, (k, _))| k.bit(0) == Some(true))
        else {
            continue;
        };
        let Some(inv_anchor) = crate::invert::mul_inverse(anchor_k) else {
            continue;
        };

        for idx0 in 0..form.terms.len() {
            if used[idx0] {
                continue;
            }
            let Some((ref eff0, ref f0)) = decomposed[idx0] else {
                continue;
            };
            if eff0.is_zero() {
                continue;
            }
            let Some(q_factors) = multiset_sub(f0, anchor_base) else {
                continue;
            };
            // Avoid trivially matching `A` against itself (`s_id` is not in `anchor_base`).
            let c = BitVec::bin_unchecked(BinOp::Mul, eff0, &inv_anchor);
            if c.is_zero() {
                continue;
            }
            let mut matched = Vec::with_capacity(fs_parts.len());
            matched.push(idx0);
            let mut all_found = true;
            for (pi, (pk, pbase)) in fs_parts.iter().enumerate() {
                if pi == anchor_idx {
                    continue;
                }
                let want_eff = BitVec::bin_unchecked(BinOp::Mul, &c, pk);
                if want_eff.is_zero() {
                    continue;
                }
                let mut want_f = pbase.clone();
                want_f.extend_from_slice(&q_factors);
                want_f.sort_unstable();
                if let Some(m_idx) = (0..form.terms.len()).find(|&mi| {
                    !used[mi]
                        && !matched.contains(&mi)
                        && decomposed[mi]
                            .as_ref()
                            .is_some_and(|(ek, ef)| *ek == want_eff && *ef == want_f)
                }) {
                    matched.push(m_idx);
                } else {
                    all_found = false;
                    break;
                }
            }
            if all_found {
                for &mi in &matched {
                    used[mi] = true;
                }
                fin = fin.and(fs.fin);
                replacements.push((a_id, q_factors, c));
            }
        }
    }

    if replacements.is_empty() {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let mut new_terms: Vec<(u32, BitVec)> = Vec::with_capacity(form.terms.len());
    for (idx, &(tid, ref k)) in form.terms.iter().enumerate() {
        if !used[idx] {
            new_terms.push((tid, *k));
        }
    }
    for (a_id, q_factors, c) in replacements {
        let mut prod = a_id;
        for q in q_factors {
            prod = r.build(cx, |cx| cx.c_bin(BinOp::Mul, prod, q))?;
        }
        new_terms.push((prod, c));
    }
    let mut f = merge(cx, Form::of(form.konst, &new_terms));
    f.fin = fin;
    let e = emit(r, cx, &f)?;
    finish(r, cx, PassKind::Linear, n, e, before, &[], f.fin).map(Some)
}

/// Fuses telescoping binary-partition carry trees `Σ_{v} c * zext<W'>(S_{L(v) ⊎ R(v)} <u S_{R(v)})`
/// (`m - 1 >= 3` internal nodes over `m` leaves `T_0, ..., T_{m-1}` of width `W`) into a single
/// widened high-slice `c * zext<W'>(extract<W, b>(Σ_{i=0}^{m-1} zext<W+b>(T_i)))` where
/// `b = ceil(log2(m))` (`2^b >= m > m - 1`, `W + b <= 512`).
fn fuse_carry_trees(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    if form.terms.len() < 4 || form.terms.len() > 96 {
        return Ok(None);
    }
    let w_out = form.konst.width();
    // Quick scan: find `(term_idx, p_id, q_id, w_in, coeff)` for `zext(P <u Q)` terms.
    let mut raw_carries: Vec<(usize, u32, u32, u16, BitVec)> = Vec::new();
    for (idx, &(tid, coeff)) in form.terms.iter().enumerate() {
        let tn = cx.node(tid);
        if tn.op == OpCode::Zext && w_out.bits() >= 2 {
            let un = cx.node(tn.a);
            if un.op == OpCode::Ult {
                let w_in = cx.wid(un.a);
                if (1..=506).contains(&w_in) {
                    raw_carries.push((idx, un.a, un.b, w_in, coeff));
                }
            }
        } else if tn.op == OpCode::Ult && w_out.bits() == 1 {
            let w_in = cx.wid(tn.a);
            if (1..=506).contains(&w_in) {
                raw_carries.push((idx, tn.a, tn.b, w_in, coeff));
            }
        }
    }
    if raw_carries.len() < 3 {
        return Ok(None);
    }
    // Pick the `(w_in, coeff)` bucket with at least 3 carry terms.
    type CarryGroup = (u16, BitVec, Vec<(usize, u32, u32)>);
    let mut best_group: Option<CarryGroup> = None;
    for &(_, _, _, w_in, coeff) in &raw_carries {
        if best_group
            .as_ref()
            .is_some_and(|(bw, bc, _)| *bw == w_in && *bc == coeff)
        {
            continue;
        }
        let members: Vec<(usize, u32, u32)> = raw_carries
            .iter()
            .filter_map(|&(i2, p2, q2, w2, c2)| (w2 == w_in && c2 == coeff).then_some((i2, p2, q2)))
            .collect();
        if members.len() >= 3
            && best_group
                .as_ref()
                .is_none_or(|(_, _, prev)| members.len() > prev.len())
        {
            best_group = Some((w_in, coeff, members));
        }
    }
    let Some((w_in, coeff, members)) = best_group else {
        return Ok(None);
    };

    let flatten_add_multiset = |cx: &Context, root: u32| -> Option<Vec<u32>> {
        let mut leaves = Vec::with_capacity(8);
        let mut st = vec![root];
        while let Some(x) = st.pop() {
            if leaves.len() + st.len() > 64 {
                return None;
            }
            let xn = cx.node(x);
            if xn.op == OpCode::Add {
                st.push(xn.b);
                st.push(xn.a);
            } else {
                leaves.push(x);
            }
        }
        leaves.sort_unstable();
        Some(leaves)
    };

    let multiset_diff = |sup: &[u32], sub: &[u32]| -> Option<Vec<u32>> {
        if sub.is_empty() || sub.len() >= sup.len() {
            return None;
        }
        let mut rem = Vec::with_capacity(sup.len() - sub.len());
        let (mut i, mut j) = (0usize, 0usize);
        while i < sup.len() && j < sub.len() {
            match sup[i].cmp(&sub[j]) {
                core::cmp::Ordering::Less => {
                    rem.push(sup[i]);
                    i += 1;
                }
                core::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
                core::cmp::Ordering::Greater => return None,
            }
        }
        if j < sub.len() {
            return None;
        }
        rem.extend_from_slice(&sup[i..]);
        Some(rem)
    };

    struct CarryEdge {
        term_idx: usize,
        left: Vec<u32>,
        right: Vec<u32>,
        union: Vec<u32>,
    }

    r.meter.charge(Counter::PassWork, members.len() as u64)?;
    let mut edges: Vec<CarryEdge> = Vec::with_capacity(members.len());
    for (term_idx, p, q) in members {
        let (Some(mp), Some(mq)) = (flatten_add_multiset(cx, p), flatten_add_multiset(cx, q))
        else {
            continue;
        };
        let Some(ma) = multiset_diff(&mp, &mq) else {
            continue;
        };
        edges.push(CarryEdge {
            term_idx,
            left: ma,
            right: mq,
            union: mp,
        });
    }
    if edges.len() < 3 {
        return Ok(None);
    }
    edges.sort_by_key(|e| e.union.len());

    // Dynamic programming over multisets: singletons have `used = []`; each internal merge edge
    // combines valid trees for `left` and `right` with disjoint `used` term indices.
    let mut trees: Vec<(Vec<u32>, Vec<usize>)> = Vec::new();
    let resolve_sub = |ms: &[u32], trees: &[(Vec<u32>, Vec<usize>)]| -> Option<Vec<usize>> {
        if ms.len() == 1 {
            return Some(Vec::new());
        }
        trees
            .iter()
            .find_map(|(k, u)| (k.as_slice() == ms).then(|| u.clone()))
    };

    for e in &edges {
        if trees.iter().any(|(k, _)| k == &e.union) {
            continue;
        }
        let (Some(mut ul), Some(ur)) =
            (resolve_sub(&e.left, &trees), resolve_sub(&e.right, &trees))
        else {
            continue;
        };
        if ul.contains(&e.term_idx) || ur.contains(&e.term_idx) || ul.iter().any(|x| ur.contains(x))
        {
            continue;
        }
        ul.extend(ur);
        ul.push(e.term_idx);
        trees.push((e.union.clone(), ul));
    }

    let Some((leaf_ms, used_terms)) = trees
        .into_iter()
        .filter(|(ms, u)| u.len() >= 3 && ms.len() <= 64)
        .max_by_key(|(_, u)| u.len())
    else {
        return Ok(None);
    };

    let m = leaf_ms.len();
    let carry_bits = (usize::BITS - (m - 1).leading_zeros()) as u16;
    if w_in + carry_bits > 512 {
        return Ok(None);
    }
    let w_ext = crate::Width::new(w_in + carry_bits).map_err(|e| Stop::Error(e.into()))?;

    let before = cx.len() as u32;
    let one_ext = BitVec::one(w_ext);
    let mut ext_terms: Vec<(u32, BitVec)> = Vec::with_capacity(m);
    for &leaf in &leaf_ms {
        let zleaf = r.build(cx, |cx| cx.c_zext(leaf, w_ext.bits()))?;
        ext_terms.push((zleaf, one_ext));
    }
    let ext_form = Form::of(BitVec::zero(w_ext), &ext_terms);
    let ext_sum = emit(r, cx, &ext_form)?;
    let carry_total = r.build(cx, |cx| {
        let hi = cx.c_extract(ext_sum, w_in, carry_bits)?;
        match carry_bits.cmp(&w_out.bits()) {
            core::cmp::Ordering::Less => cx.c_zext(hi, w_out.bits()),
            core::cmp::Ordering::Equal => Ok(hi),
            core::cmp::Ordering::Greater => cx.c_extract(hi, 0, w_out.bits()),
        }
    })?;

    let mut new_terms: Vec<(u32, BitVec)> =
        Vec::with_capacity(form.terms.len() - used_terms.len() + 1);
    let mut stops: Vec<u32> = Vec::new();
    for (idx, &(tid, k)) in form.terms.iter().enumerate() {
        if !used_terms.contains(&idx) {
            new_terms.push((tid, k));
            stops.push(tid);
        }
    }
    new_terms.push((carry_total, coeff));
    stops.extend_from_slice(&leaf_ms);
    stops.sort_unstable();
    stops.dedup();

    let mut new_form = Form::of(form.konst, &new_terms);
    new_form.fin = form.fin;
    let e = emit(r, cx, &new_form)?;
    finish(r, cx, PassKind::Linear, n, e, before, &stops, new_form.fin).map(Some)
}

/// The linear pass at `n` over its form as computed.
fn plain(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32, form: Form) -> Result<Step, Stop> {
    // In a multi-term linear sum `konst + Σ coeff·term`, if `konst` absorbs carry/borrow-free
    // into a unit-coefficient `x ^ c1` term (`(x ^ c1) + konst == x ^ k` or `konst - (x ^ c1) == x ^ k`),
    // fold `konst` into that XOR term directly so the additive constant vanishes and any newly
    // disjoint terms can collapse to `|`/`^` (e.g. low-bit carry barriers across 3+ terms).
    let mut absorb_declined = Fin::FINAL;
    if !form.konst.is_zero()
        && (2..=16).contains(&form.terms.len())
        && form
            .terms
            .iter()
            .any(|&(t, _)| cx.node(t).op == OpCode::Xor)
    {
        let w = form.konst.width();
        let one = BitVec::one(w);
        let mut order: Vec<usize> = (0..form.terms.len()).collect();
        order.sort_by(|&i, &j| cx.order(form.terms[i].0, form.terms[j].0));
        for idx in order {
            let (t, coeff) = form.terms[idx];
            let neg_var = if coeff == one {
                false
            } else if coeff.is_ones() {
                true
            } else {
                continue;
            };
            let tn = cx.node(t);
            if tn.op != OpCode::Xor {
                continue;
            }
            r.meter.charge(Counter::PassWork, 1)?;
            let Some((x, c1)) = (match (cx.const_val(tn.a), cx.const_val(tn.b)) {
                (None, Some(c)) => Some((tn.a, c)),
                (Some(c), None) => Some((tn.b, c)),
                _ => None,
            }) else {
                continue;
            };
            let (kb_opt, kfin) = super::known(r, cx, t)?;
            let kb = kb_opt.unwrap_or_else(|| crate::facts::KnownBits::unknown(w));
            let flip_opt = if neg_var {
                let kb_not = invert_known(&kb);
                add_const_bitwise_xor(&kb_not, &form.konst, true)
            } else {
                add_const_bitwise_xor(&kb, &form.konst, false)
            };
            let Some(flip) = flip_opt else {
                absorb_declined = absorb_declined.and(kfin.unchanged());
                continue;
            };
            let kv = if neg_var {
                crate::facts::known::bv_xor(&crate::facts::known::bv_not(&c1), &flip)
            } else {
                crate::facts::known::bv_xor(&c1, &flip)
            };
            let before = cx.len() as u32;
            let folded = r.build(cx, |cx| build_xor_const(cx, x, &kv))?;
            let mut new_terms: Vec<(u32, BitVec)> = Vec::with_capacity(form.terms.len());
            let mut stops: Vec<u32> = Vec::with_capacity(form.terms.len());
            for (j, &(tj, cj)) in form.terms.iter().enumerate() {
                if j == idx {
                    new_terms.push((folded, one));
                    stops.push(x);
                } else {
                    new_terms.push((tj, cj));
                    stops.push(tj);
                }
            }
            stops.sort_unstable();
            stops.dedup();
            let mut new_form = Form::of(BitVec::zero(w), &new_terms);
            new_form.fin = form.fin.and(kfin);
            let e = emit(r, cx, &new_form)?;
            match finish(r, cx, PassKind::Linear, n, e, before, &stops, new_form.fin)? {
                Step::Normal(f) => absorb_declined = absorb_declined.and(f),
                done => return Ok(done),
            }
        }
    }
    // Likewise, if `form.konst` can absorb into a unit-coefficient constant-armed `Select`
    // term (when neither original arm is 0, or folding zeros/ones an arm), fold `form.konst`
    // into that `Select` to eliminate the additive constant and expose disjointness with
    // sibling terms (e.g. `(zext(v) ^ C) + select(sign(v), K1, K2) + K3`).
    if !form.konst.is_zero()
        && (2..=16).contains(&form.terms.len())
        && form
            .terms
            .iter()
            .any(|&(t, _)| cx.node(t).op == OpCode::Select)
    {
        let w = form.konst.width();
        let one = BitVec::one(w);
        let mut candidates: Vec<(usize, bool, u32, BitVec, BitVec)> = Vec::new();
        for (idx, &(t, coeff)) in form.terms.iter().enumerate() {
            let neg_sel = if coeff == one {
                false
            } else if coeff.is_ones() {
                true
            } else {
                continue;
            };
            let tn = cx.node(t);
            if tn.op != OpCode::Select {
                continue;
            }
            let (Some(c1), Some(c0)) = (cx.const_val(tn.b), cx.const_val(tn.c)) else {
                continue;
            };
            let (kt, kf) = if neg_sel {
                (
                    BitVec::bin_unchecked(BinOp::Sub, &form.konst, &c1),
                    BitVec::bin_unchecked(BinOp::Sub, &form.konst, &c0),
                )
            } else {
                (
                    BitVec::bin_unchecked(BinOp::Add, &c1, &form.konst),
                    BitVec::bin_unchecked(BinOp::Add, &c0, &form.konst),
                )
            };
            let zeroes = kt.is_zero() || kf.is_zero() || kt.is_ones() || kf.is_ones();
            if !(zeroes || (!c1.is_zero() && !c0.is_zero())) {
                continue;
            }
            let old_tz = crate::facts::known::trailing_zeros(&c1)
                .min(crate::facts::known::trailing_zeros(&c0));
            let new_tz = crate::facts::known::trailing_zeros(&kt)
                .min(crate::facts::known::trailing_zeros(&kf));
            let tz_gain = new_tz.saturating_sub(old_tz);
            candidates.push((idx, zeroes, tz_gain, kt, kf));
        }
        candidates.sort_by(|a, b| {
            b.1.cmp(&a.1)
                .then_with(|| b.2.cmp(&a.2))
                .then_with(|| cx.order(form.terms[a.0].0, form.terms[b.0].0))
        });
        for (idx, _, _, kt, kf) in candidates {
            let (t, _) = form.terms[idx];
            let cond = cx.node(t).a;
            r.meter.charge(Counter::PassWork, 1)?;
            let before = cx.len() as u32;
            let folded = r.build(cx, |cx| {
                let ct = cx.mk_const(&kt)?;
                let cf = cx.mk_const(&kf)?;
                cx.c_select(cond, ct, cf)
            })?;
            let mut new_terms: Vec<(u32, BitVec)> = Vec::with_capacity(form.terms.len());
            let mut stops: Vec<u32> = Vec::with_capacity(form.terms.len());
            for (j, &(tj, cj)) in form.terms.iter().enumerate() {
                if j == idx {
                    new_terms.push((folded, one));
                    if cond < before && !cx.is_const(cond) {
                        stops.push(cond);
                    }
                } else {
                    new_terms.push((tj, cj));
                    stops.push(tj);
                }
            }
            stops.sort_unstable();
            stops.dedup();
            let mut new_form = Form::of(BitVec::zero(w), &new_terms);
            new_form.fin = form.fin;
            let e = emit(r, cx, &new_form)?;
            match finish(r, cx, PassKind::Linear, n, e, before, &stops, new_form.fin)? {
                Step::Normal(f) => absorb_declined = absorb_declined.and(f),
                done => return Ok(done),
            }
        }
    }
    let mut atoms: Vec<u32> = form.terms.iter().map(|t| t.0).collect();
    atoms.sort_unstable();
    // Detect whether `n` is a 3+-term `Add`/`Sub` tree containing a single-use disjoint `Or`
    // that `form_of` flattened into additive terms, so `... + (a | b) + ...` canonicalizes to
    // the flat `Add` order even on an operator-count tie.
    let mut flattened_disjoint_or = false;
    let mut shared_disjoint_or = false;
    if matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) && form.terms.len() >= 3 {
        super::refresh_uses(r, cx)?;
        let mut st = vec![n];
        let mut seen = 0usize;
        while let Some(cur) = st.pop() {
            seen += 1;
            if seen > 48 {
                break;
            }
            let cn = cx.node(cur);
            if matches!(cn.op, OpCode::Add | OpCode::Sub) {
                st.push(cn.a);
                st.push(cn.b);
            } else if cn.op == OpCode::Or && atoms.binary_search(&cur).is_err() {
                if super::alone(r)
                    || (!r.life.dead.contains(cur) && r.life.live.uses(cur) == Some(1))
                {
                    flattened_disjoint_or = true;
                    break;
                } else {
                    shared_disjoint_or = true;
                }
            }
        }
    }
    let fin = if shared_disjoint_or {
        form.fin.and(Fin::PROVISIONAL).and(absorb_declined)
    } else {
        form.fin.and(absorb_declined)
    };
    let estimate = estimate(&form);
    // A constant always commits (see `shrinks`).
    if !form.terms.is_empty()
        && !flattened_disjoint_or
        && let Some(f) = worth_building(r, cx, n, &atoms, estimate)?
    {
        r.stats.passes.entry("linear").or_default().rejected_cost += 1;
        return Ok(Step::Normal(fin.and(f)));
    }
    let before = cx.len() as u32;
    let e = emit(r, cx, &form)?;
    r.explain_with(|| crate::engine::Explanation::Linear {
        konst: form.konst,
        terms: form.terms.iter().map(|&(a, k)| (cx.handle(a), k)).collect(),
    });
    if flattened_disjoint_or && matches!(cx.node(e).op, OpCode::Add | OpCode::Sub) {
        let mut any_disjoint_add = false;
        let mut fin_disj = fin;
        let mut st = vec![e];
        while let Some(cur) = st.pop() {
            if atoms.binary_search(&cur).is_ok() {
                continue;
            }
            let cn = cx.node(cur);
            if cn.op == OpCode::Add {
                let (d, dfa, dfb) = disjoint(r, cx, cn.a, cn.b)?;
                fin_disj = fin_disj.and(dfa).and(dfb);
                if d {
                    any_disjoint_add = true;
                    break;
                }
            }
            if matches!(cn.op, OpCode::Add | OpCode::Sub) {
                st.push(cn.a);
                st.push(cn.b);
            }
        }
        if !any_disjoint_add {
            return super::finish_with(
                r,
                cx,
                PassKind::Linear,
                n,
                e,
                before,
                &atoms,
                fin_disj,
                true,
            );
        }
    }
    finish(r, cx, PassKind::Linear, n, e, before, &atoms, fin)
}

/// The sum `konst + Σ coeff·term` taken apart into groups of terms whose bitwise parts share
/// no atom, each group with several terms simplified alone by `part`: the sum of the results,
/// or `None` when there is one group or no group changes (what was built is then retired).
#[cfg(feature = "mba")]
fn grouped(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    konst: &BitVec,
    terms: &[(u32, BitVec)],
    fin: Fin,
    part: &mut impl FnMut(&mut Runner<'_, '_>, &mut Context, u32) -> Result<Option<u32>, Stop>,
) -> Result<Option<(Form, Fin)>, Stop> {
    if terms.len() < 3 {
        return Ok(None);
    }
    let mut sets = Vec::with_capacity(terms.len());
    for &(a, _) in terms {
        match bitwise_atoms(cx, a) {
            Some(s) => sets.push(s),
            None => return Ok(None),
        }
    }
    fn find(up: &mut [usize], mut i: usize) -> usize {
        while up[i] != i {
            up[i] = up[up[i]];
            i = up[i];
        }
        i
    }
    let k = sets.len();
    let mut up: Vec<usize> = (0..k).collect();
    for i in 0..k {
        for j in i + 1..k {
            if sets[i].iter().any(|l| sets[j].binary_search(l).is_ok()) {
                let (a, b) = (find(&mut up, i), find(&mut up, j));
                up[a.max(b)] = a.min(b);
            }
        }
    }
    let mut groups: std::collections::BTreeMap<usize, Vec<usize>> = Default::default();
    for i in 0..k {
        let g = find(&mut up, i);
        groups.entry(g).or_default().push(i);
    }
    if groups.len() < 2 || groups.values().all(|g| g.len() < 2) {
        return Ok(None);
    }
    let w = konst.width();
    let before = cx.len() as u32;
    let mut total = Form::of(*konst, &[]);
    let mut fin = fin;
    let mut changed = false;
    for idx in groups.values() {
        let part_terms: Vec<(u32, BitVec)> = idx.iter().map(|&i| terms[i]).collect();
        let mut f = Form::of(BitVec::zero(w), &part_terms);
        if idx.len() >= 2 {
            let s = emit(r, cx, &f)?;
            if let Some(e) = part(r, cx, s)?
                && e != s
            {
                f = form_of(r, cx, e)?;
                fin = fin.and(f.fin);
                changed = true;
            }
        }
        total = total.add(&f);
    }
    if !changed {
        super::discard(r, cx, before);
        return Ok(None);
    }
    Ok(Some((total, fin)))
}

/// the sum `n` taken apart into groups of terms whose bitwise parts share no
/// atom (the operands of `& | ^` that are not themselves bitwise), each group with several
/// terms simplified alone by `part` (the MBA phase), and the sum built again from the results;
/// `None` when the sum has one group or no group changes. An identity hidden in a sum beside
/// other terms (`(z | k) − (z & k) − (z ^ k)`, nothing, next to a polynomial in `x` and `y`;
/// `(t ^ k) + 2 (t & k)`, which is `t + k`, of a sum `t`) is then decided on its own atoms.
#[cfg(feature = "mba")]
pub(super) fn by_groups(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    part: &mut impl FnMut(&mut Runner<'_, '_>, &mut Context, u32) -> Result<Option<u32>, Stop>,
) -> Result<Option<Step>, Stop> {
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let form = form_of(r, cx, n)?;
    let before = cx.len() as u32;
    let Some((total, fin)) = grouped(r, cx, &form.konst, &form.terms, form.fin, part)? else {
        return Ok(None);
    };
    let e = emit(r, cx, &total)?;
    // The nodes from before the rewrite that it reads.
    let mut stops = Vec::new();
    let mut seen = crate::hash::IdMap::<u32, ()>::default();
    let mut todo = vec![e];
    while let Some(i) = todo.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if i < before {
            stops.push(i);
        } else {
            todo.extend(cx.node(i).children());
        }
    }
    finish(r, cx, PassKind::Mba, n, e, before, &stops, fin).map(Some)
}

/// The most terms of a sum [`common_factors`] reads, and the most factors of one of them.
#[cfg(feature = "mba")]
const FACTOR_TERMS: usize = 64;
const FACTOR_LEAVES: usize = 8;

/// The product `t` as a constant times its non-constant factors (sorted), read through
/// products, negations and left shifts by a constant, shared or not; `None` past
/// [`FACTOR_LEAVES`] factors.
pub(super) fn scaled_factors(cx: &Context, t: u32) -> Option<(BitVec, Vec<u32>)> {
    let w = cx.width_of(t);
    let mut k = BitVec::one(w);
    let mut out: Vec<u32> = Vec::new();
    let mut todo = vec![t];
    let mut steps = 0usize;
    while let Some(i) = todo.pop() {
        steps += 1;
        if steps > 4 * FACTOR_LEAVES {
            return None;
        }
        let node = cx.node(i);
        match node.op {
            OpCode::Const => {
                k = BitVec::bin_unchecked(BinOp::Mul, &k, &cx.const_val(i)?);
            }
            OpCode::Mul => todo.extend([node.a, node.b]),
            OpCode::Neg => {
                k = BitVec::un_unchecked(UnOp::Neg, &k);
                todo.push(node.a);
            }
            OpCode::Shl if cx.const_val(node.b).is_some() => {
                let scale =
                    BitVec::bin_unchecked(BinOp::Shl, &BitVec::one(w), &cx.const_val(node.b)?);
                k = BitVec::bin_unchecked(BinOp::Mul, &k, &scale);
                todo.push(node.a);
            }
            _ => {
                if out.len() == FACTOR_LEAVES {
                    return None;
                }
                out.push(i);
            }
        }
    }
    out.sort_unstable();
    Some((k, out))
}

/// The sum `n` with terms that are products with the same non-constant factors
/// (`Σ (cᵢ·f)·tᵢ + rest`), as those factors, the sum of those terms without them, `Σ cᵢ·tᵢ`
/// (built), and the rest of the sum: the products are read through negations, constants and
/// shared subproducts, so a coefficient spelled as a product of its own with the factor
/// (`(f·a)·t₁ − (f·b)·t₂`) is seen. The terms are the ones with the factor most of them have
/// (an obfuscator scales an MBA by a value and adds the result to something else); `None`
/// when no two terms share one.
#[cfg(feature = "mba")]
fn common_factors(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Factored>, Stop> {
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let form = form_of(r, cx, n)?;
    if form.terms.len() < 2 || form.terms.len() > FACTOR_TERMS {
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, form.terms.len() as u64)?;
    // Each term's factors (none for one past the limits), and how many terms have each.
    let mut products: Vec<Option<(BitVec, Vec<u32>)>> = Vec::with_capacity(form.terms.len());
    let mut terms_with: Vec<(u32, u32)> = Vec::new();
    for &(t, k) in &form.terms {
        let p = scaled_factors(cx, t).map(|(c, f)| (BitVec::bin_unchecked(BinOp::Mul, &k, &c), f));
        if let Some((_, factors)) = &p {
            for (j, f) in factors.iter().enumerate() {
                if factors[..j].contains(f) {
                    continue;
                }
                match terms_with.iter_mut().find(|(x, _)| x == f) {
                    Some((_, count)) => *count += 1,
                    None => terms_with.push((*f, 1)),
                }
            }
        }
        products.push(p);
    }
    // The factor in the most terms (the first made among equals).
    let Some(&(factor, count)) = terms_with
        .iter()
        .max_by_key(|&&(f, count)| (count, core::cmp::Reverse(f)))
    else {
        return Ok(None);
    };
    if count < 2 {
        return Ok(None);
    }
    // What the terms with it have in common (a multiset: sorted, repeats kept), and the
    // other terms.
    let mut common: Option<Vec<u32>> = None;
    let mut rest: Vec<(u32, BitVec)> = Vec::new();
    for (p, &term) in products.iter_mut().zip(&form.terms) {
        match p {
            Some((_, factors)) if factors.contains(&factor) => {
                common = Some(match common {
                    None => factors.clone(),
                    Some(old) => {
                        let mut left = factors.clone();
                        old.into_iter()
                            .filter(|f| match left.iter().position(|x| x == f) {
                                Some(j) => {
                                    left.swap_remove(j);
                                    true
                                }
                                None => false,
                            })
                            .collect()
                    }
                });
            }
            _ => {
                *p = None;
                rest.push(term);
            }
        }
    }
    let Some(common) = common else {
        return Ok(None);
    };
    let w = form.konst.width();
    let mut konst = BitVec::zero(w);
    let mut terms: Vec<(u32, BitVec)> = Vec::with_capacity(products.len());
    for (k, mut factors) in products.into_iter().flatten() {
        for f in &common {
            if let Some(j) = factors.iter().position(|x| x == f) {
                factors.remove(j);
            }
        }
        let mut left: Option<u32> = None;
        for f in factors {
            left = Some(match left {
                None => f,
                Some(a) => r.build(cx, |cx| cx.c_bin(BinOp::Mul, a, f))?,
            });
        }
        match left {
            Some(x) => terms.push((x, k)),
            None => konst = BitVec::bin_unchecked(BinOp::Add, &konst, &k),
        }
    }
    let inner = emit(r, cx, &Form::of(konst, &terms))?;
    Ok(Some(Factored {
        common,
        inner,
        rest: Form::of(form.konst, &rest),
        fin: form.fin,
    }))
}

/// A sum with the factors some of its terms share taken out of them (see
/// [`common_factors`]): `common · inner + rest`.
#[cfg(feature = "mba")]
struct Factored {
    common: Vec<u32>,
    inner: u32,
    rest: Form,
    fin: Fin,
}

/// `inner` times each of `common`, plus `rest`, committed for `n` by the commit rule (as
/// `kind`'s).
#[cfg(feature = "mba")]
#[allow(clippy::too_many_arguments)]
fn commit_factored(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    kind: PassKind,
    n: u32,
    common: &[u32],
    inner: u32,
    rest: &Form,
    before: u32,
    fin: Fin,
) -> Result<Step, Stop> {
    let mut e = inner;
    for &f in common {
        e = r.build(cx, |cx| cx.c_bin(BinOp::Mul, f, e))?;
    }
    if !rest.terms.is_empty() || !rest.konst.is_zero() {
        let other = emit(r, cx, rest)?;
        e = r.build(cx, |cx| cx.c_bin(BinOp::Add, e, other))?;
    }
    let mut stops = Vec::new();
    let mut seen = crate::hash::IdMap::<u32, ()>::default();
    let mut todo = vec![e];
    while let Some(i) = todo.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if i < before {
            stops.push(i);
        } else {
            todo.extend(cx.node(i).children());
        }
    }
    finish(r, cx, kind, n, e, before, &stops, fin)
}

/// the sum `n` with terms that are products with the same non-constant factors
/// (an obfuscator scales an MBA by a value, each coefficient spelled as a product of its own
/// with it, and adds the result to other terms) written as the factors times the sum of those
/// terms without them, plus the rest, that inner sum simplified by `part` (the MBA phase). The
/// whole is a polynomial over what the factor is made of, where the inner sum is linear over
/// the atoms of its terms alone. `None` when no two terms share a factor.
#[cfg(feature = "mba")]
pub(super) fn by_factor(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    part: &mut impl FnMut(&mut Runner<'_, '_>, &mut Context, u32) -> Result<Option<u32>, Stop>,
) -> Result<Option<Step>, Stop> {
    let before = cx.len() as u32;
    let Some(Factored {
        common,
        inner: s,
        rest,
        fin,
    }) = common_factors(r, cx, n)?
    else {
        return Ok(None);
    };
    // The factor is taken out also where `part` leaves the inner sum as it is, when that
    // is smaller: the linear pass's `factor_sum` reads a negated or shared subproduct as a
    // factor of its own, and (tried there on every sum, before the MBA phase has asked about
    // it) taking the factor out first left 23 of 140 measured questions larger.
    let inner = part(r, cx, s)?.unwrap_or(s);
    commit_factored(r, cx, PassKind::Mba, n, &common, inner, &rest, before, fin).map(Some)
}

/// The most terms of a value the factors of [`by_multiplicand`] are read over.
#[cfg(feature = "mba")]
const BASE_TERMS: usize = 8;

/// The non-constant part of `form` as `α · base`, `base`'s terms: the coefficients divided
/// by the power of two they share and by the odd part of the first of them, which is 1 in
/// `base`, so two forms that differ by a constant and an odd scale have one `base`. `None`
/// for a constant or a form of more than [`BASE_TERMS`] terms.
#[cfg(feature = "mba")]
fn scaled_base(form: &Form) -> Option<(BitVec, Vec<(u32, BitVec)>)> {
    use crate::facts::known::{bv_lshr, bv_shl, trailing_zeros};
    let (_, k0) = *form.terms.first()?;
    if form.terms.len() > BASE_TERMS {
        return None;
    }
    let shared = form.terms.iter().map(|(_, k)| trailing_zeros(k)).min()?;
    let odd = bv_lshr(&k0, trailing_zeros(&k0));
    // (Most factors are the value itself or the value and a constant: no division.)
    if shared == 0 && odd == BitVec::one(odd.width()) {
        return Some((odd, form.terms.clone()));
    }
    let inverse = crate::invert::mul_inverse(&odd)?;
    let base = (form.terms.iter())
        .map(|(a, k)| {
            let k = BitVec::bin_unchecked(BinOp::Mul, &bv_lshr(k, shared), &inverse);
            (*a, k)
        })
        .collect();
    Some((bv_shl(&odd, shared), base))
}

/// A value the factors of a sum's products are read over (see [`by_multiplicand`]).
#[cfg(feature = "mba")]
struct Base {
    /// Its terms (see [`scaled_base`]).
    terms: Vec<(u32, BitVec)>,
    /// How many products have a factor over it.
    products: u32,
    /// Whether one of those factors is not the value itself.
    other: bool,
}

/// A product of a sum, as [`by_multiplicand`] reads it.
#[cfg(feature = "mba")]
struct Multiplied {
    /// Its constant.
    konst: BitVec,
    /// Its other factors.
    factors: Vec<u32>,
    /// Of each factor the value it is affine in (its place among the [`Base`]s) with the
    /// scale and the offset (`α`, `β`); `None` for a factor over no one value.
    affine: Vec<Option<(usize, BitVec, BitVec)>>,
}

/// the sum `n` with the products that have a factor affine in one value `t`
/// (`(αᵢ·t + βᵢ)·gᵢ`, each with its coefficient) multiplied out over that factor:
/// `t·Σ αᵢ·gᵢ + (Σ βᵢ·gᵢ + rest)`, each of the two sums simplified by `part` (the MBA
/// phase). `t` is the value most products have such a factor over, an atom of the linear
/// forms or a sum of several (see [`scaled_base`]); a factor that is `t` itself is one of
/// them (`α = 1`, `β = 0`).
///
/// An obfuscator multiplies a linear MBA term by term with values it derives from one
/// value: `(c₁·t + k₁)·(~r ^ y) + (c₂·t + k₂)·(~r & ~y) + ~y·(c₃·(y & r) + k₃)` over a
/// `y = k − t`. The whole is a polynomial over what `t` is made of, a question as large as
/// `t` is; the two cofactor sums are linear MBAs over the atoms of the `gᵢ` alone, and a
/// variable every `gᵢ` reads (`r`) that the sum does not depend on is gone from each.
/// `x·a + x·~a` is the smallest case: the cofactor sum `a + ~a` is `−1`.
///
/// The two sums are `n` by the ring laws alone, whatever `part` makes of them, and the
/// result is committed by the commit rule. `None` when fewer than two products have a
/// factor over one value, or every such factor is the value itself (see [`by_factor`]).
#[cfg(feature = "mba")]
pub(super) fn by_multiplicand(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    part: &mut impl FnMut(&mut Runner<'_, '_>, &mut Context, u32) -> Result<Option<u32>, Stop>,
) -> Result<Option<Step>, Stop> {
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let form = form_of(r, cx, n)?;
    if form.terms.len() < 2 || form.terms.len() > FACTOR_TERMS {
        return Ok(None);
    }
    // (Read only where two terms are products of values: most sums have none.)
    let product = |t: u32| {
        let node = cx.node(t);
        node.op == OpCode::Mul && !cx.is_const(node.a) && !cx.is_const(node.b)
    };
    if form.terms.iter().filter(|(t, _)| product(*t)).count() < 2 {
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, form.terms.len() as u64)?;
    let w = form.konst.width();
    let one = BitVec::one(w);
    let is_comp_node = |cx: &Context, a: u32, b: u32| cx.are_bitwise_complements(a, b);
    let unwrap_masked_xor = |cx: &Context, aid: u32, mask_w: u64| -> Option<(u32, u64, u64)> {
        let an = cx.node(aid);
        if an.op != OpCode::Xor {
            return None;
        }
        let (inner, c) = match (cx.const_val(an.a), cx.const_val(an.b)) {
            (None, Some(k)) => (an.a, k.to_u64()? & mask_w),
            (Some(k), None) => (an.b, k.to_u64()? & mask_w),
            _ => return None,
        };
        let in_node = cx.node(inner);
        if in_node.op == OpCode::And {
            match (cx.const_val(in_node.a), cx.const_val(in_node.b)) {
                (None, Some(m)) if let Some(mv) = m.to_u64() => {
                    return Some((in_node.a, mv & mask_w, c));
                }
                (Some(m), None) if let Some(mv) = m.to_u64() => {
                    return Some((in_node.b, mv & mask_w, c));
                }
                _ => {}
            }
        }
        Some((inner, mask_w, c))
    };
    let mask_w = if w.bits() <= 64 {
        u64::MAX >> (64 - w.bits())
    } else {
        0
    };
    let mut all_or_atoms: Vec<u32> = Vec::new();
    let mut all_xor_atoms: Vec<(u32, u32, u64, u64)> = Vec::new();
    let mut all_zext_xor_atoms: Vec<(u32, u32, u16, u64)> = Vec::new();
    let unwrap_zext_xor = |cx: &Context, aid: u32| -> Option<(u32, u16, u64)> {
        let an = cx.node(aid);
        if an.op != OpCode::Zext {
            return None;
        }
        let iw = cx.wid(an.a);
        if iw == 0 || iw >= an.width || an.width > 64 {
            return None;
        }
        let imask = u64::MAX >> (64 - iw);
        let inner = cx.node(an.a);
        match inner.op {
            OpCode::Xor => match (cx.const_val(inner.a), cx.const_val(inner.b)) {
                (None, Some(k)) => Some((inner.a, iw, k.to_u64()? & imask)),
                (Some(k), None) => Some((inner.b, iw, k.to_u64()? & imask)),
                _ => None,
            },
            OpCode::Not => Some((inner.a, iw, imask)),
            _ => Some((an.a, iw, 0)),
        }
    };
    for &(t, _) in &form.terms {
        if let Some((_, factors)) = scaled_factors(cx, t).filter(|(_, f)| f.len() >= 2) {
            for f in factors {
                let ff = form_of(r, cx, f)?;
                for &(aid, _) in &ff.terms {
                    let an = cx.node(aid);
                    if an.op == OpCode::Or && !all_or_atoms.contains(&aid) {
                        all_or_atoms.push(aid);
                    } else if w.bits() <= 64
                        && an.op == OpCode::Xor
                        && !all_xor_atoms.iter().any(|x| x.0 == aid)
                        && let Some((v_id, m_v, c_v)) = unwrap_masked_xor(cx, aid, mask_w)
                    {
                        all_xor_atoms.push((aid, v_id, m_v, c_v));
                    } else if w.bits() <= 64
                        && an.op == OpCode::Zext
                        && !all_zext_xor_atoms.iter().any(|x| x.0 == aid)
                        && let Some((v_id, iw, c_v)) = unwrap_zext_xor(cx, aid)
                    {
                        all_zext_xor_atoms.push((aid, v_id, iw, c_v));
                    }
                }
            }
        }
    }
    // The values the factors are read over.
    let mut bases: Vec<Base> = Vec::new();
    let mut products: Vec<Option<Multiplied>> = Vec::with_capacity(form.terms.len());
    let mut fin = form.fin;
    for &(t, _) in &form.terms {
        let Some((c, factors)) = scaled_factors(cx, t).filter(|(_, f)| f.len() >= 2) else {
            products.push(None);
            continue;
        };
        let mut affine: Vec<Option<(usize, BitVec, BitVec)>> = Vec::with_capacity(factors.len());
        for &f in &factors {
            let mut ff = form_of(r, cx, f)?;
            r.meter.charge(Counter::PassWork, ff.terms.len() as u64)?;
            // Recognize De Morgan `(~u) & (~v) == -1 - (u | v)`, 1-bit `b ^ C == C ± b`,
            // complementary constant-XOR pairs `(x ^ c2) == K - (x ^ c1)` when `~(c1 ^ c2)` is
            // covered by `known(x)`, and narrow `zext(x ^ ~c) == (2^iw - 1) - zext(x ^ c)`.
            if ff.terms.len() == 1 {
                let (atom0, coef0) = ff.terms[0];
                let fn_node = cx.node(atom0);
                if atom0 == f
                    && coef0 == one
                    && fn_node.op == OpCode::And
                    && let Some(&or_id) = all_or_atoms.iter().find(|&&oid| {
                        let on = cx.node(oid);
                        (is_comp_node(cx, fn_node.a, on.a) && is_comp_node(cx, fn_node.b, on.b))
                            || (is_comp_node(cx, fn_node.a, on.b)
                                && is_comp_node(cx, fn_node.b, on.a))
                    })
                {
                    let neg_one = BitVec::ones(w);
                    let mut dm = Form::of(
                        BitVec::bin_unchecked(BinOp::Sub, &ff.konst, &one),
                        &[(or_id, neg_one)],
                    );
                    dm.fin = ff.fin;
                    ff = dm;
                } else if fn_node.op == OpCode::Zext
                    && w.bits() <= 64
                    && let Some((v_id, iw, c2)) = unwrap_zext_xor(cx, atom0)
                {
                    let imask = u64::MAX >> (64 - iw);
                    if let Some(&(canon_id, _, _, _)) =
                        all_zext_xor_atoms.iter().find(|&&(aid, vid, aiw, c1)| {
                            aid < atom0 && vid == v_id && aiw == iw && (c1 ^ c2) == imask
                        })
                    {
                        let sum_bv = BitVec::wrapping_from_u64(w, imask);
                        let delta = BitVec::bin_unchecked(BinOp::Mul, &coef0, &sum_bv);
                        let neg_coef = BitVec::un_unchecked(UnOp::Neg, &coef0);
                        let mut zp = Form::of(
                            BitVec::bin_unchecked(BinOp::Add, &ff.konst, &delta),
                            &[(canon_id, neg_coef)],
                        );
                        zp.fin = ff.fin;
                        ff = zp;
                    }
                } else if fn_node.op == OpCode::Xor && w.bits() <= 64 && w.bits() > 1 {
                    let xor_pair = match (cx.const_val(fn_node.a), cx.const_val(fn_node.b)) {
                        (None, Some(k)) => Some((fn_node.a, k)),
                        (Some(k), None) => Some((fn_node.b, k)),
                        _ => None,
                    };
                    if let Some((b_id, k_bv)) = xor_pair {
                        let mask = u64::MAX >> (64 - w.bits());
                        let high_mask = mask & !1u64;
                        let (kw, bfin) = super::known_words(r, cx, b_id)?;
                        if atom0 == f
                            && coef0 == one
                            && kw.is_some_and(|[z, _]| (z & high_mask) == high_mask)
                        {
                            let coef = if k_bv.bit(0) == Some(true) {
                                BitVec::ones(w)
                            } else {
                                one
                            };
                            let mut xb = Form::of(
                                BitVec::bin_unchecked(BinOp::Add, &ff.konst, &k_bv),
                                &[(b_id, coef)],
                            );
                            xb.fin = ff.fin.and(bfin);
                            ff = xb;
                        } else if let Some((v_id, m2, c2)) = unwrap_masked_xor(cx, atom0, mask) {
                            let (vkw, vfin) = if v_id == b_id {
                                (kw, bfin)
                            } else {
                                super::known_words(r, cx, v_id)?
                            };
                            let (kz, ko) = vkw.map_or((0, 0), |[z, o]| (z & mask, o & mask));
                            let known_mask = kz | ko;
                            if let Some(&(canon_id, _, m1, c1)) =
                                all_xor_atoms.iter().find(|&&(aid, vid, m1, c1)| {
                                    if aid >= atom0 || vid != v_id {
                                        return false;
                                    }
                                    let varying =
                                        (!known_mask) & ((m1 ^ m2) | (m1 & m2 & !(c1 ^ c2))) & mask;
                                    varying == 0
                                })
                            {
                                let val1 = ((ko & m1) ^ c1) & mask;
                                let val2 = ((ko & m2) ^ c2) & mask;
                                let sum_u64 = val1.wrapping_add(val2) & mask;
                                let sum_bv = BitVec::wrapping_from_u64(w, sum_u64);
                                let delta = BitVec::bin_unchecked(BinOp::Mul, &coef0, &sum_bv);
                                let neg_coef = BitVec::un_unchecked(UnOp::Neg, &coef0);
                                let mut xp = Form::of(
                                    BitVec::bin_unchecked(BinOp::Add, &ff.konst, &delta),
                                    &[(canon_id, neg_coef)],
                                );
                                xp.fin = ff.fin.and(vfin);
                                ff = xp;
                            } else {
                                fin = fin.and(vfin.unchanged());
                            }
                        }
                    }
                }
            }
            let Some((alpha, base)) = scaled_base(&ff) else {
                affine.push(None);
                continue;
            };
            fin = fin.and(ff.fin);
            let other = alpha != one || !ff.konst.is_zero();
            let at = match bases.iter().position(|b| b.terms == base) {
                Some(at) => at,
                None => {
                    bases.push(Base {
                        terms: base,
                        products: 0,
                        other: false,
                    });
                    bases.len() - 1
                }
            };
            let first = !affine.iter().any(|x| x.is_some_and(|(b, ..)| b == at));
            bases[at].products += u32::from(first);
            bases[at].other |= other;
            affine.push(Some((at, alpha, ff.konst)));
        }
        products.push(Some(Multiplied {
            konst: c,
            factors,
            affine,
        }));
    }
    // The value most products have a factor over (the first met among equals).
    let Some(at) = (0..bases.len())
        .filter(|&i| bases[i].products >= 2 && bases[i].other)
        .max_by_key(|&i| (bases[i].products, core::cmp::Reverse(i)))
    else {
        return Ok(None);
    };
    let before = cx.len() as u32;
    let base = emit(r, cx, &Form::of(BitVec::zero(w), &bases[at].terms))?;
    // `base · scaled + offset`: the cofactors by their factors' scales, and by their offsets
    // with the terms that have no factor over the value.
    let mut scaled = Form::of(BitVec::zero(w), &[]);
    let mut offset = Form::of(form.konst, &[]);
    for (p, &(term, k)) in products.into_iter().zip(&form.terms) {
        let split = p.and_then(|p| {
            let j = (p.affine.iter()).position(|a| a.is_some_and(|(b, ..)| b == at))?;
            let (_, alpha, beta) = p.affine[j]?;
            Some((p.konst, p.factors, j, alpha, beta))
        });
        let Some((c, factors, j, alpha, beta)) = split else {
            offset = offset.add(&Form::of(BitVec::zero(w), &[(term, k)]));
            continue;
        };
        let mut rest: Option<u32> = None;
        for (i, &f) in factors.iter().enumerate() {
            if i == j {
                continue;
            }
            rest = Some(match rest {
                None => f,
                Some(a) => r.build(cx, |cx| cx.c_bin(BinOp::Mul, a, f))?,
            });
        }
        let Some(rest) = rest else {
            super::discard(r, cx, before);
            return Ok(None);
        };
        let g = form_of(r, cx, rest)?;
        let k = BitVec::bin_unchecked(BinOp::Mul, &k, &c);
        scaled = scaled.add(&g.scale(&BitVec::bin_unchecked(BinOp::Mul, &k, &alpha)));
        offset = offset.add(&g.scale(&BitVec::bin_unchecked(BinOp::Mul, &k, &beta)));
    }
    fin = fin.and(scaled.fin).and(offset.fin);
    let mut simplified = |r: &mut Runner<'_, '_>, cx: &mut Context, f: &Form| {
        let e = emit(r, cx, f)?;
        if f.terms.is_empty() {
            return Ok::<u32, Stop>(e);
        }
        Ok(part(r, cx, e)?.unwrap_or(e))
    };
    let a = simplified(r, cx, &scaled)?;
    let b = simplified(r, cx, &offset)?;
    // `base · a + b`, as one sum: a cofactor sum that is a constant scales `base`, whose
    // terms then meet the ones of `b`.
    let product = match cx.const_val(a) {
        Some(c) => form_of(r, cx, base)?.scale(&c),
        None => {
            let m = r.build(cx, |cx| cx.c_bin(BinOp::Mul, base, a))?;
            form_of(r, cx, m)?
        }
    };
    let total = product.add(&form_of(r, cx, b)?);
    fin = fin.and(total.fin);
    let e = emit(r, cx, &total)?;
    let mut stops = Vec::new();
    let mut seen = crate::hash::IdMap::<u32, ()>::default();
    let mut todo = vec![e];
    while let Some(i) = todo.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if i < before {
            stops.push(i);
        } else {
            todo.extend(cx.node(i).children());
        }
    }
    finish(r, cx, PassKind::Mba, n, e, before, &stops, fin).map(Some)
}

/// The atoms of `e`'s bitwise/shift/slice part, sorted: the operands under its `& | ^ ~`,
/// constant shifts/rotations, and slices/extensions that are not themselves such wrappers
/// (constants aside), or `e` itself when it is none of them; `None` past a few hundred nodes.
#[cfg(feature = "mba")]
fn bitwise_atoms(cx: &Context, e: u32) -> Option<Vec<u32>> {
    const MAX_SEEN: usize = 512;
    let wrapper = |cx: &Context, n: &Node| match n.op {
        OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not => true,
        OpCode::Extract | OpCode::Zext | OpCode::Sext => true,
        OpCode::Shl | OpCode::LShr | OpCode::AShr | OpCode::RotL | OpCode::RotR => cx.is_const(n.b),
        _ => false,
    };
    if !wrapper(cx, &cx.node(e)) {
        return Some(vec![e]);
    }
    let mut seen = super::Lease::new(cx.len());
    let mut met = 0usize;
    let mut out = Vec::new();
    let mut todo = vec![e];
    while let Some(i) = todo.pop() {
        if seen.insert(i, 0) {
            continue;
        }
        met += 1;
        if met > MAX_SEEN {
            return None;
        }
        let node = cx.node(i);
        if wrapper(cx, &node) {
            todo.extend(node.children());
        } else if node.op != OpCode::Const {
            out.push(i);
        }
    }
    out.sort_unstable();
    out.dedup();
    Some(out)
}

/// the sum `n` with terms that spell an affine/linear sum `A` its bitwise/shift parts read as
/// an atom (`2 (A & k) − x·x − y` where `A = x·x + y`, or `(s & m) + ... − (x << k)` where
/// `s = (x << k) + c` or `u = a·x + c`) written over `A` itself, then simplified by `part`
/// (the MBA phase): an atom and its expansion are otherwise unrelated to the solver. `None`
/// when no such sum is spelled out.
#[cfg(feature = "mba")]
pub(super) fn by_sums(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    part: &mut impl FnMut(&mut Runner<'_, '_>, &mut Context, u32) -> Result<Option<u32>, Stop>,
) -> Result<Option<Step>, Stop> {
    use crate::facts::known::{bv_lshr, low_mask, trailing_zeros};
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let form = form_of(r, cx, n)?;
    let mut sums: Vec<u32> = Vec::new();
    for &(t, _) in &form.terms {
        let tn = cx.node(t);
        if !matches!(
            tn.op,
            OpCode::And
                | OpCode::Or
                | OpCode::Xor
                | OpCode::LShr
                | OpCode::AShr
                | OpCode::RotL
                | OpCode::RotR
                | OpCode::Extract
                | OpCode::Zext
                | OpCode::Sext
        ) {
            continue;
        }
        for a in bitwise_atoms(cx, t).unwrap_or_default() {
            if matches!(
                cx.node(a).op,
                OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Shl
            ) && !sums.contains(&a)
            {
                sums.push(a);
            }
        }
    }
    let w = form.konst.width();
    let wb = u32::from(w.bits());
    let one = BitVec::one(w);
    let mut konst = form.konst;
    let mut terms = form.terms.clone();
    let mut changed = false;
    for a in sums {
        if cx.width_of(a) != w {
            continue;
        }
        let fa = form_of(r, cx, a)?;
        if fa.terms.is_empty()
            || (fa.terms.len() == 1 && fa.terms[0].1 == one)
            || (fa.terms.len() == 1 && fa.terms[0].0 == a)
        {
            continue;
        }
        let coeff = |terms: &[(u32, BitVec)], atom: u32| {
            terms
                .binary_search_by_key(&atom, |t| t.0)
                .ok()
                .map(|i| terms[i].1)
        };
        // Pick the term of `fa` with the fewest trailing zeros to solve `c · k₀ ≡ c₀ (mod 2^W)`.
        let Some(&(t0, ref k0)) = fa.terms.iter().min_by_key(|(_, k)| trailing_zeros(k)) else {
            continue;
        };
        let Some(c0) = coeff(&terms, t0) else {
            continue;
        };
        let tz0 = trailing_zeros(k0);
        if tz0 >= wb || trailing_zeros(&c0) < tz0 {
            continue;
        }
        let odd0 = bv_lshr(k0, tz0);
        let Some(inv0) = crate::invert::mul_inverse(&odd0) else {
            continue;
        };
        let mut c = BitVec::bin_unchecked(BinOp::Mul, &bv_lshr(&c0, tz0), &inv0);
        let prec = wb - tz0;
        if prec < wb {
            let m = low_mask(w, prec);
            c = crate::facts::known::bv_and(&c, &m);
            if c.bit(prec as u16 - 1) == Some(true) {
                let hi = crate::facts::known::bv_not(&m);
                c = crate::facts::known::bv_or(&c, &hi);
            }
        }
        if c.is_zero() {
            continue;
        }
        let scaled = |k: &BitVec| BitVec::bin_unchecked(BinOp::Mul, &c, k);
        if !fa
            .terms
            .iter()
            .all(|(t, k)| coeff(&terms, *t) == Some(scaled(k)))
        {
            continue;
        }
        // `c·Σ` is `c·A − c·kA`.
        let mut rest: Vec<(u32, BitVec)> = terms
            .iter()
            .filter(|(t, _)| fa.terms.binary_search_by_key(t, |x| x.0).is_err())
            .copied()
            .collect();
        if let Some(slot) = rest.iter_mut().find(|(t, _)| *t == a) {
            slot.1 = BitVec::bin_unchecked(BinOp::Add, &slot.1, &c);
            rest.retain(|(_, k)| !k.is_zero());
        } else {
            rest.push((a, c));
        }
        konst = BitVec::bin_unchecked(BinOp::Sub, &konst, &scaled(&fa.konst));
        let f = Form::of(konst, &rest);
        terms = f.terms.clone();
        konst = f.konst;
        changed = true;
    }
    if !changed {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let s = emit(r, cx, &Form::of(konst, &terms))?;
    // Whole; or, where that is no simpler, a group of its terms at a time, the sums still
    // atoms (`A + p·q + B − (A & B)` with `A` a sum of products: the whole is a polynomial over
    // what `A` is made of, the group `A + B − (A & B)` is `A | B` over two values).
    let e = match part(r, cx, s)? {
        Some(e) => e,
        None => {
            // (The whole sum is retired first: what it built would count as readers of the
            // groups' nodes.)
            super::discard(r, cx, before);
            match grouped(r, cx, &konst, &terms, form.fin, part)? {
                Some((total, _)) => emit(r, cx, &total)?,
                None => emit(r, cx, &Form::of(konst, &terms))?,
            }
        }
    };
    let mut stops = Vec::new();
    let mut seen = crate::hash::IdMap::<u32, ()>::default();
    let mut todo = vec![e];
    while let Some(i) = todo.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if i < before {
            stops.push(i);
        } else {
            todo.extend(cx.node(i).children());
        }
    }
    finish(r, cx, PassKind::Mba, n, e, before, &stops, form.fin).map(Some)
}

/// Merges linear terms `c1·zext<W>(x:k)` (or `c1·sext<W>(x:k)`) paired with one or more
/// sign-bit-dependent terms (`select(sign(x), K_neg, K_pos)`, `zext<W>(sign(x))`, or
/// `sext<W>(sign(x))`) whenever their combined sign-bit step matches `−c1·2^k` (for `zext -> sext`)
/// or `+c1·2^k` (for `sext -> zext`) modulo `2^W`:
/// `c1·zext(x) + Σ c_j·(k_pos_j + (k_neg_j − k_pos_j)·sign(x)) == c1·sext(x) + Σ c_j·k_pos_j`.
fn merge_sext_pairs(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    form: &Form,
) -> Result<Option<Step>, Stop> {
    if form.terms.len() < 2 {
        return Ok(None);
    }
    let w = form.konst.width();
    let wb = w.bits();
    let sign_atom = |id: u32| -> Option<(u32, u16, BitVec, BitVec)> {
        let sn = cx.node(id);
        match sn.op {
            OpCode::Select => {
                let (kt, kf) = (cx.const_val(sn.b)?, cx.const_val(sn.c)?);
                let (word, bit, neg) = crate::expr::field::bit_literal(cx, sn.a);
                let (k_neg, k_pos) = if neg { (kt, kf) } else { (kf, kt) };
                Some((word, bit, k_neg, k_pos))
            }
            OpCode::Zext if cx.wid(sn.a) == 1 => {
                let (word, bit, neg) = crate::expr::field::bit_literal(cx, sn.a);
                let (zero, one) = (BitVec::zero(w), BitVec::one(w));
                let (k_neg, k_pos) = if neg { (one, zero) } else { (zero, one) };
                Some((word, bit, k_neg, k_pos))
            }
            OpCode::Sext if cx.wid(sn.a) == 1 => {
                let (word, bit, neg) = crate::expr::field::bit_literal(cx, sn.a);
                let (zero, ones) = (BitVec::zero(w), BitVec::ones(w));
                let (k_neg, k_pos) = if neg { (ones, zero) } else { (zero, ones) };
                Some((word, bit, k_neg, k_pos))
            }
            _ => None,
        }
    };
    let sign_terms: Vec<Option<(u32, u16, BitVec, BitVec)>> =
        form.terms.iter().map(|&(t, _)| sign_atom(t)).collect();
    let has_sign = sign_terms.iter().any(Option::is_some);
    let mut consumed = vec![false; form.terms.len()];
    let mut replacements: Vec<(bool, u32, BitVec)> = Vec::new();
    let mut new_konst = form.konst;
    let mut merged_pair = false;
    if has_sign {
        for (i, &(ext_id, c1)) in form.terms.iter().enumerate() {
            if consumed[i] {
                continue;
            }
            let en = cx.node(ext_id);
            let to_sext = match en.op {
                OpCode::Zext => true,
                OpCode::Sext => false,
                _ => continue,
            };
            let x = en.a;
            let k = cx.wid(x);
            if k < 2 || k >= wb {
                continue;
            }
            let (sign_word, sign_bit) = {
                let xn = cx.node(x);
                if xn.op == OpCode::Extract {
                    (xn.a, xn.b as u16 + k - 1)
                } else {
                    (x, k - 1)
                }
            };
            let mut matched_js: Vec<usize> = Vec::new();
            let mut total_step = BitVec::zero(w);
            let mut total_base = BitVec::zero(w);
            for (j, st) in sign_terms.iter().enumerate() {
                if j == i || consumed[j] {
                    continue;
                }
                let Some((word, bit, k_neg, k_pos)) = st else {
                    continue;
                };
                let matches_sign =
                    (*word == sign_word && *bit == sign_bit) || (*word == ext_id && *bit == k - 1);
                if !matches_sign {
                    continue;
                }
                let c2 = form.terms[j].1;
                let diff = BitVec::bin_unchecked(BinOp::Sub, k_neg, k_pos);
                let step_j = BitVec::bin_unchecked(BinOp::Mul, &c2, &diff);
                let base_j = BitVec::bin_unchecked(BinOp::Mul, &c2, k_pos);
                total_step = BitVec::bin_unchecked(BinOp::Add, &total_step, &step_j);
                total_base = BitVec::bin_unchecked(BinOp::Add, &total_base, &base_j);
                matched_js.push(j);
            }
            if matched_js.is_empty() {
                continue;
            }
            r.meter.charge(Counter::PassWork, matched_js.len() as u64)?;
            let neg_two_k = crate::facts::known::high_mask(w, u32::from(wb - k));
            let scaled = BitVec::bin_unchecked(BinOp::Mul, &c1, &neg_two_k);
            let want = if to_sext {
                scaled
            } else {
                BitVec::un_unchecked(UnOp::Neg, &scaled)
            };
            if total_step == want {
                consumed[i] = true;
                for j in matched_js {
                    consumed[j] = true;
                }
                new_konst = BitVec::bin_unchecked(BinOp::Add, &new_konst, &total_base);
                replacements.push((to_sext, x, c1));
                merged_pair = true;
            }
        }
    }
    // Bias-XOR sign extension inside linear sums:
    // `zext<W>(x:k) ^ (+2^(k-1)) == sext<W>(x:k) + 2^(k-1)` and
    // `zext<W>(x:k) ^ (-2^(k-1)) == sext<W>(x:k) - 2^(k-1)` (`2 <= k < W`).
    // Absorbing the `±2^(k-1)` bias into `form.konst` eliminates the `^` and `zext`.
    for (i, &(atom, c1)) in form.terms.iter().enumerate() {
        if consumed[i] {
            continue;
        }
        let an = cx.node(atom);
        if an.op != OpCode::Xor {
            continue;
        }
        let Some((z_id, k_bv)) = (match (cx.const_val(an.a), cx.const_val(an.b)) {
            (None, Some(k)) => Some((an.a, k)),
            (Some(k), None) => Some((an.b, k)),
            _ => None,
        }) else {
            continue;
        };
        let zn = cx.node(z_id);
        if zn.op != OpCode::Zext {
            continue;
        }
        let x = zn.a;
        let k = cx.wid(x);
        if k < 2 || k >= wb {
            continue;
        }
        let h_bv = crate::facts::known::bv_shl(&BitVec::one(w), u32::from(k - 1));
        let neg_h_bv = BitVec::un_unchecked(UnOp::Neg, &h_bv);
        let bias = if k_bv == h_bv {
            h_bv
        } else if k_bv == neg_h_bv {
            neg_h_bv
        } else {
            continue;
        };
        let delta = BitVec::bin_unchecked(BinOp::Mul, &c1, &bias);
        consumed[i] = true;
        new_konst = BitVec::bin_unchecked(BinOp::Add, &new_konst, &delta);
        replacements.push((true, x, c1));
    }
    if replacements.is_empty() {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let mut new_terms: Vec<(u32, BitVec)> = Vec::with_capacity(form.terms.len());
    let mut stops: Vec<u32> = Vec::with_capacity(form.terms.len());
    for (idx, &(t, c)) in form.terms.iter().enumerate() {
        if !consumed[idx] {
            new_terms.push((t, c));
            stops.push(t);
        }
    }
    for (to_sext, x, c1) in replacements {
        let ext = r.build(cx, |cx| {
            if to_sext {
                cx.c_sext(x, wb)
            } else {
                cx.c_zext(x, wb)
            }
        })?;
        new_terms.push((ext, c1));
        if x < before && !cx.is_const(x) {
            stops.push(x);
        }
    }
    stops.sort_unstable();
    stops.dedup();
    let mut new_form = Form::of(new_konst, &new_terms);
    new_form.fin = form.fin;
    let e = emit(r, cx, &new_form)?;
    super::finish_with(
        r,
        cx,
        PassKind::Linear,
        n,
        e,
        before,
        &stops,
        form.fin,
        merged_pair,
    )
    .map(Some)
}

#[cfg(all(test, feature = "prove"))]
mod extra_tests {
    use crate::{Context, ParseOptions, Width};

    #[test]
    fn linear_additive_select_neg_mul_and_subset_sub() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        for text in [
            // Pattern 1: select(a, s + k, s) == s + select(a, k, 0)
            "let s = select(b == 0, 100:64, 0); select(a == 0, s + 42, s) == s + select(a == 0, 42:64, 0)",
            // Pattern 2 with complementary sign comparisons (<s 0 vs 0 <=s)
            "select(a == 0, select(x <s 0, 15:64, 10), select(0 <=s x, 0:64, 5)) == select(a == 0, 10:64, 0) + select(x <s 0, 5:64, 0)",
            // Pattern 3 with non-zero konst (~x) and an even multiplier on one arm
            "select(c == 0, ~x * 7 + y * 7, ~x * 4 + y * 4) == (~x + y) * select(c == 0, 7:64, 4)",
            // Neg(Mul(Neg(x), y)) -> x * y
            "-((-x) * y) == x * y",
            // Syntactic bitwise subset subtraction: (a | b) - (c & b) == (a | b) ^ (c & b)
            "(a | b) - (c & b) == (a | b) ^ (c & b)",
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
    fn linear_rejects_unsound_select_and_subset_sub() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        for text in [
            // Pattern 2 with non-additive table (c11 != c10 + c01)
            "select(a == 0, select(b == 0, 16:64, 10), select(b == 0, 5:64, 0)) == select(a == 0, 10:64, 0) + select(b == 0, 5:64, 0)",
            // Pattern 3 with mismatched constant term
            "select(c == 0, ~x * 7 + y * 7 + 1, ~x * 4 + y * 4) == (~x + y) * select(c == 0, 7:64, 4)",
            // Non-subset subtraction is NOT xor
            "(a | b) - (c & d) == (a | b) ^ (c & d)",
            // Mismatched sign-extension step must NOT fold to sext
            "zext<32>(v:8) * 33 + select(v <u -128, 0x95e2362:32, 0x95e2360) * 8448 == sext<32>(v) * 33 + 0x95e2362 * 8448",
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
    fn linear_merges_offset_shifted_sext_selects() {
        use crate::engine::{Budget, Engine, Run, Strategy};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        let o32 = ParseOptions::width(Width::W32);

        for (input, forbidden) in [
            (
                "(select(v:8 <u -128, 0x95e2362:32, 0x95e2361) << 8) + 0xa1dc9e00",
                "0x95e2362",
            ),
            (
                "zext<32>(v:8) + select(v <u -128, 0x5e236200:32, 0x5e236100) + 0xa1dc9e00",
                "select",
            ),
            (
                "zext<32>(v:8) * 33 + select(v <u -128, 0x95e2362:32, 0x95e2361) * 8448",
                "select",
            ),
            (
                "let %0 = (zext<32>(v231:8) | select(-128 <=u v231, 0x5e236100:32, 0x5e236200)) + 0xa1dc9e00; \
                 let %1 = (zext<32>(v142:8) ^ 213) + select(-128 <=u v142, 0x40612fd5:32, 0xbf9ed0d5) + 0x7fffff2b ^ 0xbf9ed0d5; \
                 let %2 = select(-128 <=u v239:8, 0x95e2361:32, 0x95e2362); \
                 let %3 = zext<32>(v239); \
                 let %4 = sext<32>(v258:8); \
                 let %5 = zext<32>(v290:8) | -128; \
                 (((%0 + (%1 * 0x1003f + 0x80000000)) * 0x1003f + (%2 << 8 | %3)) * 0x1003f + %4 + 0x734ae200) * 0x1003f + %5 ^ \
                 %3 * 1089 + %1 * 0x121881 + %0 * 35937 + %2 * 0x44100 + %5 + %4 * 33 + 0x137b1e25",
                "select",
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(input, &o32).unwrap();
            let (out, deriv) = engine
                .derive(
                    &mut cx,
                    e,
                    Run::default().with_per_call(Budget::fuel(1 << 16)),
                )
                .unwrap();
            let rendered = cx.display(out.expr).to_string();
            assert!(
                !rendered.contains(forbidden),
                "expected `{forbidden}` eliminated for `{input}`, got: {rendered}"
            );
            let rep = deriv.check(&cfg).unwrap();
            assert!(
                rep.certified() && rep.unproved.is_empty(),
                "{input}: {rep:?}"
            );
        }

        // Full 0x180133390 DJB2 hash expressions (`ace7771886991fea`, `648e83230a553809`):
        // all obfuscated `sext<32>(v:8)` selects (`0x5e236200` / `0x95e2362` / `0x40612fd5`)
        // must vanish and the DAG must shrink dramatically.
        for (label, input) in [
            (
                "ace7771886991fea",
                "let %0 = select(v802:8 <u -128, 0x95e2362:32, 0x95e2361);\n\
                 let %1 = (%0 << 8) + 0xa1dc9e00;\n\
                 let %2 = zext<32>(v239:8);\n\
                 let %3 = (zext<32>(v142:8) ^ 213) + select(-128 <=u v142, 0x40612fd5:32, 0xbf9ed0d5) + 0x7fffff2b ^ 0xbf9ed0d5;\n\
                 let %4 = (zext<32>(v231:8) | select(-128 <=u v231, 0x5e236100:32, 0x5e236200)) + 0xa1dc9e00;\n\
                 let %5 = select(-128 <=u v239, 0x95e2361:32, 0x95e2362);\n\
                 let %6 = zext<32>(v290:8) | select(v290 <u -128, 0x5e236200:32, 0x5e236100);\n\
                 let %7 = %6 + 0xa1dc9e00;\n\
                 let %8 = (zext<32>(v390:8) - 128 & 255) - 128;\n\
                 let %9 = zext<32>(v798:8) ^ select(v798 <u -128, 0:32, -256);\n\
                 let %10 = sext<32>(v258:8);\n\
                 let %11 = %2 * 0x2431020 + %3 * 0x9f479820 + %4 * 0x4aa51420 + %5 * 0x43102000 + %7 * 34848 + %8 * 1056 + (%9 << 5) + %10 * 0x118c20 + 0xd7676ca0;\n\
                 let %12 = %1 & %11;\n\
                 let %13 = zext<32>(v1875:8);\n\
                 let %14 = select(v1875 <u -128, 0x5e236200:32, 0x5e236100);\n\
                 let %15 = select(v1871:8 <u -128, 0x95e2362:32, 0x95e2361);\n\
                 let %16 = zext<32>(v1871);\n\
                 let %17 = zext<32>(v1055:8) | select(-128 <=u v1055, 0x5e236100:32, 0x5e236200);\n\
                 let %18 = zext<32>(v1047:8) | select(-128 <=u v1047, 0x5e236100:32, 0x5e236200);\n\
                 let %19 = (zext<32>(v1043:8) - 128 & 255) - 128;\n\
                 let %20 = select(v1059:8 <u -128, 0x95e2362:32, 0x95e2361);\n\
                 let %21 = zext<32>(v1059);\n\
                 let %22 = (zext<32>(v1051:8) - 128 & 255) - 128;\n\
                 let %23 = zext<32>(v802);\n\
                 let %24 = zext<32>(v806:8);\n\
                 let %25 = select(v806 <u -128, 0x95e2362:32, 0x95e2361);\n\
                 let %26 = zext<32>(v1879:8);\n\
                 let %27 = sext<32>(-128 <=u v1879) << 8;\n\
                 zext<64>((((%12 & 0x3fffff00) - (%11 & 255) - (%11 & 0x3fffff00) - (%1 & 0x3fffff00) - %12) * 0x2e0e3bfc + %13 + %14 + %15 * 8448 + %16 * 33 + %17 * 1089 + %18 * 0x121881 + %19 * 0x25528a1 - %20 * 0x5c33f00 + %21 * 0x4cfa3cc1 - %2 * 0x744486df + %3 * 0x687e4561 + %4 * 0x32a9d41 - %5 * 0x4486df00 - %6 * 0x7d67431f - %8 * 0x7febdb3f - %9 * 0x3a2def5f - %10 * 0x2a4fa6ff + %22 * 35937 + %23 * 0x747c7101 - %0 * 0x75530300 - %24 * 0x13be2b1f + %25 * 0x41d4e100) * 33 + %26 + %27 + 0x191ab325 ^ ((((%22 + ((%19 + (((((%8 + (%7 + (((%4 + (%3 * 0x1003f + 0x80000000)) * 0x1003f + (%5 << 8 | %2)) * 0x1003f + %10 + 0x734ae200) * 0x1003f) * 0x1003f) * 0x1003f + %9) * 0x1003f + (%1 | %23)) * 0x1003f + %24 + (%25 << 8)) * 0x1003f + (%20 << 8 | %21) + 0x734ae200) * 0x1003f + 0x734ae200) * 0x1003f + %18 + 0xa1dc9e00) * 0x1003f) * 0x1003f + %17 + 0xa1dc9e00) * 0x1003f + (%15 << 8 | %16)) * 0x1003f + (%13 | %14) + 0x734ae200) * 0x1003f + (%27 | %26) + 0x734ae200) | 0x1100000000",
            ),
            (
                "648e83230a553809",
                "let %0 = zext<32>(v239:8);\n\
                 let %1 = (zext<32>(v142:8) ^ 213) + select(-128 <=u v142, 0x40612fd5:32, 0xbf9ed0d5) + 0x7fffff2b ^ 0x3f9ed0d5;\n\
                 let %2 = (zext<32>(v231:8) | select(-128 <=u v231, 0x5e236100:32, 0x5e236200)) + 0xa1dc9e00;\n\
                 let %3 = select(-128 <=u v239, 0x95e2361:32, 0x95e2362);\n\
                 let %4 = zext<32>(v290:8) | select(v290 <u -128, 0x5e236200:32, 0x5e236100);\n\
                 let %5 = %4 + 0xa1dc9e00;\n\
                 let %6 = (zext<32>(v390:8) - 128 & 255) - 128;\n\
                 let %7 = zext<32>(v798:8) ^ select(v798 <u -128, 0:32, -256);\n\
                 let %8 = sext<32>(v258:8);\n\
                 let %9 = %0 * 0x2431020 + %1 * 0x9f479820 + %2 * 0x4aa51420 + %3 * 0x43102000 + %5 * 34848 + %6 * 1056 + (%7 << 5) + %8 * 0x118c20 + 0xd7676ca0;\n\
                 let %10 = select(v802:8 <u -128, 0x95e2362:32, 0x95e2361);\n\
                 let %11 = (%10 << 8) + 0xa1dc9e00;\n\
                 let %12 = %9 & %11;\n\
                 let %13 = zext<32>(v1875:8);\n\
                 let %14 = select(v1875 <u -128, 0x5e236200:32, 0x5e236100);\n\
                 let %15 = select(v1871:8 <u -128, 0x95e2362:32, 0x95e2361);\n\
                 let %16 = zext<32>(v1871);\n\
                 let %17 = zext<32>(v1055:8) | select(-128 <=u v1055, 0x5e236100:32, 0x5e236200);\n\
                 let %18 = zext<32>(v1047:8) | select(-128 <=u v1047, 0x5e236100:32, 0x5e236200);\n\
                 let %19 = (zext<32>(v1043:8) - 128 & 255) - 128;\n\
                 let %20 = select(v1059:8 <u -128, 0x95e2362:32, 0x95e2361);\n\
                 let %21 = zext<32>(v1059);\n\
                 let %22 = (zext<32>(v1051:8) - 128 & 255) - 128;\n\
                 let %23 = zext<32>(v802);\n\
                 let %24 = zext<32>(v806:8);\n\
                 let %25 = select(v806 <u -128, 0x95e2362:32, 0x95e2361);\n\
                 zext<64>(~(((%12 & 0x3fffff00) - (%9 & 255) - (%9 & 0x3fffff00) - (%11 & 0x3fffff00) - %12) * 0xd1f1c404 - %13 - %14 - %15 * 8448 - %16 * 33 - %17 * 1089 - %18 * 0x121881 - %19 * 0x25528a1 + %20 * 0x5c33f00 - %21 * 0x4cfa3cc1 + %0 * 0x744486df - %1 * 0x687e4561 - %2 * 0x32a9d41 + %3 * 0x4486df00 + %4 * 0x7d67431f + %6 * 0x7febdb3f + %7 * 0x3a2def5f + %8 * 0x2a4fa6ff - %22 * 35937 - %23 * 0x747c7101 + %10 * 0x75530300 + %24 * 0x13be2b1f - %25 * 0x41d4e100 + 0x50b19d7a ^ (((%22 + ((%19 + (((((%6 + (%5 + (((%2 + %1 * 0x1003f) * 0x1003f + (%3 << 8 | %0)) * 0x1003f + %8 + 0x734ae200) * 0x1003f) * 0x1003f) * 0x1003f + %7) * 0x1003f + (%11 | %23)) * 0x1003f + %24 + (%25 << 8)) * 0x1003f + (%20 << 8 | %21) + 0x734ae200) * 0x1003f + 0x734ae200) * 0x1003f + %18) * 0x1003f + 0x734ae200) * 0x1003f + %17) * 0x1003f + (%15 << 8 | %16) + 0x734ae200) * 0x1003f + (%13 | %14) + 0x15278000)) | 0x1100000000",
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(input, &o32).unwrap();
            let crate::Bounded::Exact(before_nodes) = cx.dag_size(&[e], 10_000).unwrap() else {
                panic!("exact dag size expected");
            };
            let out = engine
                .run(
                    &mut cx,
                    &[e],
                    Run::default().with_per_call(Budget::fuel(200_000)),
                )
                .unwrap();
            let simplified = out.roots[0].expr;
            let crate::Bounded::Exact(after_nodes) = cx.dag_size(&[simplified], 10_000).unwrap()
            else {
                panic!("exact dag size expected");
            };
            let rendered = cx.display(simplified).to_string();
            for bad in [
                "0x5e236200",
                "0x5e236100",
                "0x95e2362",
                "0x95e2361",
                "0x40612fd5",
                "select",
            ] {
                assert!(
                    !rendered.contains(bad),
                    "[{label}] unexpected `{bad}` left in output ({before_nodes} -> {after_nodes}):\n{rendered}"
                );
            }
            assert!(
                after_nodes * 2 < before_nodes + 30,
                "[{label}] expected dramatic shrink, got {before_nodes} -> {after_nodes}"
            );
        }
    }

    #[test]
    fn linear_cancels_constant_across_nested_select() {
        use crate::engine::{Budget, Engine, Run, Strategy};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        let o64 = ParseOptions::width(Width::W64);

        for (src, expected) in [
            (
                "select(c1:1, select(c2:1, 0x100:64, x + 0x100), y + 0x100) - 0x100",
                "select(c1, select(c2, 0, x), y)",
            ),
            (
                "select(c1:1, select(c2:1, 0xcd7bd77855029425:64, x + 0xcd7bd77855029425), y + 0xcd7bd77855029425) + 0x32842887aafd6bdb",
                "select(c1, select(c2, 0, x), y)",
            ),
            (
                "select(c1:1, x - 0x42, select(c2:1, 0x42 - y, -0x42)) + 0x42",
                "select(c1, x, select(c2, 132 - y, 0))",
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(src, &o64).unwrap();
            let (out, deriv) = engine
                .derive(
                    &mut cx,
                    e,
                    Run::default().with_per_call(Budget::fuel(1 << 14)),
                )
                .unwrap();
            assert_eq!(cx.display(out.expr).to_string(), expected, "input: {src}");
            let rep = deriv.check(&cfg).unwrap();
            assert!(rep.certified() && rep.unproved.is_empty(), "{src}: {rep:?}");
        }
    }
}
