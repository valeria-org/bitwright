//! Products and divisions as unknown bits.
//!
//! A complete multiplier or divider of wide words is most of a circuit, and most questions
//! turn on little of it: a bound, the low bits, a quotient that is zero. So a wide product or
//! division starts as a *record*: its operands' bits, and fresh inputs of the circuit for its
//! outputs. A search over that circuit asks less than the question, so a proof in it is a
//! proof. A candidate it finds is first evaluated on the question itself; if it is no model,
//! some record's outputs are not what its operands make, and each such record is told a fact
//! ([`facts`]): a statement true of every pair of operands that the candidate breaks. The
//! facts of a record end with its complete circuit, so the search ends.
//!
//! This is abstraction and refinement as in Niemetz, Preiner and Zohar, "Scalable Bit-Blasting
//! with Abstractions" (CAV 2024).
//!
//! Everything else that reads the circuit has to know that these inputs are not free.
//! [`Records::simulate`] gives them the values their operands make; nothing but a model
//! checked on the question answers that it can fail.

mod facts;
#[cfg(test)]
mod tests;

use super::Unknown;
use super::aig::{Aig, Cnf, FALSE, L, TRUE};
use super::blast::{self, Bits};
use super::sat::{Backend, Lit};
use crate::expr::OpCode;
use crate::facts::known::{bv_lshr, trailing_zeros};
use crate::hash::IdMap;
use crate::ops::BinOp;
use crate::{BitVec, Width};
use facts::{Kind, Op, Step, Told, Values};

/// The operations a record can stand for, or for a part of, in the masks of expressions.
pub(crate) const OPS_MASK: u128 = 1 << OpCode::Mul as u8
    | 1 << OpCode::UMulHi as u8
    | 1 << OpCode::SMulHi as u8
    | 1 << OpCode::UDiv as u8
    | 1 << OpCode::URem as u8
    | 1 << OpCode::SDiv as u8
    | 1 << OpCode::SRem as u8
    | 1 << OpCode::FMul as u8
    | 1 << OpCode::FDiv as u8
    | 1 << OpCode::FFma as u8;

/// The widest record (the widest word there is).
const MAX_WIDTH: usize = 512;

/// An operation whose outputs are inputs of the circuit.
#[derive(Debug)]
struct Record {
    kind: Kind,
    a: Bits,
    b: Bits,
    out: Bits,
    rem: Bits,
    told: Told,
    /// Nothing is left to be told.
    exact: bool,
}

/// Which operations become records.
#[derive(Copy, Clone, Debug)]
pub(crate) struct Floor {
    /// The one-bit additions of the smallest circuit left out.
    pub(crate) cells: usize,
    /// Whether that goes for products and divisions by constants too.
    pub(crate) constants: bool,
}

impl Floor {
    /// For a search that refines. (Measured on 145 queries with wide arithmetic at 10 s: a
    /// floor of 500 solves 90, of 250 as many as 88, of 1000 only 82. A product of binary32
    /// significands has 576 cells, one of 32-bit words 528.)
    pub(crate) const SEARCH: Floor = Floor {
        cells: 500,
        constants: true,
    };

    /// For a short trial that never refines: an operation by a constant is seldom what the
    /// question does not depend on.
    pub(super) const TRIAL: Floor = Floor {
        cells: 250,
        constants: false,
    };

    /// Whether an operation of so many cells, by a constant or not, becomes a record.
    fn admits(self, cells: usize, constant: bool) -> bool {
        cells >= self.cells && (self.constants || !constant)
    }
}

/// The operations of a circuit that are not in it.
#[derive(Debug)]
pub(crate) struct Records {
    floor: Floor,
    list: Vec<Record>,
    /// Products by the lowest bits of their factors: the bits of one that is cut lower down
    /// are the low bits of the other.
    products: IdMap<(L, L), Vec<u32>>,
    /// Products that are in the circuit, found the same way: a longer record starts with their
    /// bits, so that no multiplier has to be proved equal to another.
    built: IdMap<(L, L), Vec<Built>>,
    /// How many of `list` are not exact.
    open: usize,
    divisions: IdMap<(Bits, Bits), u32>,
    /// The record an input of the circuit is an output of, and which.
    owner: IdMap<u32, Output>,
}

/// Two factors, without the zeros below them, and their product.
#[derive(Debug)]
struct Built {
    a: Bits,
    b: Bits,
    out: Bits,
}

#[derive(Copy, Clone, Debug)]
struct Output {
    record: u32,
    /// The bit, counted on from the quotient's in a remainder.
    bit: u32,
}

/// The length of `x` without its constant zeros at the top.
fn length(x: &[L]) -> usize {
    x.len() - x.iter().rev().take_while(|&&l| l == FALSE).count()
}

/// The constant zeros at the bottom of `x`.
fn low_zeros(x: &[L]) -> usize {
    x.iter().take_while(|&&l| l == FALSE).count()
}

fn is_constant(x: &[L]) -> bool {
    x.iter().all(|&l| l <= TRUE)
}

/// The rows a product with the constant `x` adds up: the digits that are not zero of its
/// signed binary form with the fewest of them.
fn rows(x: &[L]) -> usize {
    let mut carry = false;
    let mut rows = 0;
    for i in 0..x.len() {
        let bit = (x[i] == TRUE) != carry;
        if bit {
            rows += 1;
            // A run of ones is one subtraction and one addition above it.
            carry = x.get(i + 1) == Some(&TRUE);
        }
    }
    rows
}

/// About how many one-bit additions the product of `a` and `b` takes.
fn product_cells(a: &[L], b: &[L]) -> usize {
    let (la, lb) = (length(a), length(b));
    if is_constant(a) {
        return (rows(a).max(1) - 1) * lb;
    }
    if is_constant(b) {
        return (rows(b).max(1) - 1) * la;
    }
    let w = a.len();
    (0..la).map(|i| lb.min(w - i)).sum()
}

/// The same for a division: a row of the divisor's length for each bit the quotient can have.
fn division_cells(a: &[L], b: &[L]) -> usize {
    // The quotient is shorter by the ones the divisor is known to have.
    let least = b.iter().rposition(|&l| l == TRUE).unwrap_or(0);
    length(a).saturating_sub(least) * length(b)
}

/// The product of `a` and `b`: a record if there are any and it is large enough, else what
/// `exact` builds.
pub(super) fn product(
    records: Option<&mut Records>,
    g: &mut Aig,
    a: &[L],
    b: &[L],
    exact: impl FnOnce(&mut Aig, &[L], &[L]) -> Bits,
) -> Bits {
    let Some(records) = records else {
        return exact(g, a, b);
    };
    if let Some(bits) = records.product(g, a, b) {
        return bits;
    }
    let out = exact(g, a, b);
    if !g.refused_gate() {
        records.remember(a, b, &out);
    }
    out
}

/// The quotient and the remainder of `a` by `b`: of a record if there are any and it is large
/// enough, else built. Zeros at the top of both words are left out, so that one division is
/// one operation however far its words are extended.
pub(super) fn division(
    records: Option<&mut Records>,
    g: &mut Aig,
    a: &[L],
    b: &[L],
) -> (Bits, Bits) {
    let w = a.len();
    let n = length(a).max(length(b)).max(1);
    let (a, b) = (&a[..n], &b[..n]);
    let (mut q, mut r) = match records.and_then(|r| r.division(g, a, b)) {
        Some(qr) => qr,
        None => blast::udivrem(g, a, b),
    };
    if n < w {
        // By zero the quotient is all ones, and the remainder the dividend.
        let by_zero = g.or_all(b) ^ 1;
        q.resize(w, by_zero);
        r.resize(w, FALSE);
    }
    (q, r)
}

/// The high half of the full product, where that is to be a record.
pub(super) fn high_product(
    records: Option<&mut Records>,
    g: &mut Aig,
    a: &[L],
    b: &[L],
    signed: bool,
) -> Option<Bits> {
    let w = a.len();
    let wide = |x: &[L]| {
        let mut x = x.to_vec();
        x.resize(2 * w, FALSE);
        x
    };
    let full = records?.product(g, &wide(a), &wide(b))?;
    let mut high = full[w..].to_vec();
    if signed {
        // A negative operand is 2^w less than it reads: the other is taken off the high half.
        for (x, y) in [(a, b), (b, a)] {
            let off: Bits = y.iter().map(|&l| g.and(l, x[w - 1])).collect();
            high = blast::sub(g, &high, &off);
        }
    }
    Some(high)
}

impl Records {
    pub(crate) fn new(floor: Floor) -> Records {
        Records {
            floor,
            list: Vec::new(),
            products: IdMap::default(),
            built: IdMap::default(),
            open: 0,
            divisions: IdMap::default(),
            owner: IdMap::default(),
        }
    }

    /// None of a circuit started again.
    pub(crate) fn emptied(self) -> Records {
        Records::new(self.floor)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    pub(crate) fn len(&self) -> usize {
        self.list.len()
    }

    /// How many operations are not in the circuit exactly.
    pub(crate) fn open(&self) -> usize {
        self.open
    }

    /// Whether an operation of `which` is not in the circuit exactly.
    pub(crate) fn any_open(&self, which: &[u32]) -> bool {
        which.iter().any(|&k| !self.list[k as usize].exact)
    }

    fn product(&mut self, g: &mut Aig, a: &[L], b: &[L]) -> Option<Bits> {
        let w = a.len();
        // Factors without their constant zeros below and above: what is left is as wide as
        // the product can be.
        let (za, zb) = (low_zeros(a), low_zeros(b));
        if za + zb >= w {
            return None;
        }
        let n = w - za - zb;
        let (mut a, mut b) = (&a[za..za + n], &b[zb..zb + n]);
        let m = n.min(length(a) + length(b));
        (a, b) = (&a[..m], &b[..m]);
        // (By a word of one bit nothing is added up.)
        if m > MAX_WIDTH || is_constant(a) && is_constant(b) || blast::binary_factor(a, b).is_some()
        {
            return None;
        }
        let at = (a[0].min(b[0]), a[0].max(b[0]));
        // The longest product this is the low part of, or that is the low part of this.
        let mut known: &[L] = &[];
        for &k in self.products.get(&at).into_iter().flatten() {
            let r = &self.list[k as usize];
            let n = r.a.len().min(m);
            let same = |x: &[L], y: &[L]| x[..n] == r.a[..n] && y[..n] == r.b[..n];
            if n > known.len() && (same(a, b) || same(b, a)) {
                known = &r.out[..n];
            }
        }
        for p in self.built.get(&at).into_iter().flatten() {
            let n = p.a.len().min(m);
            let same = |x: &[L], y: &[L]| x[..n] == p.a[..n] && y[..n] == p.b[..n];
            if n > known.len() && (same(a, b) || same(b, a)) {
                known = &p.out[..n];
            }
        }
        let constant = is_constant(a) || is_constant(b);
        if known.len() < m && !self.floor.admits(product_cells(a, b), constant) {
            return None;
        }
        let mut out = known.to_vec();
        let from = out.len();
        if from < m {
            let fixed = facts::fixed(Kind::Product, a, b).0;
            for bit in &fixed[from..] {
                out.push(match bit {
                    Some(true) => TRUE,
                    Some(false) => FALSE,
                    None => g.input(),
                });
            }
            if !g.refused_gate() {
                let k = self.add(Kind::Product, a, b, out.clone(), Vec::new(), from);
                self.products.entry(at).or_default().push(k);
            }
        }
        let mut full = vec![FALSE; za + zb];
        full.append(&mut out);
        full.resize(w, FALSE);
        Some(full)
    }

    /// Keeps a product that is in the circuit.
    fn remember(&mut self, a: &[L], b: &[L], out: &[L]) {
        let (za, zb) = (low_zeros(a), low_zeros(b));
        let w = a.len();
        if za + zb >= w || is_constant(a) || is_constant(b) {
            return;
        }
        let n = w - za - zb;
        let at = (a[za].min(b[zb]), a[za].max(b[zb]));
        self.built.entry(at).or_default().push(Built {
            a: a[za..za + n].to_vec(),
            b: b[zb..zb + n].to_vec(),
            out: out[za + zb..].to_vec(),
        });
    }

    /// The quotient and the remainder of `a` by `b`, of the same width.
    pub(super) fn division(&mut self, g: &mut Aig, a: &[L], b: &[L]) -> Option<(Bits, Bits)> {
        let w = a.len();
        if w > MAX_WIDTH
            || is_constant(a) && is_constant(b)
            || b.iter().filter(|&&l| l != FALSE).count() <= 1
            || !(self.floor).admits(division_cells(a, b), is_constant(b))
        {
            return None;
        }
        // The divisor times a power of two, as in `x / x`: its circuit folds.
        let up = low_zeros(a);
        if up < w && a[up..] == b[..w - up] && length(b) <= w - up {
            return None;
        }
        let key = (a.to_vec(), b.to_vec());
        if let Some(&k) = self.divisions.get(&key) {
            let r = &self.list[k as usize];
            return Some((r.out.clone(), r.rem.clone()));
        }
        let (q, r) = facts::fixed(Kind::Division, a, b);
        let mut bits = |fixed: Vec<Option<bool>>| -> Bits {
            (fixed.into_iter())
                .map(|bit| match bit {
                    Some(true) => TRUE,
                    Some(false) => FALSE,
                    None => g.input(),
                })
                .collect()
        };
        let (out, rem) = (bits(q), bits(r));
        if !g.refused_gate() {
            let k = self.add(Kind::Division, a, b, out.clone(), rem.clone(), 0);
            self.divisions.insert(key, k);
        }
        Some((out, rem))
    }

    /// A new record. Its first `known` output bits are those of a shorter product, which may
    /// be any literals of the circuit; the others are inputs of its own.
    fn add(&mut self, kind: Kind, a: &[L], b: &[L], out: Bits, rem: Bits, known: usize) -> u32 {
        let k = self.list.len() as u32;
        for (bit, &l) in out.iter().chain(&rem).enumerate().skip(known) {
            if l > TRUE {
                let bit = bit as u32;
                self.owner.insert(l >> 1, Output { record: k, bit });
            }
        }
        self.open += 1;
        self.list.push(Record {
            kind,
            a: a.to_vec(),
            b: b.to_vec(),
            out,
            rem,
            told: Told::default(),
            exact: false,
        });
        k
    }

    /// The records `roots` read, through the operands of records too, in the order they were
    /// made.
    pub(crate) fn read_by(&self, g: &Aig, roots: impl IntoIterator<Item = L>) -> Vec<u32> {
        let mut seen = vec![0u64; g.len().div_ceil(64)];
        let mut found = vec![false; self.list.len()];
        let mut stack: Vec<L> = roots.into_iter().collect();
        while let Some(l) = stack.pop() {
            let n = (l >> 1) as usize;
            let bit = 1 << (n % 64);
            if seen[n / 64] & bit != 0 {
                continue;
            }
            seen[n / 64] |= bit;
            if let Some((a, b)) = g.gate(n) {
                stack.extend([a, b]);
            } else if let Some(o) = self.owner.get(&(n as u32)) {
                let k = o.record as usize;
                if !found[k] {
                    found[k] = true;
                    stack.extend_from_slice(&self.list[k].a);
                    stack.extend_from_slice(&self.list[k].b);
                }
            }
        }
        (0..self.list.len() as u32)
            .filter(|&k| found[k as usize])
            .collect()
    }

    /// The operands of records `which`, whose values a candidate has to give.
    pub(crate) fn operands(&self, which: impl IntoIterator<Item = u32>, out: &mut Vec<L>) {
        for k in which {
            let r = &self.list[k as usize];
            out.extend(r.a.iter().chain(&r.b).copied().filter(|&l| l > TRUE));
        }
    }

    /// Tells each record of `which` that `model` gets wrong something the model breaks, in
    /// clauses for `solver`, and how many records that were. (All of them at once: on 145
    /// queries at 10 s one at a time solves 85, four 86, all 90.)
    pub(crate) fn refine<S: Backend + ?Sized>(
        &mut self,
        g: &mut Aig,
        cnf: &mut Cnf,
        solver: &mut S,
        model: &[bool],
        which: &[u32],
        max_nodes: usize,
    ) -> Result<usize, Unknown> {
        let mut said = Vec::new();
        let mut told = 0;
        let mut refused = false;
        // The first record with each pair of operand values, but for powers of two in a product.
        let mut same: IdMap<_, u32> = IdMap::default();
        for &k in which {
            let r = &self.list[k as usize];
            let v = values(r, cnf, model);
            let first = key(r.kind, &v).map_or(k, |key| *same.entry(key).or_insert(k));
            if first != k {
                let s = &self.list[first as usize];
                let u = values(s, cnf, model);
                match g.bounded_gates(max_nodes, |g| related(g, (r, &v), (s, &u))) {
                    None => {
                        refused = true;
                        break;
                    }
                    Some(Some(fact)) => {
                        said.push(fact);
                        told += 1;
                        continue;
                    }
                    Some(None) => {}
                }
            }
            if r.exact {
                continue;
            }
            let r = &mut self.list[k as usize];
            let op = Op {
                kind: r.kind,
                a: &r.a,
                b: &r.b,
                out: &r.out,
                rem: &r.rem,
            };
            let told_so_far = &mut r.told;
            let Some(step) = g.bounded_gates(max_nodes, |g| facts::refine(g, &op, &v, told_so_far))
            else {
                refused = true;
                break;
            };
            let facts = match step {
                Step::Consistent => continue,
                Step::Facts(facts) => facts,
                Step::Exact(facts) => {
                    r.exact = true;
                    self.open -= 1;
                    facts
                }
            };
            said.extend(facts);
            // The search goes on from where it was, but for what these operands make.
            let (x, y) = right(r.kind, &v.a, &v.b);
            for (bits, value) in [(&r.out, Some(x)), (&r.rem, y)] {
                for (j, x) in bits.iter().map(|&l| cnf.mapped_lit(l)).enumerate() {
                    if let (Some(x), Some(value)) = (x, value) {
                        let one = value.bit(j as u16) == Some(true);
                        solver.suggest(if one { x } else { !x });
                    }
                }
            }
            told += 1;
        }
        // What was built before a refusal is said all the same: a record counts it as told.
        assert_all(g, cnf, solver, &said);
        if refused {
            return Err(Unknown::TooLarge { nodes: g.len() });
        }
        Ok(told)
    }

    /// [`Aig::eval_words`] with the outputs of records at what their operands make, so that
    /// each lane is the circuit's value with every operation done. `input` gives the other
    /// inputs, by their place among all.
    pub(super) fn simulate(&self, g: &Aig, input: impl Fn(u32) -> u64) -> Vec<u64> {
        let mut done: IdMap<u32, Vec<u64>> = IdMap::default();
        g.eval_words_after(|k, before| {
            let Some(o) = self.owner.get(&(before.len() as u32)) else {
                return input(k);
            };
            done.entry(o.record).or_insert_with(|| {
                let r = &self.list[o.record as usize];
                outputs(r, before)
            })[o.bit as usize]
        })
    }
}

/// What the operand values that make related outputs have in common: all of them for a
/// division, their odd parts in either order for a product. None for a product that is zero.
fn key(kind: Kind, v: &Values) -> Option<(Kind, BitVec, BitVec)> {
    match kind {
        Kind::Product if v.a.is_zero() || v.b.is_zero() => None,
        Kind::Product => {
            let (a, b) = (odd(&v.a), odd(&v.b));
            Some((kind, a.min(b), a.max(b)))
        }
        Kind::Division => Some((kind, widest(&v.a), widest(&v.b))),
    }
}

fn widest(v: &BitVec) -> BitVec {
    v.zext(Width::W512).expect("the widest word")
}

/// The odd part of a value, in the widest word.
fn odd(v: &BitVec) -> BitVec {
    bv_lshr(&widest(v), trailing_zeros(v))
}

/// The outputs of two records whose operands' values have the same [`key`] are related
/// wherever operands are so related: quotient and remainder are the same (at different widths
/// but by zero), and `(x·2^i)·(y·2^j)` is
/// `x·y·2^(i+j)`, whatever the widths are. None where the candidate respects that.
fn related(g: &mut Aig, (r, v): (&Record, &Values), (s, u): (&Record, &Values)) -> Option<L> {
    let same = |g: &mut Aig, x: &[L], y: &[L], by: isize, bits: usize| {
        shifted(x.len(), y.len(), by)
            .take(bits)
            .fold(TRUE, |all, (p, q)| {
                let read = |word: &[L], at: Option<usize>| at.map_or(FALSE, |at| word[at]);
                let e = g.xnor(read(x, p), read(y, q));
                g.and(all, e)
            })
    };
    if r.kind == Kind::Division {
        // (By zero the quotient is as wide as its word.)
        let same_width = r.a.len() == s.a.len();
        if !same_width && v.b.is_zero()
            || widest(&v.out) == widest(&u.out) && widest(&v.rem) == widest(&u.rem)
        {
            return None;
        }
        let both = |g: &mut Aig, (p, q): (&[L], &[L]), (x, y): (&[L], &[L])| {
            let e = [same(g, p, x, 0, usize::MAX), same(g, q, y, 0, usize::MAX)];
            g.and_all(&e)
        };
        let mut premise = both(g, (&r.a, &r.b), (&s.a, &s.b));
        if !same_width {
            let nonzero = g.or_all(&r.b);
            premise = g.and(premise, nonzero);
        }
        let outputs = both(g, (&r.out, &r.rem), (&s.out, &s.rem));
        return Some(g.or(premise ^ 1, outputs));
    }
    let ((x, xv), (y, yv)) = if odd(&v.a) == odd(&u.a) {
        ((&s.a, &u.a), (&s.b, &u.b))
    } else {
        ((&s.b, &u.b), (&s.a, &u.a))
    };
    let by = |p: &BitVec, q: &BitVec| trailing_zeros(p) as isize - trailing_zeros(q) as isize;
    let (i, j) = (by(&v.a, xv), by(&v.b, yv));
    // Only the bits both words have are determined.
    let e = i + j;
    let bits = (r.out.len() + (-e).max(0) as usize).min(s.out.len() + e.max(0) as usize);
    let bit = |v: &BitVec, k: usize| v.bit(k as u16) == Some(true);
    if shifted(r.out.len(), s.out.len(), e)
        .take(bits)
        .all(|(p, q)| p.is_some_and(|p| bit(&v.out, p)) == q.is_some_and(|q| bit(&u.out, q)))
    {
        return None;
    }
    let (a, b) = (
        same(g, &r.a, x, i, usize::MAX),
        same(g, &r.b, y, j, usize::MAX),
    );
    let operands = g.and(a, b);
    let outputs = same(g, &r.out, &s.out, e, bits);
    Some(g.or(operands ^ 1, outputs))
}

/// The bits that have to agree for a word of `x` bits to be one of `y` bits times `2^by` (or,
/// where that is negative, the other way round), low ones first; none is a zero.
fn shifted(x: usize, y: usize, by: isize) -> impl Iterator<Item = (Option<usize>, Option<usize>)> {
    let (down, up) = ((-by).max(0) as usize, by.max(0) as usize);
    (0..(x + down).max(y + up)).map(move |k| {
        (
            k.checked_sub(down).filter(|&k| k < x),
            k.checked_sub(up).filter(|&k| k < y),
        )
    })
}

/// The output bits of `r` in 64 lanes, its operands' given.
fn outputs(r: &Record, vals: &[u64]) -> Vec<u64> {
    let width = Width::new(r.a.len() as u16).expect("the width of a word");
    let mut out = vec![0u64; r.out.len() + r.rem.len()];
    let read = |bits: &[L], lane: usize| {
        let mut limbs = [0u64; 8];
        for (j, &l) in bits.iter().enumerate() {
            limbs[j / 64] |= ((Aig::word(vals, l) >> lane) & 1) << (j % 64);
        }
        BitVec::wrapping_from_limbs(width, &limbs)
    };
    for lane in 0..64 {
        let (x, y) = right(r.kind, &read(&r.a, lane), &read(&r.b, lane));
        let words = [Some(x), y];
        for (value, at) in words.iter().flatten().zip([0, r.out.len()]) {
            for j in 0..r.a.len() {
                let bit = (value.limbs()[j / 64] >> (j % 64)) & 1;
                out[at + j] |= bit << lane;
            }
        }
    }
    out
}

/// What the operation makes of its operands: the product, or the quotient and the remainder.
fn right(kind: Kind, a: &BitVec, b: &BitVec) -> (BitVec, Option<BitVec>) {
    match kind {
        Kind::Product => (BitVec::bin_unchecked(BinOp::Mul, a, b), None),
        Kind::Division => (
            BitVec::bin_unchecked(BinOp::UDiv, a, b),
            Some(BitVec::bin_unchecked(BinOp::URem, a, b)),
        ),
    }
}

/// The candidate's values of a record's bits. An output bit no clause names has the value it
/// should have: nothing read it, so it is not wrong.
fn values(r: &Record, cnf: &Cnf, model: &[bool]) -> Values {
    let width = Width::new(r.a.len() as u16).expect("the width of a word");
    let bit = |l: L| -> Option<bool> {
        if l <= TRUE {
            return Some(l == TRUE);
        }
        let x = cnf.mapped_lit(l)?;
        Some(*model.get(x.var() as usize)? != x.is_neg())
    };
    let word = |bits: &[L], or: &dyn Fn(usize) -> bool| {
        let mut limbs = [0u64; 8];
        for (j, &l) in bits.iter().enumerate() {
            limbs[j / 64] |= u64::from(bit(l).unwrap_or_else(|| or(j))) << (j % 64);
        }
        BitVec::wrapping_from_limbs(width, &limbs)
    };
    let (a, b) = (word(&r.a, &|_| false), word(&r.b, &|_| false));
    let (x, y) = right(r.kind, &a, &b);
    let y = y.unwrap_or(x);
    Values {
        a,
        b,
        out: word(&r.out, &|j| x.bit(j as u16) == Some(true)),
        rem: word(&r.rem, &|j| y.bit(j as u16) == Some(true)),
    }
}

/// Clauses that say `facts`, each a literal of the graph. The conjunctions they are and the
/// disjunctions below those are clauses themselves, with no variable of their own.
fn assert_all<S: Backend + ?Sized>(g: &Aig, cnf: &mut Cnf, solver: &mut S, facts: &[L]) {
    // (A gate with a variable is one the search already reasons with.)
    let inner = |cnf: &Cnf, l: L| match cnf.mapped_lit(l) {
        Some(_) => None,
        None => g.gate((l >> 1) as usize),
    };
    let mut leaves: Vec<L> = Vec::new();
    let mut ends: Vec<usize> = Vec::new();
    let mut stack: Vec<L> = facts.to_vec();
    let mut any: Vec<L> = Vec::new();
    while let Some(l) = stack.pop() {
        if l == TRUE {
            continue;
        }
        if cnf.mapped_lit(l).is_none()
            && let Some((x, y)) = g.xor_children(l)
        {
            leaves.extend([x, y]);
            ends.push(leaves.len());
            leaves.extend([x ^ 1, y ^ 1]);
            ends.push(leaves.len());
            continue;
        }
        if l & 1 == 0
            && let Some((a, b)) = inner(cnf, l)
        {
            stack.extend([b, a]);
            continue;
        }
        any.push(l);
        let start = leaves.len();
        let mut holds = false;
        while let Some(l) = any.pop() {
            if l == TRUE {
                holds = true;
            } else if l != FALSE {
                match inner(cnf, l) {
                    Some((a, b))
                        if l & 1 == 1
                            && g.xor_children(l).is_none()
                            && g.mux_children(l).is_none() =>
                    {
                        any.extend([b ^ 1, a ^ 1]);
                    }
                    _ => leaves.push(l),
                }
            }
        }
        if holds {
            leaves.truncate(start);
        } else {
            ends.push(leaves.len());
        }
    }
    cnf.extend(g, &leaves, solver, false);
    let mut start = 0;
    let mut clause: Vec<Lit> = Vec::new();
    for end in ends {
        clause.clear();
        clause.extend(leaves[start..end].iter().map(|&l| cnf.lit(l)));
        solver.add_clause(&clause);
        start = end;
    }
}
