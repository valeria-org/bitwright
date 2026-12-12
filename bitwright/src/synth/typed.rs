//! Typed bottom-up enumeration for mixed expressions and words wider than 64 bits.
//! Sample rows are packed by active limb count. Only a candidate matching the target
//! reaches the expression arena, and the caller checks DAG cost and proves equivalence.

use super::{Config, Grammar, Lanes, MAX_PAIRS, hash};
use crate::{BinOp, BitVec, CmpOp, Context, Error, Expr, UnOp, View, Width};
use hashbrown::HashTable;

// Keep the grammar local even for inputs with hundreds of distinct slices.
const EXTRA_WIDTHS: usize = 12;
const EXTRA_SLICES: usize = 32;
const MAX_WORDS: usize = (128 << 20) / size_of::<u64>();

#[derive(Clone, Copy, Debug)]
pub(super) enum Cast {
    Zero,
    Sign,
    Slice(u16),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Term {
    Var(usize),
    Const(usize),
    Un(UnOp, u32),
    Bin(BinOp, u32, u32),
    Cmp(CmpOp, u32, u32),
    Sel(u32, u32, u32),
    Cast(Cast, Width, u32),
    Concat(u32, u32),
}

/// The possible operators leaving one width, computed once across all restarts.
/// Indices refer to the same widths in the plan and in each layer of terms.
struct Domain {
    width: Width,
    unary: Vec<UnOp>,
    casts: Vec<(Cast, usize)>,
    concats: Vec<(usize, usize)>, // (low operand, result)
}

pub(super) struct Plan {
    width: Width,
    mixed: bool,
    domains: Vec<Domain>,
    consts: Vec<BitVec>,
    leaves: Vec<(Term, usize)>,
    predicate: usize,
}

fn insert<T: PartialEq>(pool: &mut Vec<T>, value: T, cap: usize) {
    if pool.len() < cap && !pool.contains(&value) {
        pool.push(value);
    }
}

impl Plan {
    pub(super) fn new(
        cx: &mut Context,
        e: Expr,
        width: Width,
        vars: &[Width],
        mixed: bool,
        cfg: &Config,
        grammar: &Grammar,
    ) -> Result<Self, Error> {
        let mut widths = vec![width];
        for &w in vars {
            insert(&mut widths, w, usize::MAX);
        }
        let max_widths = widths.len() + EXTRA_WIDTHS;
        let mut slices = Vec::new();
        let mut consts = Vec::new();
        let cap = cfg.max_consts.max(5);
        for v in [
            BitVec::zero(width),
            BitVec::one(width),
            BitVec::ones(width),
            BitVec::wrapping_from_u64(width, u64::from(width.bits() - 1)),
            BitVec::smin(width),
        ] {
            insert(&mut consts, v, cap);
        }
        if mixed && grammar.comparisons {
            insert(&mut widths, Width::W1, max_widths);
        }
        let mut implied = Vec::new();
        for x in cx.post_order(&[e])? {
            let w = cx.width(x)?;
            if mixed {
                insert(&mut widths, w, max_widths);
            }
            match cx.view(x)? {
                View::Const(c) if widths.contains(&w) => insert(&mut consts, c, cap),
                View::Extract { lo, src } => {
                    let from = cx.width(src)?;
                    if mixed && lo > 0 {
                        insert(&mut slices, (from, lo, w), EXTRA_SLICES);
                    }
                    if from == width && w < width {
                        let low = crate::facts::known::low_mask(width, u32::from(w.bits()));
                        let offset = BitVec::wrapping_from_u64(width, u64::from(lo));
                        for v in [
                            low,
                            BitVec::bin_unchecked(BinOp::Shl, &low, &offset),
                            offset,
                        ] {
                            insert(&mut implied, v, cap);
                        }
                    }
                }
                View::Zext(a) | View::Sext(a) if w == width => {
                    let n = cx.width(a)?.bits();
                    if n > 1 && n < w.bits() {
                        insert(
                            &mut implied,
                            crate::facts::known::low_mask(w, u32::from(n)),
                            cap,
                        );
                    }
                }
                // A promoted product may need both input widths together. Addition
                // and subtraction may need one extra bit. These are search hints only.
                View::Bin(op @ (BinOp::Mul | BinOp::Add | BinOp::Sub), a, b) if mixed => {
                    let source = |x| match cx.view(x)? {
                        View::Zext(v) | View::Sext(v) => cx.width(v),
                        _ => Ok(w),
                    };
                    let (l, r) = (source(a)?.bits(), source(b)?.bits());
                    let n = if op == BinOp::Mul {
                        l + r
                    } else {
                        l.max(r) + 1
                    };
                    if n < w.bits() {
                        insert(&mut widths, Width::new(n)?, max_widths);
                    }
                }
                _ => {}
            }
        }
        for c in implied {
            insert(&mut consts, c, cap);
        }
        for &w in &widths {
            for c in [BitVec::zero(w), BitVec::one(w), BitVec::ones(w)] {
                insert(&mut consts, c, cap);
            }
        }

        widths.sort_unstable();
        let slot = |w| widths.binary_search(&w).expect("planned width");
        let predicate = slot(if mixed && grammar.comparisons {
            Width::W1
        } else {
            width
        });
        let mut leaves: Vec<_> = vars
            .iter()
            .enumerate()
            .map(|(i, &w)| (Term::Var(i), slot(w)))
            .collect();
        leaves.extend(
            consts
                .iter()
                .enumerate()
                .map(|(i, c)| (Term::Const(i), slot(c.width()))),
        );
        let mut domains = Vec::new();
        for &from in &widths {
            let mut casts = Vec::new();
            let mut concats = Vec::new();
            if mixed {
                for (i, &to) in widths.iter().enumerate() {
                    if from < to {
                        casts.extend([(Cast::Zero, i), (Cast::Sign, i)]);
                    } else if from > to {
                        casts.push((Cast::Slice(0), i));
                        for &(src, lo, len) in &slices {
                            if src == from && len == to {
                                casts.push((Cast::Slice(lo), i));
                            }
                        }
                    }
                    if let Ok(sum) = Width::new(from.bits() + to.bits())
                        && let Ok(dest) = widths.binary_search(&sum)
                    {
                        concats.push((i, dest));
                    }
                }
            }
            domains.push(Domain {
                width: from,
                unary: grammar.unary_ops(from.bits()),
                casts,
                concats,
            });
        }
        Ok(Self {
            width,
            mixed,
            domains,
            consts,
            leaves,
            predicate,
        })
    }
}

struct Entry {
    term: Term,
    width: Width,
    size: u8,
    start: usize,
}

/// One representative per (width, full sample row). Hash collisions are resolved
/// by comparing the underlying words including the upper limbs.
pub(super) struct Search<'a> {
    plan: &'a Plan,
    points: &'a [Vec<BitVec>],
    entries: Vec<Entry>,
    values: Vec<u64>,
    seen: HashTable<(u64, u32)>,
    cfg: &'a Config,
    limit: usize,
    wanted: Vec<u64>,
    projections: Vec<Option<(Cast, Vec<u64>)>>,
    attempts: usize,
    remaining: usize,
}

fn limbs(w: Width) -> usize {
    usize::from(w.bits()).div_ceil(64)
}

fn pack(values: &[BitVec]) -> Vec<u64> {
    values
        .iter()
        .flat_map(|x| x.limbs().iter().copied())
        .collect()
}

impl Search<'_> {
    fn row(&self, k: u32) -> &[u64] {
        let e = &self.entries[k as usize];
        &self.values[e.start..e.start + self.points.len() * limbs(e.width)]
    }

    fn at(&self, k: u32, p: usize) -> BitVec {
        let e = &self.entries[k as usize];
        let n = limbs(e.width);
        let start = e.start + p * n;
        BitVec::wrapping_from_limbs(e.width, &self.values[start..start + n])
    }

    fn find(&self, h: u64, w: Width, row: &[u64]) -> Option<u32> {
        self.seen
            .find(h, |&(key, k)| {
                key == h && self.entries[k as usize].width == w && self.row(k) == row
            })
            .map(|&(_, k)| k)
    }

    fn append(&mut self, t: Term, w: Width) -> Result<(), Error> {
        // Reuse the native lanes for narrow arithmetic. The plan guarantees equal
        // operand widths for every binary operation and comparison.
        if w <= Width::W64
            && let Term::Bin(op, a, b) = t
        {
            let lanes = Lanes::new(w);
            let (i, j) = (
                self.entries[a as usize].start,
                self.entries[b as usize].start,
            );
            for p in 0..self.points.len() {
                self.values
                    .push(lanes.bin(op, self.values[i + p], self.values[j + p]));
            }
            return Ok(());
        }
        for p in 0..self.points.len() {
            let v = match t {
                Term::Var(i) => self.points[p][i],
                Term::Const(i) => self.plan.consts[i],
                Term::Un(op, a) => BitVec::un_unchecked(op, &self.at(a, p)),
                Term::Bin(op, a, b) => BitVec::bin_unchecked(op, &self.at(a, p), &self.at(b, p)),
                Term::Cmp(op, a, b) => {
                    let yes = BitVec::cmp_unchecked(op, &self.at(a, p), &self.at(b, p));
                    BitVec::wrapping_from_u64(w, u64::from(yes))
                }
                Term::Sel(c, a, b) => self.at(if self.at(c, p).is_zero() { b } else { a }, p),
                Term::Cast(kind, to, a) => {
                    let x = self.at(a, p);
                    match kind {
                        Cast::Zero => x.zext(to)?,
                        Cast::Sign => x.sext(to)?,
                        Cast::Slice(lo) => x.extract(lo, to)?,
                    }
                }
                Term::Concat(hi, lo) => BitVec::concat(&self.at(hi, p), &self.at(lo, p))?,
            };
            debug_assert_eq!(v.width(), w);
            self.values.extend_from_slice(v.limbs());
        }
        Ok(())
    }

    pub(super) fn build(&self, cx: &mut Context, vars: &[Expr], term: Term) -> Result<Expr, Error> {
        let child = |cx: &mut Context, k: u32| self.build(cx, vars, self.entries[k as usize].term);
        match term {
            Term::Var(i) => Ok(vars[i]),
            Term::Const(i) => cx.constant(&self.plan.consts[i]),
            Term::Un(op, a) => {
                let x = child(cx, a)?;
                cx.un(op, x)
            }
            Term::Bin(op, a, b) => {
                let (x, y) = (child(cx, a)?, child(cx, b)?);
                cx.bin(op, x, y)
            }
            Term::Cmp(op, a, b) => {
                let (x, y) = (child(cx, a)?, child(cx, b)?);
                let c = cx.cmp(op, x, y)?;
                if self.plan.mixed {
                    Ok(c)
                } else {
                    cx.zext(c, self.plan.width)
                }
            }
            Term::Sel(c, a, b) => {
                let cond = if self.plan.mixed {
                    child(cx, c)?
                } else if let Term::Cmp(op, x, y) = self.entries[c as usize].term {
                    let (x, y) = (child(cx, x)?, child(cx, y)?);
                    cx.cmp(op, x, y)?
                } else {
                    let x = child(cx, c)?;
                    let zero = cx.zero(self.plan.width)?;
                    cx.cmp(CmpOp::Ne, x, zero)?
                };
                let (x, y) = (child(cx, a)?, child(cx, b)?);
                cx.select(cond, x, y)
            }
            Term::Cast(kind, to, a) => {
                let x = child(cx, a)?;
                match kind {
                    Cast::Zero => cx.zext(x, to),
                    Cast::Sign => cx.sext(x, to),
                    Cast::Slice(lo) => cx.extract(x, lo, to),
                }
            }
            Term::Concat(hi, lo) => {
                let (hi, lo) = (child(cx, hi)?, child(cx, lo)?);
                cx.concat(hi, lo)
            }
        }
    }
}

// If every target value is an extension from W, compare W-bit intermediates
// directly against the truncated row. This reaches a final widening cast even
// when the rest of the intermediate's layer would exhaust the term budget.
fn projection(target: &[BitVec], w: Width) -> Result<Option<(Cast, Vec<u64>)>, Error> {
    let to = target[0].width();
    if w >= to {
        return Ok(None);
    }
    let mut low = Vec::new();
    let (mut zero, mut sign) = (true, true);
    for v in target {
        let x = v.trunc(w)?;
        zero &= x.zext(to)? == *v;
        sign &= x.sext(to)? == *v;
        if !zero && !sign {
            return Ok(None);
        }
        low.extend_from_slice(x.limbs());
    }
    Ok(Some((if zero { Cast::Zero } else { Cast::Sign }, low)))
}

type Check<'a> = dyn FnMut(&Search<'_>, Term) -> Result<bool, Error> + 'a;

impl Plan {
    pub(super) fn run(
        &self,
        points: &[Vec<BitVec>],
        target: &[BitVec],
        limit: u8,
        cfg: &Config,
        grammar: &Grammar,
        check: &mut Check<'_>,
    ) -> Result<(), Error> {
        let limit = usize::from(limit);
        let mut s = Search {
            plan: self,
            points,
            entries: Vec::new(),
            values: Vec::new(),
            seen: HashTable::new(),
            cfg,
            limit,
            wanted: pack(target),
            projections: self
                .domains
                .iter()
                .map(|d| projection(target, d.width))
                .collect::<Result<Vec<_>, _>>()?,
            // Repeated rows need no memory. Bound the work on those too.
            attempts: cfg.max_terms.saturating_mul(32),
            remaining: MAX_PAIRS,
        };
        let binary = grammar.binary_ops();
        let mut layers = vec![vec![Vec::<u32>::new(); self.domains.len()]; limit + 1];
        'sizes: for size in 1..=limit {
            let (prev, current) = layers.split_at_mut(size);
            let mut offer =
                |s: &mut Search<'_>, t, slot| s.offer(t, slot, size, &mut current[0], check);

            if size == 1 {
                for &(leaf, slot) in &self.leaves {
                    if offer(&mut s, leaf, slot)? {
                        break 'sizes;
                    }
                }
                continue;
            }

            // Actual one-bit conditions, including input flags, can guard either
            // arm width. Legacy wide searches use the implicit nonzero test.
            if grammar.selects && size >= 4 {
                let cond_slot = if self.mixed {
                    self.domains.iter().position(|d| d.width == Width::W1)
                } else {
                    Some(self.predicate)
                };
                if let Some(cs) = cond_slot {
                    for ci in 1..size - 2 {
                        for &c in &prev[ci][cs] {
                            if !s.condition(c) {
                                continue;
                            }
                            let rest = size - 1 - ci;
                            for i in 1..rest {
                                for slot in 0..self.domains.len() {
                                    for &a in &prev[i][slot] {
                                        for &b in &prev[rest - i][slot] {
                                            if a != b && offer(&mut s, Term::Sel(c, a, b), slot)? {
                                                break 'sizes;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            for (slot, domain) in self.domains.iter().enumerate() {
                let inputs = &prev[size - 1][slot];
                for &op in &domain.unary {
                    for &a in inputs {
                        if offer(&mut s, Term::Un(op, a), slot)? {
                            break 'sizes;
                        }
                    }
                }
                for &(cast, dest) in &domain.casts {
                    for &a in inputs {
                        if offer(&mut s, Term::Cast(cast, self.domains[dest].width, a), dest)? {
                            break 'sizes;
                        }
                    }
                }
            }
            // Try balanced splits first. Two extended inputs meet at (2,2)
            // before a large layer of one-sided arithmetic combinations.
            let mut splits: Vec<_> = (1..size - 1).collect();
            splits.sort_by_key(|&i| i.abs_diff(size - 1 - i));
            for i in splits {
                let j = size - 1 - i;
                for (slot, domain) in self.domains.iter().enumerate() {
                    let left = &prev[i][slot];
                    let right = &prev[j][slot];
                    for &a in left {
                        for &(lo, dest) in &domain.concats {
                            for &b in &prev[j][lo] {
                                if offer(&mut s, Term::Concat(a, b), dest)? {
                                    break 'sizes;
                                }
                            }
                        }
                        for &b in right {
                            let swapped = i > j || (i == j && b < a);
                            for &op in &binary {
                                if (!swapped || !op.is_commutative())
                                    && offer(&mut s, Term::Bin(op, a, b), slot)?
                                {
                                    break 'sizes;
                                }
                            }
                            if grammar.comparisons {
                                for &op in grammar.compare_ops() {
                                    if (!swapped || !op.is_commutative())
                                        && offer(&mut s, Term::Cmp(op, a, b), self.predicate)?
                                    {
                                        break 'sizes;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if !self.mixed && s.remaining > 0 && !s.entries.is_empty() {
            s.pairs(target, grammar, check)?;
        }
        Ok(())
    }
}

impl Search<'_> {
    /// Append the sample row once. Keep it only for a new representative.
    /// Return true when the proof loop or a resource limit ends this round.
    fn offer(
        &mut self,
        t: Term,
        slot: usize,
        size: usize,
        layer: &mut [Vec<u32>],
        check: &mut Check<'_>,
    ) -> Result<bool, Error> {
        let w = self.plan.domains[slot].width;
        if self.attempts == 0
            || self.entries.len() >= self.cfg.max_terms
            || self.entries.len() >= u32::MAX as usize
            || self.values.len() + self.points.len() * limbs(w) > MAX_WORDS
        {
            return Ok(true);
        }
        self.attempts -= 1;
        if self.plan.mixed && size == self.limit && w != self.plan.width {
            return Ok(false);
        }
        let start = self.values.len();
        self.append(t, w)?;
        let row = &self.values[start..];
        let h = hash(row) ^ u64::from(w.bits());
        let duplicate = self.find(h, w, row).is_some();
        // A more expensive representative (including the input itself)
        // must not suppress a cheaper answer with the same observations.
        let k = self.entries.len() as u32;
        let mut candidate = None;
        if !duplicate || self.cfg.cost_fn.is_some() {
            if w == self.plan.width && row == self.wanted {
                candidate = Some(t);
            } else if size < self.limit
                && let Some((kind, low)) = &self.projections[slot]
                && row == low
            {
                candidate = Some(Term::Cast(*kind, self.plan.width, k));
            }
        }
        if !duplicate || candidate.is_some() {
            self.entries.push(Entry {
                term: t,
                size: size as u8,
                width: w,
                start,
            });
        }
        if let Some(cand) = candidate {
            self.remaining -= 1;
            if !check(self, cand)? || self.remaining == 0 {
                self.remaining = 0;
                return Ok(true);
            }
            if duplicate {
                self.entries.pop();
            }
        }
        if duplicate {
            self.values.truncate(start);
        } else {
            self.seen.insert_unique(h, (h, k), |&(key, _)| key);
            layer[slot].push(k);
        }
        Ok(false)
    }

    fn condition(&self, k: u32) -> bool {
        let first = self.at(k, 0);
        let mut different = false;
        for i in 0..self.points.len() {
            let v = self.at(k, i);
            if !(v.is_zero() || v == BitVec::one(v.width())) {
                return false;
            }
            different |= v != first;
        }
        different
    }

    // The homogeneous wide search can also combine two enumerated trees
    // directly by looking up the row needed to make the target.
    fn pairs(
        &self,
        target: &[BitVec],
        grammar: &Grammar,
        check: &mut Check<'_>,
    ) -> Result<(), Error> {
        let w = self.plan.width;
        let mut found = Vec::new();
        let mut row = Vec::new();
        for t in 0..self.entries.len() as u32 {
            for op in [BinOp::Add, BinOp::Sub, BinOp::Xor] {
                if grammar
                    .allowed_bin
                    .as_ref()
                    .is_some_and(|ops| !ops.contains(&op))
                {
                    continue;
                }
                for flip in [false, true] {
                    if flip && op != BinOp::Sub {
                        continue;
                    }
                    row.clear();
                    for (p, want) in target.iter().enumerate() {
                        let tv = self.at(t, p);
                        let v = match (op, flip) {
                            (BinOp::Add, _) => BitVec::bin_unchecked(BinOp::Sub, want, &tv),
                            (BinOp::Sub, false) => BitVec::bin_unchecked(BinOp::Sub, &tv, want),
                            (BinOp::Sub, true) => BitVec::bin_unchecked(BinOp::Add, want, &tv),
                            _ => BitVec::bin_unchecked(BinOp::Xor, want, &tv),
                        };
                        row.extend_from_slice(v.limbs());
                    }
                    let Some(c) = self.find(hash(&row) ^ u64::from(w.bits()), w, &row) else {
                        continue;
                    };
                    if op != BinOp::Sub && c < t {
                        continue;
                    }
                    let (st, sc) = (self.entries[t as usize].size, self.entries[c as usize].size);
                    let term = if flip {
                        Term::Bin(op, c, t)
                    } else {
                        Term::Bin(op, t, c)
                    };
                    found.push((u16::from(st) + u16::from(sc), st.max(sc), term));
                }
            }
        }
        found.sort_by_key(|f| (f.0, f.1));
        for (_, _, term) in found.into_iter().take(MAX_PAIRS) {
            if !check(self, term)? {
                break;
            }
        }
        Ok(())
    }
}
