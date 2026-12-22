//! Session arrays whose index or element exceeds the native word width.
//!
//! Elements are split across native arrays, one for each limb. For a wide
//! index, use one native tag per syntactically distinct address term. A
//! satisfying assignment to the original formula embeds into 64-bit tags.
//! Keep all observed addresses and one witness per false extensional equality.
//! There are at most two such sets of u32-indexed nodes. Restrict every
//! array to a common domain containing these addresses. Thus a native UNSAT
//! holds even before adding any constraints between tags.
//!
//! The converse needs every pair of tags to agree exactly when the two
//! complete addresses agree. Check that property in a candidate and refine
//! only conflicting pairs. Lift a validated model by mapping every explicit
//! native entry back to a distinct wide address. Outside this finite set use
//! each array's default. Stores touch only observed addresses, so reads,
//! writes, equality and disequality all survive this extension.

use super::{CellSort, Sort, State, Sx, Val, Wide, wide::LIMB};
use crate::{ArrayExpr, BinOp, BitVec, Context, Error, Expr, View, Width, memory::Memory};
#[cfg(feature = "prove")]
use crate::{engine::Deadline, solve::Solver};
use std::collections::{HashMap, HashSet, hash_map::Entry};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::smtlib) enum Part {
    Native(CellSort),
    Wide(u32),
}

impl Part {
    fn of(sort: Sort) -> Option<Self> {
        match sort {
            Sort::Wide(bits) => Some(Self::Wide(bits)),
            _ => CellSort::of(sort).map(Self::Native),
        }
    }

    pub(in crate::smtlib) fn sort(self) -> Sort {
        match self {
            Self::Native(cell) => cell.sort(),
            Self::Wide(bits) => Sort::Wide(bits),
        }
    }

    fn key_width(self) -> Width {
        match self {
            Self::Native(cell) => cell.width(),
            Self::Wide(_) => Width::W64,
        }
    }

    fn widths(self) -> Result<Vec<Width>, Error> {
        match self {
            Self::Native(cell) => Ok(vec![cell.width()]),
            Self::Wide(bits) => (0..bits.div_ceil(LIMB))
                .map(|k| Width::new((bits - k * LIMB).min(LIMB) as u16).map_err(Error::from))
                .collect(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::smtlib) struct Shape {
    pub(in crate::smtlib) index: Part,
    pub(in crate::smtlib) element: Part,
}

impl Shape {
    pub(super) fn of(index: Sort, element: Sort) -> Option<Self> {
        Some(Self {
            index: Part::of(index)?,
            element: Part::of(element)?,
        })
    }
}

// A finite embedding can be permuted to give arbitrary distinct tags to
// addresses that are pairwise unequal in every model. Choose one such
// family per index width. Other addresses still have completely free tags.
enum FixedTags {
    Literals(usize),
    Offsets {
        limb: usize,
        base: Expr,
        origin: Option<(usize, Expr)>,
        seen: HashSet<BitVec>,
        log: Vec<(usize, BitVec)>,
    },
}

// Return a base and offset whose sum, modulo the limb width, equals this
// limb. Look through the carry bit of a widened sum, never through an
// extension that changes a bit in the result. Two distinct offsets for
// the same base imply unequal addresses regardless of other limbs.
fn offset(cx: &Context, value: Expr) -> Option<(Expr, BitVec)> {
    let width = cx.width(value).ok()?;
    let value = match cx.view(value).ok()? {
        View::Extract { lo: 0, src } => src,
        _ => value,
    };
    let (base, offset) = Memory::split_bounded(cx, value, 8).ok()?;
    let mut base = base?;
    if let View::Zext(src) = cx.view(base).ok()?
        && cx.width(src).ok()?.bits() >= width.bits()
    {
        base = src;
    }
    Some((base, offset.extract(0, width).ok()?))
}

struct Address {
    bits: u32,
    limbs: Vec<Expr>,
    tag: Expr,
}

#[derive(Default)]
pub(in crate::smtlib) struct Arrays {
    pub(in crate::smtlib) terms: Vec<Vec<ArrayExpr>>,
    pub(in crate::smtlib) symbols: Vec<(String, u32, Shape)>,
    addresses: Vec<Address>,
    tags: HashMap<Vec<Expr>, Expr>,
    fixed: HashMap<u32, FixedTags>,
    #[cfg(feature = "prove")]
    model: HashMap<u32, Coordinates>,
    #[cfg(feature = "prove")]
    validated: usize,
    #[cfg(feature = "prove")]
    pub(in crate::smtlib) query_read: bool,
}

impl Arrays {
    pub(super) fn mark(&self) -> (usize, usize, usize) {
        (self.terms.len(), self.symbols.len(), self.addresses.len())
    }

    pub(super) fn forget(&mut self, mark: (usize, usize, usize)) {
        self.terms.truncate(mark.0);
        self.symbols.truncate(mark.1);
        if mark.2 < self.addresses.len() {
            self.fixed.retain(|_, group| match group {
                FixedTags::Literals(start) => *start < mark.2,
                FixedTags::Offsets { seen, log, .. } => {
                    while let Some((at, k)) = log.last()
                        && *at >= mark.2
                    {
                        seen.remove(k);
                        log.pop();
                    }
                    !seen.is_empty()
                }
            });
        }
        for address in self.addresses.drain(mark.2.min(self.addresses.len())..) {
            self.tags.remove(&address.limbs);
        }
    }

    fn remember_tag(&mut self, bits: u32, limbs: Vec<Expr>, tag: Expr) -> Expr {
        self.tags.insert(limbs.clone(), tag);
        self.addresses.push(Address { bits, limbs, tag });
        tag
    }

    // A word selected from two already observed addresses can select
    // their tags directly. Only split limbs guarded by the same condition.
    // Leaving every other limb unchanged in both arms preserves the exact
    // vector even if it includes selects with unrelated conditions.
    fn choice_tag(&self, cx: &mut Context, limbs: &[Expr]) -> Result<Option<Expr>, Error> {
        if self.tags.len() < 2 {
            return Ok(None);
        }
        let mut arms = None;
        for (i, &e) in limbs.iter().enumerate() {
            if let View::Select { cond, then, els } = cx.view(e)? {
                let (guard, yes, no) =
                    arms.get_or_insert_with(|| (cond, limbs.to_vec(), limbs.to_vec()));
                if *guard == cond {
                    yes[i] = then;
                    no[i] = els;
                }
            }
        }
        if let Some((guard, yes, no)) = arms
            && let Some(&a) = self.tags.get(&yes)
            && let Some(&b) = self.tags.get(&no)
        {
            return cx.select(guard, a, b).map(Some);
        }
        Ok(None)
    }

    fn assign_tag(&mut self, cx: &mut Context, bits: u32, limbs: &[Expr]) -> Result<Expr, Error> {
        if let Some(tag) = self.choice_tag(cx, limbs)? {
            return Ok(tag);
        }
        let at = self.addresses.len();
        // If a member was already read, translate every label by the
        // same amount so that this member retains its unconstrained tag.
        // Addition modulo 2^64 is a permutation of the native labels.
        let fixed = |cx: &mut Context, origin: Option<(usize, Expr)>| {
            if let Some((i, tag)) = origin {
                let delta = cx.constant_u64(Width::W64, (at - i) as u64)?;
                cx.bin(BinOp::Add, tag, delta)
            } else {
                cx.constant_u64(Width::W64, at as u64 + 1)
            }
        };
        // Width and value identify a constant in the arena. Equal literal
        // vectors have already been handled by the tag lookup.
        let literal = || limbs.iter().all(|e| cx.is_const(e.index()));
        match self.fixed.entry(bits) {
            Entry::Vacant(entry) => {
                if literal() {
                    let tag = fixed(cx, None)?;
                    entry.insert(FixedTags::Literals(at));
                    return Ok(tag);
                }
                for (limb, &value) in limbs.iter().enumerate() {
                    if let Some((base, k)) = offset(cx, value)
                        && !k.is_zero()
                    {
                        // A read of the unmodified base often precedes the
                        // first offset. A bounded lookback is sufficient.
                        let origin = self
                            .addresses
                            .iter()
                            .enumerate()
                            .rev()
                            .take(32)
                            .find(|(_, a)| a.bits == bits && a.limbs[limb] == base)
                            .map(|(i, a)| (i, a.tag));
                        let tag = fixed(cx, origin)?;
                        let mut seen = HashSet::from([k]);
                        let mut log = vec![(at, k)];
                        if origin.is_some() {
                            let zero = BitVec::zero(k.width());
                            seen.insert(zero);
                            log.push((at, zero));
                        }
                        entry.insert(FixedTags::Offsets {
                            limb,
                            base,
                            origin,
                            seen,
                            log,
                        });
                        return Ok(tag);
                    }
                }
            }
            Entry::Occupied(entry) => match entry.into_mut() {
                FixedTags::Literals(_) if literal() => return fixed(cx, None),
                FixedTags::Offsets {
                    limb,
                    base,
                    origin,
                    seen,
                    log,
                } => {
                    if let Some((x, k)) = offset(cx, limbs[*limb])
                        && x == *base
                        && !seen.contains(&k)
                    {
                        let tag = fixed(cx, *origin)?;
                        seen.insert(k);
                        log.push((at, k));
                        return Ok(tag);
                    }
                }
                _ => {}
            },
        }
        cx.fresh_symbol(Width::W64)
    }

    fn remember(&mut self, terms: Vec<ArrayExpr>, shape: Shape) -> Result<Val, Error> {
        let id = u32::try_from(self.terms.len())
            .map_err(|_| Error::Unsupported("too many array terms".into()))?;
        self.terms.push(terms);
        Ok(Val::WideArray(id, shape))
    }
}

impl<'s> State<'_, 's> {
    pub(super) fn declare_wide_array(&mut self, name: &str, shape: Shape) -> Result<Val, Error> {
        let at = self.env.wide_arrays.terms.len() as u32;
        let value = self.private_wide_array(shape, false)?;
        self.env
            .wide_arrays
            .symbols
            .push((name.to_owned(), at, shape));
        Ok(value)
    }

    pub(super) fn private_wide_array(&mut self, shape: Shape, zero: bool) -> Result<Val, Error> {
        let mut terms = Vec::new();
        let index = shape.index.key_width();
        for width in shape.element.widths()? {
            let array = if zero {
                let value = self.cx.zero(width)?;
                self.cx.array_const(index, value)?
            } else {
                self.cx.fresh_array_symbol(index, width)?
            };
            terms.push(array);
        }
        self.env.wide_arrays.remember(terms, shape)
    }

    pub(super) fn choose_wide_array(
        &mut self,
        c: Expr,
        a: u32,
        b: u32,
        shape: Shape,
    ) -> Result<Val, Error> {
        let arrays = &mut self.env.wide_arrays;
        let mut terms = Vec::new();
        for (&x, &y) in arrays.terms[a as usize]
            .iter()
            .zip(&arrays.terms[b as usize])
        {
            terms.push(self.cx.array_ite(c, x, y)?);
        }
        arrays.remember(terms, shape)
    }

    pub(super) fn equal_wide_arrays(&mut self, a: u32, b: u32) -> Result<Expr, Error> {
        let terms = &self.env.wide_arrays.terms;
        let mut equal = self.cx.bool(true)?;
        for (&x, &y) in terms[a as usize].iter().zip(&terms[b as usize]) {
            let same = self.cx.array_eq(x, y)?;
            equal = self.cx.and(equal, same)?;
        }
        Ok(equal)
    }

    fn components(&self, sx: &Sx<'s>, (at, v): (u32, Val), part: Part) -> Result<Vec<Expr>, Error> {
        self.check_sort(sx, at, v, part.sort())?;
        match v {
            Val::Wide(id) => Ok(self.env.wides[id as usize].limbs.clone()),
            _ => Ok(vec![
                v.expr()
                    .ok_or_else(|| sx.err(at, "expected an array cell"))?,
            ]),
        }
    }

    pub(super) fn constant_wide_array(
        &mut self,
        sx: &Sx<'s>,
        item: (u32, Val),
        shape: Shape,
    ) -> Result<Val, Error> {
        if matches!(shape.index, Part::Native(CellSort::Free(_))) {
            return Err(Error::Unsupported(
                "constant array with an uninterpreted index sort".into(),
            ));
        }
        let mut terms = Vec::new();
        for value in self.components(sx, item, shape.element)? {
            terms.push(self.cx.array_const(shape.index.key_width(), value)?);
        }
        self.env.wide_arrays.remember(terms, shape)
    }

    fn address(&mut self, sx: &Sx<'s>, item: (u32, Val), part: Part) -> Result<Expr, Error> {
        let limbs = self.components(sx, item, part)?;
        let Part::Wide(bits) = part else {
            return Ok(limbs[0]);
        };
        let arrays = &mut self.env.wide_arrays;
        #[cfg(feature = "prove")]
        if self.model.is_some() {
            arrays.query_read = true;
        }
        // Already observed terms have validated tags in this model.
        if let Some(&tag) = arrays.tags.get(&limbs) {
            return Ok(tag);
        }
        #[cfg(feature = "prove")]
        if let Some(solver) = self.model {
            let Some(values) = solver.values(self.cx, &limbs)? else {
                return Err(sx.err(item.0, "no address model"));
            };
            let tag = arrays.coordinates(solver, bits)?.tag(values)?;
            // Share new terms only within this get-value command. The
            // session rolls back the address journal after the query.
            let tag = self.cx.constant(&tag)?;
            return Ok(arrays.remember_tag(bits, limbs, tag));
        }
        let tag = arrays.assign_tag(self.cx, bits, &limbs)?;
        Ok(arrays.remember_tag(bits, limbs, tag))
    }

    pub(super) fn apply_wide_array(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let bad = || sx.err(id, "invalid wide array operands");
        match (op, args) {
            ("select", &[(_, Val::WideArray(at, shape)), i]) => {
                let key = self.address(sx, i, shape.index)?;
                let mut limbs = Vec::new();
                for &arr in &self.env.wide_arrays.terms[at as usize] {
                    limbs.push(self.cx.array_select(arr, key)?);
                }
                match shape.element {
                    Part::Native(cell) => Ok(cell.value(limbs[0])),
                    Part::Wide(bits) => self.wide_val(Wide { bits, limbs }),
                }
            }
            ("store", &[(_, Val::WideArray(at, shape)), i, v]) => {
                let key = self.address(sx, i, shape.index)?;
                let values = self.components(sx, v, shape.element)?;
                let mut terms = Vec::new();
                for (&arr, value) in self.env.wide_arrays.terms[at as usize].iter().zip(values) {
                    terms.push(self.cx.array_store(arr, key, value)?);
                }
                self.env.wide_arrays.remember(terms, shape)
            }
            (
                "ite",
                &[
                    (pos, cond),
                    (_, Val::WideArray(a, shape)),
                    (_, Val::WideArray(b, other)),
                ],
            ) if shape == other => {
                let c = self.boolean(sx, pos, cond)?;
                self.choose_wide_array(c, a, b, shape)
            }
            ("=" | "distinct", [(_, Val::WideArray(_, shape)), _, ..]) => {
                let mut ids = Vec::new();
                for &(_, v) in args {
                    let Val::WideArray(at, s) = v else {
                        return Err(bad());
                    };
                    if *shape != s {
                        return Err(bad());
                    }
                    ids.push(at);
                }
                self.comparisons(args.len(), op == "distinct", |this, i, j| {
                    let equal = this.equal_wide_arrays(ids[i], ids[j])?;
                    let equal = this.with_array_congruence(args, equal)?;
                    if op == "distinct" {
                        this.cx.not(equal)
                    } else {
                        Ok(equal)
                    }
                })
            }
            _ => Err(bad()),
        }
    }
}

#[cfg(feature = "prove")]
pub(in crate::smtlib) enum Validation {
    Valid,
    Refine(Vec<Expr>),
    Expired,
}

#[cfg(feature = "prove")]
#[derive(Default)]
pub(in crate::smtlib) struct Coordinates {
    forward: HashMap<Vec<BitVec>, BitVec>,
    reverse: HashMap<BitVec, Vec<BitVec>>,
    populated: bool,
    next: u64,
}

#[cfg(feature = "prove")]
impl Coordinates {
    fn insert(&mut self, key: Vec<BitVec>, tag: BitVec) {
        self.reverse.insert(tag, key.clone());
        self.forward.insert(key, tag);
    }

    /// Give a previously unseen query a fresh native address. Every named
    /// array has its default there. Multiple queries use the same assignment.
    fn tag(&mut self, key: Vec<BitVec>) -> Result<BitVec, Error> {
        if let Some(&tag) = self.forward.get(&key) {
            return Ok(tag);
        }
        loop {
            let tag = BitVec::wrapping_from_u64(Width::W64, self.next);
            self.next = self
                .next
                .checked_add(1)
                .ok_or_else(|| Error::Unsupported("too many wide queries".into()))?;
            if !self.reverse.contains_key(&tag) {
                self.insert(key, tag);
                return Ok(tag);
            }
        }
    }

    pub(in crate::smtlib) fn key(&self, tag: &BitVec) -> Result<&[BitVec], Error> {
        self.reverse
            .get(tag)
            .map(Vec::as_slice)
            .ok_or_else(|| Error::Unsupported("unmapped array entry".into()))
    }
}

#[cfg(feature = "prove")]
impl Arrays {
    pub(in crate::smtlib) fn begin_check(&mut self) -> bool {
        self.model.clear();
        self.validated = 0;
        !self.terms.is_empty()
    }

    pub(in crate::smtlib) fn valid(&self) -> bool {
        self.validated == self.addresses.len()
    }

    /// Reserve all non-default native entries, including extensionality
    /// witnesses that did not appear as address terms in the input.
    pub(in crate::smtlib) fn coordinates(
        &mut self,
        solver: &Solver,
        bits: u32,
    ) -> Result<&mut Coordinates, Error> {
        let coords = self.model.entry(bits).or_default();
        if !coords.populated {
            let mut next = 0u64;
            let widths = Part::Wide(bits).widths()?;
            for (_, arr) in solver.array_model().map(Vec::as_slice).unwrap_or_default() {
                if arr.index_width != Width::W64 {
                    continue;
                }
                for &tag in arr.entries.keys() {
                    if coords.reverse.contains_key(&tag) {
                        continue;
                    }
                    loop {
                        let mut key = widths.iter().map(|&w| BitVec::zero(w)).collect::<Vec<_>>();
                        key[0] = BitVec::wrapping_from_u64(widths[0], next);
                        next = next
                            .checked_add(1)
                            .ok_or_else(|| Error::Unsupported("too many array entries".into()))?;
                        if !coords.forward.contains_key(&key) {
                            coords.insert(key, tag);
                            break;
                        }
                    }
                }
            }
            coords.populated = true;
        }
        Ok(coords)
    }

    pub(in crate::smtlib) fn validate(
        &mut self,
        cx: &mut Context,
        solver: &Solver,
        deadline: Option<Deadline<'_>>,
    ) -> Result<Validation, Error> {
        self.model.clear();
        let expired = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        let mut roots = Vec::new();
        for address in &self.addresses {
            roots.push(address.tag);
            roots.extend_from_slice(&address.limbs);
        }
        if expired() {
            return Ok(Validation::Expired);
        }
        if roots.is_empty() {
            return Ok(Validation::Valid);
        }
        let Some(values) = solver.model_values_until(cx, &roots, deadline)? else {
            return Ok(Validation::Expired);
        };
        let mut by_key = HashMap::new();
        let mut by_tag = HashMap::new();
        let mut pairs = Vec::new();
        let mut tail = values.as_slice();
        for (i, address) in self.addresses.iter().enumerate() {
            if i % 256 == 0 && expired() {
                return Ok(Validation::Expired);
            }
            let tag = tail[0];
            let key = &tail[1..=address.limbs.len()];
            tail = &tail[address.limbs.len() + 1..];
            let (j, t) = *by_key.entry((address.bits, key)).or_insert((i, tag));
            let (k, v) = *by_tag.entry((address.bits, tag)).or_insert((i, key));
            if tag != t {
                pairs.push((i, j));
            }
            if key != v {
                pairs.push((i, k));
            }
            if pairs.len() >= 256 {
                break;
            }
            if i == j && pairs.is_empty() {
                self.model
                    .entry(address.bits)
                    .or_default()
                    .insert(key.to_vec(), tag);
            }
        }
        if expired() {
            return Ok(Validation::Expired);
        }
        if pairs.is_empty() {
            self.validated = self.addresses.len();
            return Ok(Validation::Valid);
        }
        let mut lemmas = Vec::new();
        for (i, j) in pairs {
            let a = &self.addresses[i];
            let b = &self.addresses[j];
            let mut equal = cx.bool(true)?;
            for (&x, &y) in a.limbs.iter().zip(&b.limbs) {
                let same = cx.eq(x, y)?;
                equal = cx.and(equal, same)?;
            }
            let same_tag = cx.eq(a.tag, b.tag)?;
            lemmas.push(cx.eq(equal, same_tag)?);
        }
        Ok(Validation::Refine(lemmas))
    }
}

#[cfg(feature = "prove")]
impl super::Env {
    /// Distinct small values often witness a disequality before expanding
    /// any data-path arithmetic. Replay the entire query, then require the
    /// same full-key validation as a native solver result.
    pub(in crate::smtlib) fn wide_trial(
        &self,
        cx: &mut Context,
        solver: &mut Solver,
        assumptions: &[Expr],
        deadline: Option<Deadline<'_>>,
    ) -> Result<bool, Error> {
        use crate::ConcreteArray;
        let cfg = solver.config();
        let expired = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        if expired()
            || self.wide_arrays.symbols.is_empty()
            || cfg.quick.is_some_and(|q| q.certificate)
            || self.arithmetic.is_some()
            || cx.any_declared()
            || !cfg.congruence
            || cfg.backend.is_some()
            || cfg.simplifier.is_some()
            || !cfg.prove.simplify
            || cfg.prove.certificate
            || cfg.prove.max_nodes == 0
            || cfg.prove.max_conflicts == 0
            || cfg.prove.max_propagations == 0
        {
            return Ok(false);
        }
        let mut model = Vec::new();
        let mut arrays = Vec::new();
        let mut set = |e: Expr, n: u64| -> Result<(), Error> {
            let View::Sym(id) = cx.view(e)? else {
                return Err(Error::Unsupported("expected a scalar symbol".into()));
            };
            let key = cx
                .symbol_key(id)
                .ok_or_else(|| Error::Unsupported("missing scalar symbol".into()))?;
            model.push((key.clone(), BitVec::wrapping_from_u64(cx.width(e)?, n)));
            Ok(())
        };
        for (i, &(_, at)) in self.wide_symbols.iter().enumerate() {
            if i % 256 == 0 && expired() {
                return Ok(false);
            }
            set(self.wides[at as usize].limbs[0], i as u64 + 1)?;
        }
        for (i, a) in self.wide_arrays.addresses.iter().enumerate() {
            if i % 256 == 0 && expired() {
                return Ok(false);
            }
            if matches!(cx.view(a.tag)?, View::Sym(_)) {
                set(a.tag, i as u64 + 1)?;
            }
        }
        for (i, &(_, at, _)) in self.wide_arrays.symbols.iter().enumerate() {
            if i % 256 == 0 && expired() {
                return Ok(false);
            }
            let first = self.wide_arrays.terms[at as usize][0];
            let View::ArraySym(id) = cx.view(cx.handle(cx.array_id(first)?))? else {
                return Ok(false);
            };
            let Some((index, element)) = cx.array_symbol_sort(id) else {
                return Ok(false);
            };
            let Some(key) = cx.array_symbol_key(id) else {
                return Ok(false);
            };
            let default = BitVec::wrapping_from_u64(element, i as u64 + 1);
            arrays.push((key.clone(), ConcreteArray::constant(index, default)));
        }
        solver.try_array_model(cx, assumptions, model, arrays, deadline)
    }
}
