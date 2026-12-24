//! Consumer-defined constraints: facts and predicates a caller guarantees about the values that
//! occur (a path condition, an ABI invariant, a trap known not to happen).
//!
//! A constraint restricts values; it never changes what an operator means. Every proof made under
//! a set of constraints is valid wherever those constraints hold, and the engine reports which
//! constraints each result relied on ([`Reliance`]), so a caller can tell a rewrite valid
//! everywhere from one valid only on the path whose conditions it assumed.
//!
//! Adding a constraint propagates it: backwards from the constrained expression to its operands
//! (so assuming `x + 8 <u 64` bounds `x`, and assuming `(rsp & 15) == 0` makes `rsp`'s low bits
//! known), and between comparisons of the same two expressions (assuming `x <u y` decides
//! `x <=u y` and `y == x`). Propagation is bounded (a fixed number of steps per constraint);
//! stopping early only loses precision.

use core::fmt;
use std::sync::Arc;

use super::backward::{backward, holding};
use super::{FactMap, Facts};
use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::hash::{IdMap, IdSet};
use crate::ops::CmpOp;
use crate::{BitVec, Width};

/// Identifies a constraint of an [`Assumptions`] set: the `k`-th one added is `k`, from 0.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ConstraintId(u32);

impl ConstraintId {
    /// The position of the constraint in its set (0 for the first one added).
    pub fn index(self) -> u32 {
        self.0
    }
}

/// The constraints a result may rely on: every constraint it relies on is included, and possibly
/// others (the set over-approximates). Constraints from the 64th on are tracked together.
///
/// A result with an empty reliance holds everywhere; one relying only on constraints that hold
/// in some scope (for example program-wide invariants, added first) holds in that scope.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Default)]
pub struct Reliance(u64);

/// The bit standing for every constraint from index 63 on.
const REST: u64 = 1 << 63;

impl Reliance {
    /// Relies on nothing.
    pub const NONE: Reliance = Reliance(0);

    pub(crate) fn of(id: ConstraintId) -> Reliance {
        Reliance(if id.0 >= 63 { REST } else { 1 << id.0 })
    }

    /// Whether the result relies on no constraint (it holds everywhere).
    pub fn is_none(self) -> bool {
        self.0 == 0
    }

    /// Whether the result may rely on constraint `id`. `false` is definite.
    pub fn may_use(self, id: ConstraintId) -> bool {
        self.0 & Reliance::of(id).0 != 0
    }

    /// Whether every constraint the result relies on was added before `id` (so the result holds
    /// wherever the constraints before `id` hold). `true` is definite.
    pub fn all_before(self, id: ConstraintId) -> bool {
        if id.0 >= 63 {
            // Constraints from 63 on are tracked together: only "none of them" is definite.
            self.0 & REST == 0
        } else {
            self.0 >> id.0 == 0
        }
    }

    /// The constraints either relies on.
    #[must_use]
    pub fn union(self, o: Reliance) -> Reliance {
        Reliance(self.0 | o.0)
    }

    /// The indices of the constraints it may rely on, below 63; and whether it may rely on some
    /// constraint from 63 on.
    pub fn indices(self) -> (impl Iterator<Item = u32>, bool) {
        let bits = self.0 & !REST;
        (
            (0..63u32).filter(move |i| bits >> i & 1 == 1),
            self.0 & REST != 0,
        )
    }
}

impl core::ops::BitOr for Reliance {
    type Output = Reliance;
    fn bitor(self, o: Reliance) -> Reliance {
        self.union(o)
    }
}

impl core::ops::BitOrAssign for Reliance {
    fn bitor_assign(&mut self, o: Reliance) {
        *self = self.union(o);
    }
}

impl fmt::Debug for Reliance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (low, rest) = self.indices();
        let mut l = f.debug_set();
        l.entries(low);
        if rest {
            l.entry(&format_args!("63.."));
        }
        l.finish()
    }
}

/// Orderings two values can have: each world is an unsigned and a signed order (`<`, `==`, `>`;
/// equal in one means equal in both). A set of worlds is a mask of these bits.
pub(crate) mod worlds {
    use crate::ops::CmpOp;

    const LT_LT: u8 = 1;
    const LT_GT: u8 = 2;
    const GT_LT: u8 = 4;
    const GT_GT: u8 = 8;
    const EQ: u8 = 16;
    pub(crate) const ALL: u8 = 31;

    /// The worlds where `op(a, b)` holds.
    pub(crate) const fn holding(op: CmpOp) -> u8 {
        match op {
            CmpOp::Eq => EQ,
            CmpOp::Ne => LT_LT | LT_GT | GT_LT | GT_GT,
            CmpOp::Ult => LT_LT | LT_GT,
            CmpOp::Ule => LT_LT | LT_GT | EQ,
            CmpOp::Slt => LT_LT | GT_LT,
            CmpOp::Sle => LT_LT | GT_LT | EQ,
        }
    }

    /// The same worlds seen from `(b, a)`.
    pub(crate) const fn swap(m: u8) -> u8 {
        (m & EQ) | ((m & LT_LT) << 3) | ((m & GT_GT) >> 3) | ((m & LT_GT) << 1) | ((m & GT_LT) >> 1)
    }

    /// `op(a, b)` in every world of `m`, if it has one value in all of them.
    pub(crate) const fn decide(m: u8, op: CmpOp) -> Option<bool> {
        let h = holding(op);
        if m & !h == 0 {
            Some(true)
        } else if m & h == 0 {
            Some(false)
        } else {
            None
        }
    }

    /// Whether `m` decides at least one comparison operator (strictly tighter than just sign-sharing).
    pub(crate) const fn is_order(m: u8) -> bool {
        decide(m, CmpOp::Eq).is_some()
            || decide(m, CmpOp::Ult).is_some()
            || decide(m, CmpOp::Ule).is_some()
            || decide(m, CmpOp::Slt).is_some()
            || decide(m, CmpOp::Sle).is_some()
    }

    /// Relational composition of `(x, y) ∈ a` and `(y, z) ∈ b`, yielding possible worlds for `(x, z)`.
    pub(crate) const fn compose(a: u8, b: u8) -> u8 {
        const SAME_SIGN: u8 = LT_LT | EQ | GT_GT;
        const TABLE: [[u8; 5]; 5] = [
            // LT_LT ∘ [LT_LT, LT_GT, GT_LT, GT_GT, EQ]
            [LT_LT, LT_GT, GT_LT, SAME_SIGN, LT_LT],
            // LT_GT ∘ [LT_LT, LT_GT, GT_LT, GT_GT, EQ]
            [LT_GT, 0, SAME_SIGN, LT_GT, LT_GT],
            // GT_LT ∘ [LT_LT, LT_GT, GT_LT, GT_GT, EQ]
            [GT_LT, SAME_SIGN, 0, GT_LT, GT_LT],
            // GT_GT ∘ [LT_LT, LT_GT, GT_LT, GT_GT, EQ]
            [SAME_SIGN, LT_GT, GT_LT, GT_GT, GT_GT],
            // EQ ∘ [LT_LT, LT_GT, GT_LT, GT_GT, EQ]
            [LT_LT, LT_GT, GT_LT, GT_GT, EQ],
        ];
        let mut out = 0u8;
        let mut i = 0;
        while i < 5 {
            if (a >> i) & 1 != 0 {
                let mut j = 0;
                while j < 5 {
                    if (b >> j) & 1 != 0 {
                        out |= TABLE[i][j];
                    }
                    j += 1;
                }
            }
            i += 1;
        }
        out
    }
}

/// IEEE-754 floating-point orderings between two values of the same format: `<`, `==`, `>`, or
/// unordered (at least one NaN). Note `EQ` means `fp.eq` (`+0.0 == -0.0`), not bit equality.
pub(crate) mod fp_worlds {
    use crate::fp::FpOp;

    const LT: u8 = 1;
    const EQ: u8 = 2;
    const GT: u8 = 4;
    const UNORD: u8 = 8;
    pub(crate) const ALL: u8 = 15;

    pub(crate) const fn holding(op: FpOp, holds: bool) -> u8 {
        let m = match op {
            FpOp::Eq => EQ,
            FpOp::Lt => LT,
            FpOp::Le => LT | EQ,
            _ => ALL,
        };
        if holds { m } else { ALL & !m }
    }

    pub(crate) const fn swap(m: u8) -> u8 {
        (m & (EQ | UNORD)) | ((m & LT) << 2) | ((m & GT) >> 2)
    }

    pub(crate) const fn decide(m: u8, op: FpOp) -> Option<bool> {
        let h = holding(op, true);
        if m & !h == 0 {
            Some(true)
        } else if m & h == 0 {
            Some(false)
        } else {
            None
        }
    }

    pub(crate) const fn is_order(m: u8) -> bool {
        decide(m, FpOp::Eq).is_some()
            || decide(m, FpOp::Lt).is_some()
            || decide(m, FpOp::Le).is_some()
            || decide(swap(m), FpOp::Lt).is_some()
            || decide(swap(m), FpOp::Le).is_some()
    }

    /// Relational composition of `(a, b) ∈ x` and `(b, c) ∈ y` for IEEE floats.
    pub(crate) const fn compose(x: u8, y: u8) -> u8 {
        if (x & UNORD) != 0 || (y & UNORD) != 0 {
            return ALL;
        }
        const TABLE: [[u8; 3]; 3] = [
            // LT ∘ [LT, EQ, GT]
            [LT, LT, LT | EQ | GT],
            // EQ ∘ [LT, EQ, GT]
            [LT, EQ, GT],
            // GT ∘ [LT, EQ, GT]
            [LT | EQ | GT, GT, GT],
        ];
        let mut out = 0u8;
        let mut i = 0;
        while i < 3 {
            if (x >> i) & 1 != 0 {
                let mut j = 0;
                while j < 3 {
                    if (y >> j) & 1 != 0 {
                        out |= TABLE[i][j];
                    }
                    j += 1;
                }
            }
            i += 1;
        }
        out
    }
}

/// The contents of an [`Assumptions`] set.
#[derive(Clone, Debug, Default)]
pub(crate) struct Store {
    /// Global declarations used when propagating these constraints.
    pub(crate) declaration_revision: u64,
    /// The constraints as added: an expression and facts its value satisfies.
    pub(crate) seeds: Vec<(Expr, Facts)>,
    /// Facts known per expression (the seeds and what propagation derived from them).
    pub(crate) entries: Vec<(Expr, Facts, Reliance)>,
    /// Set when the constraints contradict each other, with the ones that do.
    pub(crate) infeasible: Option<Reliance>,
    /// Set when propagation stopped at its step bound (some consequences are not derived).
    pub(crate) truncated: bool,
    /// The facts by node index, with the orderings and equality classes propagation found.
    pub(crate) env: Env,
}

impl PartialEq for Store {
    fn eq(&self, o: &Store) -> bool {
        // The rest of `env` is derived from these.
        self.seeds == o.seeds
            && self.entries == o.entries
            && self.env.relations == o.env.relations
            && self.env.root == o.env.root
            && self.infeasible == o.infeasible
            && self.truncated == o.truncated
            && self.declaration_revision == o.declaration_revision
    }
}

/// Constraints assumed to hold, layered over the facts the context derives: facts about
/// expressions ([`assume`](Self::assume)) and 1-bit predicates assumed true or false
/// ([`assume_true`](Self::assume_true), [`assume_false`](Self::assume_false)).
///
/// Cloning is cheap (the contents are shared until one of the clones changes), so a set of
/// invariants can be built once and extended per path: constraints keep their ids in the clone.
/// Conflicting constraints make the set infeasible. A set belongs to the context whose
/// expressions it mentions.
#[derive(Clone, Default)]
pub struct Assumptions {
    pub(crate) store: Arc<Store>,
}

impl PartialEq for Assumptions {
    fn eq(&self, o: &Assumptions) -> bool {
        Arc::ptr_eq(&self.store, &o.store) || *self.store == *o.store
    }
}

impl fmt::Debug for Assumptions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Assumptions")
            .field("constraints", &self.store.seeds)
            .field("infeasible", &self.store.infeasible)
            .finish_non_exhaustive()
    }
}

/// Steps (operand refinements examined) per constraint added.
const STEPS: u32 = 4096;
/// Rounds of re-propagating everything known after a constraint changed something.
const ROUNDS: u32 = 3;

impl Assumptions {
    /// No assumptions.
    pub fn new() -> Self {
        Self::default()
    }

    /// Assumes that the value of `e` satisfies `facts`, and propagates it. The widths must
    /// match; a contradiction marks the set infeasible.
    pub fn assume(
        &mut self,
        cx: &mut Context,
        e: Expr,
        facts: Facts,
    ) -> Result<ConstraintId, Error> {
        let w = cx.width(e)?;
        if facts.width() != w {
            return Err(crate::WidthError::Mismatch {
                left: w.bits(),
                right: facts.width().bits(),
            }
            .into());
        }
        self.add(cx, e, facts)
    }

    /// Assumes that the 1-bit predicate `p` holds (for example a branch condition on the path
    /// taken, or `(rsp & 15) == 0`), and propagates it.
    pub fn assume_true(&mut self, cx: &mut Context, p: Expr) -> Result<ConstraintId, Error> {
        self.predicate(cx, p, true)
    }

    /// Assumes that the 1-bit predicate `p` does not hold (for example a branch condition on the
    /// path not taken, or a [trap guard](crate::traps) on a path that does not fault).
    pub fn assume_false(&mut self, cx: &mut Context, p: Expr) -> Result<ConstraintId, Error> {
        self.predicate(cx, p, false)
    }

    fn predicate(&mut self, cx: &mut Context, p: Expr, v: bool) -> Result<ConstraintId, Error> {
        let w = cx.width(p)?;
        if w != Width::W1 {
            return Err(crate::WidthError::Mismatch {
                left: w.bits(),
                right: 1,
            }
            .into());
        }
        self.add(cx, p, Facts::constant(&BitVec::from_bool(v)))
    }

    fn add(&mut self, cx: &mut Context, e: Expr, facts: Facts) -> Result<ConstraintId, Error> {
        let n = cx.id(e)?;
        self.check_context(cx)?;
        self.refresh(cx)?;
        let id = self.next_id();
        // The context's fact overlay may hold this very set as its key: drop that, so the set
        // is changed in place instead of copied.
        cx.facts.forget(self);
        let store = Arc::make_mut(&mut self.store);
        store.declaration_revision = cx.declaration_revision;
        store.seeds.push((e, facts));
        if store.infeasible.is_none() {
            let facts_before = cx.facts.work;
            let mut p = Propagation {
                overlay: FactMap::default(),
                changed: Vec::new(),
                steps: STEPS,
                closure_steps: 512,
                zone_steps: 512,
                store,
                work: Vec::new(),
                rel_queue: Vec::new(),
                draining_rels: false,
            };
            p.work.push((n, facts, Reliance::of(id)));
            if p.drain(cx)? {
                for _ in 0..ROUNDS {
                    if !p.sweep(cx)? {
                        break;
                    }
                }
            }
            let steps = u64::from(STEPS - p.steps);
            store.env.work += steps + (cx.facts.work - facts_before);
        }
        Ok(id)
    }

    /// Checks (best effort, like every handle check) that the set belongs to `cx`.
    pub(crate) fn check_context(&self, cx: &Context) -> Result<(), Error> {
        if let Some((e, _)) = self.store.seeds.first() {
            cx.id(*e)?;
        }
        Ok(())
    }

    /// Repropagate the original constraints if global symbol declarations changed.
    /// Constraint ids and original seeds are preserved. Facts and simplification queries
    /// refresh automatically; this method also updates this set's propagation diagnostics.
    pub fn refresh(&mut self, cx: &mut Context) -> Result<(), Error> {
        if let std::borrow::Cow::Owned(current) = self.refreshed(cx)? {
            *self = current;
        }
        Ok(())
    }

    pub(crate) fn refreshed<'a>(
        &'a self,
        cx: &mut Context,
    ) -> Result<std::borrow::Cow<'a, Self>, Error> {
        use std::borrow::Cow;
        self.check_context(cx)?;
        if self.is_empty() || self.store.declaration_revision == cx.declaration_revision {
            return Ok(Cow::Borrowed(self));
        }
        if let Some(cached) = &cx.facts.overlay_key
            && cached.store.declaration_revision == cx.declaration_revision
            && cached.store.seeds == self.store.seeds
        {
            return Ok(Cow::Owned(cached.clone()));
        }
        let mut current = Assumptions::new();
        for &(expression, facts) in &self.store.seeds {
            current.assume(cx, expression, facts)?;
        }
        cx.facts.overlay.clear();
        cx.facts.overlay_key = Some(current.clone());
        Ok(Cow::Owned(current))
    }

    /// Whether the constraints contradicted each other at their last propagation.
    /// After global declarations change, [`refresh`](Self::refresh) updates this diagnostic.
    pub fn is_infeasible(&self) -> bool {
        self.store.infeasible.is_some()
    }

    /// The constraints that contradict each other, if they do.
    pub fn conflict(&self) -> Option<Reliance> {
        self.store.infeasible
    }

    /// Whether there are no constraints.
    pub fn is_empty(&self) -> bool {
        self.store.seeds.is_empty()
    }

    /// The number of constraints.
    pub fn len(&self) -> usize {
        self.store.seeds.len()
    }

    /// The id the next constraint added will get.
    pub fn next_id(&self) -> ConstraintId {
        ConstraintId(u32::try_from(self.store.seeds.len()).unwrap_or(u32::MAX))
    }

    /// Constraint `id`: the expression and the facts assumed about it (a predicate assumed true
    /// is its expression with the facts of the constant 1).
    pub fn constraint(&self, id: ConstraintId) -> Option<(Expr, Facts)> {
        self.store.seeds.get(id.0 as usize).copied()
    }

    /// The constraints in order.
    pub fn constraints(&self) -> impl Iterator<Item = (ConstraintId, Expr, Facts)> + '_ {
        self.store
            .seeds
            .iter()
            .enumerate()
            .map(|(i, (e, f))| (ConstraintId(i as u32), *e, *f))
    }

    /// Exact Boolean predicates for the original constraints, in constraint-id order.
    ///
    /// Known bits, unsigned bounds and strides, and signed bounds are all retained.
    /// This exposes scoped premises for consumers such as the native prover or joint
    /// output analysis without making path facts into global symbol declarations.
    /// Propagated consequences are not substituted for the original constraints.
    pub fn predicates(&self, cx: &mut Context) -> Result<Vec<Expr>, Error> {
        self.check_context(cx)?;
        self.constraints()
            .map(|(_, expression, facts)| {
                let id = cx.id(expression)?;
                let predicate = facts_predicate(cx, id, facts)?;
                Ok(cx.handle(predicate))
            })
            .collect()
    }

    /// The work spent propagating the constraints, for a caller that adds many to stop at.
    #[cfg(feature = "prove")]
    pub(crate) fn propagation_work(&self) -> u64 {
        self.store.env.work
    }

    /// Whether propagation stopped at its bound for some constraint, so some consequences were
    /// not derived (results stay sound, just less precise).
    pub fn is_truncated(&self) -> bool {
        self.store.truncated
    }
}

pub(crate) fn facts_predicate(cx: &mut Context, value: u32, facts: Facts) -> Result<u32, Error> {
    use crate::{BinOp, BitVec, CmpOp};
    let width = facts.width();
    if let Some(constant) = facts.as_constant() {
        let constant = cx.mk_const(&constant)?;
        return cx.c_cmp(CmpOp::Eq, value, constant);
    }
    let mut clauses = Vec::new();
    let known = facts.known();
    if !known.known().is_zero() {
        let mask = cx.mk_const(&known.known())?;
        let ones = cx.mk_const(&known.known_one())?;
        let masked = cx.c_bin(BinOp::And, value, mask)?;
        clauses.push(cx.c_cmp(CmpOp::Eq, masked, ones)?);
    }
    let unsigned = facts.urange();
    let lo = unsigned.lo();
    let hi = unsigned.hi();
    if !lo.is_zero() {
        let bound = cx.mk_const(&lo)?;
        clauses.push(cx.c_cmp(CmpOp::Ule, bound, value)?);
    }
    if !hi.is_ones() {
        let bound = cx.mk_const(&hi)?;
        clauses.push(cx.c_cmp(CmpOp::Ule, value, bound)?);
    }
    let stride = unsigned.stride();
    if stride > 1 {
        let bound = cx.mk_const(&lo)?;
        if width.bits() < 64 && stride >> width.bits() != 0 {
            // A stride larger than the whole word can describe only a singleton.
            // Never truncate it into a different modulus, including division by zero.
            clauses.push(cx.c_cmp(CmpOp::Eq, value, bound)?);
        } else if stride.is_power_of_two() {
            let mask = cx.mk_const(&BitVec::wrapping_from_u64(width, stride - 1))?;
            let masked = cx.c_bin(BinOp::And, value, mask)?;
            let residue = cx.c_bin(BinOp::And, bound, mask)?;
            clauses.push(cx.c_cmp(CmpOp::Eq, masked, residue)?);
        } else {
            let delta = cx.c_bin(BinOp::Sub, value, bound)?;
            let modulus = cx.mk_const(&BitVec::wrapping_from_u64(width, stride))?;
            let remainder = cx.c_bin(BinOp::URem, delta, modulus)?;
            let zero = cx.mk_const(&BitVec::zero(width))?;
            clauses.push(cx.c_cmp(CmpOp::Eq, remainder, zero)?);
        }
    }
    let signed = facts.srange();
    if signed.lo() != BitVec::smin(width) {
        let bound = cx.mk_const(&signed.lo())?;
        clauses.push(cx.c_cmp(CmpOp::Sle, bound, value)?);
    }
    if signed.hi() != BitVec::smax(width) {
        let bound = cx.mk_const(&signed.hi())?;
        clauses.push(cx.c_cmp(CmpOp::Sle, value, bound)?);
    }
    let mut predicate = cx.mk_const(&BitVec::from_bool(true))?;
    for clause in clauses {
        predicate = cx.c_bin(BinOp::And, predicate, clause)?;
    }
    Ok(predicate)
}

/// The assumptions in the form the fact overlay reads: assumed facts and orderings by node.
#[derive(Clone, Debug)]
pub(crate) struct Env {
    pub(crate) assumed: IdMap<u32, (Facts, Reliance)>,
    /// Constrained odd products, indexed by the operand whose values they bound.
    pub(super) preimages: IdMap<u32, super::backward::Preimage>,
    pub(super) preimage_inputs: super::Inputs,
    /// Orderings, keyed by `(lower index, higher index)`.
    pub(crate) relations: IdMap<(u32, u32), (u8, Reliance)>,
    /// The lowest node index any assumption mentions (nothing below it can depend on one).
    pub(crate) min: u32,
    pub(crate) infeasible: Option<Reliance>,
    /// Positions in `Store::entries`.
    entry_slot: IdMap<u32, usize>,
    /// Equality classes: each member (never a representative) with its representative and the
    /// constraints the equality rests on.
    pub(crate) root: IdMap<u32, (u32, Reliance)>,
    /// The members of each class, by representative.
    members: IdMap<u32, Vec<u32>>,
    /// Projected bit-slice congruences `(hi, lo, mask, xor_diff, rel)` (`(hi ^ lo) & mask == xor_diff`)
    /// derived from assumed slice/masked equalities.
    pub(crate) slice_rels: Vec<(u32, u32, BitVec, BitVec, Reliance)>,
    /// Assumed modular-offset relations `(member, base, offset, rel)` (`member == base + offset`)
    /// with `base < member` and non-zero `offset`.
    pub(crate) offset_rels: Vec<(u32, u32, BitVec, Reliance)>,
    /// Non-lossy floating-point summary sidecar for nodes with assumed FP constraints (retaining
    /// finite bounds alongside possible NaN without BV hull corruption).
    pub(crate) fp_assumed: IdMap<u32, (crate::fp::FpFormat, super::fp::Floats, Reliance)>,
    /// Assumed IEEE-754 orderings between two classes of format `f`, keyed by `(lo, hi, f)` (`lo < hi`).
    pub(crate) fp_relations: IdMap<(u32, u32, crate::fp::FpFormat), (u8, Reliance)>,
    /// Bounded difference-bound / zone tables (`U(x) - U(y) <= c` and `S(x) - S(y) <= c`).
    pub(crate) zones: super::zone::ZoneTable,
    /// The users, below the entries, of the nodes they are made of.
    cone: Cone,
    /// The work of propagating the constraints so far: entries revisited, users followed and
    /// facts derived.
    work: u64,
}

/// The nodes at and below the entries of a set, each with its users among them. A node is
/// expanded once for the life of the set, and only when a change at or below it has to be
/// followed up to the entries, so adding a constraint does not walk again what the earlier
/// ones are made of.
#[derive(Clone, Debug, Default)]
struct Cone {
    /// Per node met, its last use in `uses` (`NO_USE` for none).
    last: IdMap<u32, u32>,
    /// Each use: the user, and the previous use of the same node.
    uses: Vec<(u32, u32)>,
    /// The nodes met whose operands are not read yet.
    unread: std::collections::BinaryHeap<u32>,
}

/// The end of a list of uses in a [`Cone`].
const NO_USE: u32 = u32::MAX;

impl Cone {
    /// Adds an entry.
    fn insert(&mut self, n: u32) {
        if let std::collections::hash_map::Entry::Vacant(slot) = self.last.entry(n) {
            slot.insert(NO_USE);
            self.unread.push(n);
        }
    }

    /// The nodes with one of `changed` strictly below them. Every changed node
    /// is `lo` or above: operands precede their users, so nothing below `lo` has to be read.
    fn above(&mut self, cx: &Context, lo: u32, changed: &[u32]) -> IdSet<u32> {
        while let Some(&n) = self.unread.peek()
            && n >= lo
        {
            self.unread.pop();
            for c in cx.node(n).children() {
                self.insert(c);
                if let Some(last) = self.last.get_mut(&c) {
                    self.uses.push((n, *last));
                    *last = self.uses.len() as u32 - 1;
                }
            }
        }
        let mut above: IdSet<u32> = IdSet::default();
        let mut stack = changed.to_vec();
        while let Some(n) = stack.pop() {
            let mut at = self.last.get(&n).copied().unwrap_or(NO_USE);
            while at != NO_USE {
                let (user, next) = self.uses[at as usize];
                if above.insert(user) {
                    stack.push(user);
                }
                at = next;
            }
        }
        above
    }
}

impl Default for Env {
    fn default() -> Self {
        Env {
            assumed: IdMap::default(),
            preimages: IdMap::default(),
            preimage_inputs: super::Inputs::EMPTY,
            relations: IdMap::default(),
            entry_slot: IdMap::default(),
            root: IdMap::default(),
            members: IdMap::default(),
            slice_rels: Vec::new(),
            offset_rels: Vec::new(),
            fp_assumed: IdMap::default(),
            fp_relations: IdMap::default(),
            zones: super::zone::ZoneTable::default(),
            cone: Cone::default(),
            work: 0,
            min: u32::MAX,
            infeasible: None,
        }
    }
}

impl Env {
    pub(crate) fn is_empty(&self) -> bool {
        self.assumed.is_empty()
            && self.relations.is_empty()
            && self.root.is_empty()
            && self.slice_rels.is_empty()
            && self.offset_rels.is_empty()
            && self.fp_assumed.is_empty()
            && self.fp_relations.is_empty()
            && self.zones.is_empty()
    }

    /// The IEEE-754 worlds left for `(a, b)` in format `f`, and what they rely on.
    pub(crate) fn fp_relation(
        &self,
        a: u32,
        b: u32,
        f: crate::fp::FpFormat,
    ) -> Option<(u8, Reliance)> {
        if self.fp_relations.is_empty() {
            return None;
        }
        let ((ra, xa), (rb, xb)) = (self.find(a), self.find(b));
        if ra == rb {
            return None;
        }
        let (m, r) = if ra < rb {
            *self.fp_relations.get(&(ra, rb, f))?
        } else {
            let (m, r) = *self.fp_relations.get(&(rb, ra, f))?;
            (fp_worlds::swap(m), r)
        };
        Some((m, r | xa | xb))
    }

    /// The representative of `a`'s equality class, and what the equality rests on.
    pub(crate) fn find(&self, a: u32) -> (u32, Reliance) {
        self.root.get(&a).copied().unwrap_or((a, Reliance::NONE))
    }

    pub(super) fn has_equal_members(&self, representative: u32) -> bool {
        self.members.contains_key(&representative)
    }

    /// The assumed orderings `(a, b, worlds, reliance)` between two classes of equal expressions
    /// (by their representatives, `a` the lower), sorted.
    #[cfg(feature = "prove")]
    pub(crate) fn sorted_relations(&self) -> Vec<(u32, u32, u8, Reliance)> {
        let mut out: Vec<_> = self
            .relations
            .iter()
            .map(|(&(a, b), &(worlds, rel))| (a, b, worlds, rel))
            .collect();
        out.sort_unstable_by_key(|&(a, b, ..)| (a, b));
        out
    }

    /// Canonical `(base, offset, rel)` with `a == base + offset (mod 2^W)`, resolving both
    /// equality classes and `offset_rels`.
    pub(crate) fn offset_of(&self, a: u32, w: Width) -> (u32, BitVec, Reliance) {
        let (rep, r1) = self.find(a);
        if let Some(&(_, base, ref off, r2)) = self.offset_rels.iter().find(|&&(m, ..)| m == rep)
            && off.width() == w
        {
            let (brep, r3) = self.find(base);
            return (brep, *off, r1 | r2 | r3);
        }
        (rep, BitVec::zero(w), r1)
    }

    /// Evaluates `root` to a constant `(val, rel)` when assumed equalities and constant-offset
    /// relations cancel all symbolic terms within a bounded linear/xor cone.
    pub(crate) fn const_diff(&self, cx: &Context, root: u32) -> Option<(BitVec, Reliance)> {
        use crate::expr::OpCode;
        use crate::ops::{BinOp, UnOp};
        if self.root.is_empty() && self.offset_rels.is_empty() {
            return None;
        }
        let n0 = cx.node(root);
        let w = Width::new(n0.width).ok()?;
        if n0.op == OpCode::Xor {
            let ((ra, xa), (rb, xb)) = (self.find(n0.a), self.find(n0.b));
            if ra == rb && !(xa | xb).is_none() {
                return Some((BitVec::zero(w), xa | xb));
            }
        }
        if !matches!(
            n0.op,
            OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Not | OpCode::Mul | OpCode::Shl
        ) {
            return None;
        }
        let one = BitVec::one(w);
        let mut konst = BitVec::zero(w);
        let mut rel = Reliance::NONE;
        let mut terms: Vec<(u32, BitVec)> = Vec::new();
        let mut todo: Vec<(u32, BitVec)> = vec![(root, one)];
        let mut steps = 0usize;
        while let Some((cur, scale)) = todo.pop() {
            if scale.is_zero() {
                continue;
            }
            steps += 1;
            if steps > 24 {
                return None;
            }
            if let Some(cv) = cx.const_val(cur) {
                let prod = BitVec::bin_unchecked(BinOp::Mul, &cv, &scale);
                konst = BitVec::bin_unchecked(BinOp::Add, &konst, &prod);
                continue;
            }
            if cur != root {
                let (rep, r_eq) = self.find(cur);
                if rep != cur {
                    rel |= r_eq;
                    todo.push((rep, scale));
                    continue;
                }
                if let Some(&(_, base, ref off, r_off)) =
                    self.offset_rels.iter().find(|&&(m, ..)| m == cur)
                    && off.width() == w
                {
                    rel |= r_off;
                    let prod = BitVec::bin_unchecked(BinOp::Mul, off, &scale);
                    konst = BitVec::bin_unchecked(BinOp::Add, &konst, &prod);
                    todo.push((base, scale));
                    continue;
                }
            }
            let nd = cx.node(cur);
            match nd.op {
                OpCode::Add => {
                    todo.push((nd.b, scale));
                    todo.push((nd.a, scale));
                }
                OpCode::Sub => {
                    todo.push((nd.b, BitVec::un_unchecked(UnOp::Neg, &scale)));
                    todo.push((nd.a, scale));
                }
                OpCode::Neg => todo.push((nd.a, BitVec::un_unchecked(UnOp::Neg, &scale))),
                OpCode::Not => {
                    konst = BitVec::bin_unchecked(BinOp::Sub, &konst, &scale);
                    todo.push((nd.a, BitVec::un_unchecked(UnOp::Neg, &scale)));
                }
                OpCode::Mul if cx.is_const(nd.a) || cx.is_const(nd.b) => {
                    let (u, cid) = if cx.is_const(nd.b) {
                        (nd.a, nd.b)
                    } else {
                        (nd.b, nd.a)
                    };
                    let cv = cx.const_val(cid)?;
                    todo.push((u, BitVec::bin_unchecked(BinOp::Mul, &scale, &cv)));
                }
                OpCode::Shl if cx.is_const(nd.b) => {
                    let sv = cx.const_val(nd.b)?;
                    let factor = BitVec::bin_unchecked(BinOp::Shl, &one, &sv);
                    if !factor.is_zero() {
                        todo.push((nd.a, BitVec::bin_unchecked(BinOp::Mul, &scale, &factor)));
                    }
                }
                _ => match terms.iter_mut().find(|t| t.0 == cur) {
                    Some(slot) => slot.1 = BitVec::bin_unchecked(BinOp::Add, &slot.1, &scale),
                    None => {
                        if terms.len() >= 8 {
                            return None;
                        }
                        terms.push((cur, scale));
                    }
                },
            }
        }
        if terms.iter().any(|(_, c)| !c.is_zero()) || rel.is_none() {
            return None;
        }
        Some((konst, rel))
    }

    /// The orderings assumed between `a` and `b`, seen from `(a, b)`.
    pub(crate) fn relation(&self, a: u32, b: u32) -> Option<(u8, Reliance)> {
        let ((ra, xa), (rb, xb)) = (self.find(a), self.find(b));
        if ra == rb {
            return (a != b).then_some((worlds::holding(CmpOp::Eq), xa | xb));
        }
        let (m, r) = if ra < rb {
            *self.relations.get(&(ra, rb))?
        } else {
            let (m, r) = *self.relations.get(&(rb, ra))?;
            (worlds::swap(m), r)
        };
        Some((m, r | xa | xb))
    }
}

/// Propagation of one new constraint.
struct Propagation<'p> {
    /// Facts under the assumptions so far (the part above a change is dropped whenever one
    /// happens).
    overlay: FactMap,
    /// Nodes whose facts or orderings changed since the last sweep.
    changed: Vec<u32>,
    steps: u32,
    /// Separate budget for transitive ordering closure so it cannot starve backward steps.
    closure_steps: u32,
    /// Separate budget for difference-bound zone closure steps.
    zone_steps: u32,
    store: &'p mut Store,
    /// Pending requirements: node, facts it must satisfy, and what they rely on.
    work: Vec<(u32, Facts, Reliance)>,
    /// Queued ordering updates `(a, b, worlds, rel)` drained iteratively by [`narrow`].
    rel_queue: Vec<(u32, u32, u8, Reliance)>,
    draining_rels: bool,
}

impl Propagation<'_> {
    /// Facts of `n` under the assumptions so far; `None` if they are infeasible.
    fn current(&mut self, cx: &mut Context, n: u32) -> Option<(Facts, Reliance)> {
        if let Some(v) = cx.const_val(n) {
            return Some((Facts::constant(&v), Reliance::NONE));
        }
        let cap = cx.config().fact_work;
        match cx.overlay_facts(&self.store.env, &mut self.overlay, n, cap) {
            Ok(f) => Some(f),
            Err(rel) => {
                self.infeasible(rel);
                None
            }
        }
    }

    fn infeasible(&mut self, rel: Reliance) {
        let prev = self.store.infeasible.unwrap_or(Reliance::NONE);
        self.store.infeasible = Some(prev | rel);
        self.store.env.infeasible = self.store.infeasible;
        self.work.clear();
    }

    /// Processes pending requirements; whether anything was learned.
    fn drain(&mut self, cx: &mut Context) -> Result<bool, Error> {
        let mut changed = false;
        while let Some((n, req, rel)) = self.work.pop() {
            if self.steps == 0 {
                self.store.truncated = true;
                self.work.clear();
                break;
            }
            self.steps -= 1;
            let Some((cur, cur_rel)) = self.current(cx, n) else {
                self.infeasible(rel);
                return Ok(changed);
            };
            let Some(new) = cur.meet(&req) else {
                self.infeasible(rel | cur_rel);
                return Ok(true);
            };
            let rel = if new == cur {
                // A merge queues the representative's facts for its new
                // member. The overlay already sees them through find(),
                // even if the member has never propagated them to its own
                // operands. Record each such refinement locally once.
                let env = &self.store.env;
                let Some(&(rep, _)) = env.root.get(&n) else {
                    continue;
                };
                if cur_rel.is_none()
                    || cx.node(n).op.arity() == 0
                    || !env.assumed.contains_key(&rep)
                    || env.assumed.get(&n).is_some_and(|(f, _)| *f == cur)
                {
                    continue;
                }
                cur_rel
            } else {
                rel | cur_rel
            };
            self.record(cx, n, new, rel);
            changed = true;
            if !self.record_zone_unary(cx, n, new, rel) {
                return Ok(true);
            }
            if !self.backward(cx, n, new, rel)? {
                return Ok(true);
            }
        }
        Ok(changed)
    }

    /// Feeds unary bounds of `n` into any existing zone tracking `n` and refreshes wrap-safe
    /// offset links in case new bounds unlocked a no-wrap proof.
    fn record_zone_unary(&mut self, cx: &Context, n: u32, f: Facts, rel: Reliance) -> bool {
        if self.store.env.zones.is_empty() {
            return true;
        }
        let (rep, rep_rel) = self.store.env.find(n);
        let mut derived = super::zone::ZoneDerived::default();
        let step = self.store.env.zones.record_unary_facts(
            rep,
            &f,
            rel | rep_rel,
            &mut self.zone_steps,
            &mut derived,
        );
        if !self.handle_zone_step(step, derived) {
            return false;
        }
        let mut derived2 = super::zone::ZoneDerived::default();
        let step2 = super::zone::ZoneTable::refresh_offset_links(
            cx,
            &mut self.store.env,
            f.width(),
            rel | rep_rel,
            &mut self.zone_steps,
            &mut derived2,
        );
        self.handle_zone_step(step2, derived2)
    }

    fn handle_zone_step(
        &mut self,
        step: super::zone::ZoneStep,
        derived: super::zone::ZoneDerived,
    ) -> bool {
        use super::zone::ZoneStep;
        match step {
            ZoneStep::Infeasible(r) => {
                self.infeasible(r);
                return false;
            }
            ZoneStep::Truncated => {
                self.store.truncated = true;
            }
            ZoneStep::Updated | ZoneStep::Unchanged => {}
        }
        for (node, f, r) in derived.unary {
            self.work.push((node, f, r));
        }
        for (op, a, b, r) in derived.relations {
            if !self.relate(op, a, b, true, r) {
                return false;
            }
        }
        for (a, b, off, r) in derived.offsets {
            if !self.add_offset_rel(a, b, off, r) {
                return false;
            }
        }
        true
    }

    /// Stores refined facts for `n`.
    fn record(&mut self, cx: &Context, n: u32, f: Facts, rel: Reliance) {
        let e = cx.handle(n);
        match self.store.env.entry_slot.get(&n) {
            Some(&k) => self.store.entries[k] = (e, f, rel),
            None => {
                self.store
                    .env
                    .entry_slot
                    .insert(n, self.store.entries.len());
                self.store.entries.push((e, f, rel));
                self.store.env.cone.insert(n);
            }
        }
        self.store.env.assumed.insert(n, (f, rel));
        if let Some((operand, _)) = super::backward::odd_product(cx, n) {
            let env = &mut self.store.env;
            let rep = env.find(operand).0;
            super::backward::Preimage::new(n, &f).retain(&mut env.preimages, rep);
            env.preimage_inputs = env
                .preimage_inputs
                .union(cx.facts.base.inputs(operand, cx.wid(operand)));
        }
        self.store.env.min = self.store.env.min.min(n);
        self.invalidate_from(n);
        self.changed.push(n);
        if !self.store.env.offset_rels.is_empty() {
            let (rep, rep_rel) = self.store.env.find(n);
            let mut pushed = Vec::new();
            for (hi, lo, off, orel) in &self.store.env.offset_rels {
                if off.width() != f.width() {
                    continue;
                }
                if *lo == rep || *lo == n {
                    pushed.push((
                        *hi,
                        super::backward::plus_const(&f, off),
                        rel | rep_rel | *orel,
                    ));
                } else if *hi == rep || *hi == n {
                    let neg_off = BitVec::un_unchecked(crate::ops::UnOp::Neg, off);
                    pushed.push((
                        *lo,
                        super::backward::plus_const(&f, &neg_off),
                        rel | rep_rel | *orel,
                    ));
                }
            }
            self.work.extend(pushed);
        }
        // Intersect any non-lossy FP sidecar for `n` with refined BV facts: learning `!nan`
        // immediately recovers finite bounds previously hidden by NaN-hull collapse.
        if let Some(&(fmt, fl, frel)) = self.store.env.fp_assumed.get(&n) {
            let dec = super::fp::decode(fmt, &f);
            match super::fp::Floats::meet(fmt, fl, dec) {
                None => self.infeasible(rel | frel),
                Some(merged) => {
                    if merged != fl {
                        self.store
                            .env
                            .fp_assumed
                            .insert(n, (fmt, merged, rel | frel));
                    }
                    let enc = super::fp::encode_any_nan(fmt, merged);
                    if f.meet(&enc).is_some_and(|m| m != f) {
                        self.work.push((n, enc, rel | frel));
                    }
                }
            }
        }
    }

    /// Records a non-lossy FP summary constraint for node `n`. `false` if infeasible.
    fn record_fp(
        &mut self,
        n: u32,
        fmt: crate::fp::FpFormat,
        fl: super::fp::Floats,
        rel: Reliance,
    ) -> bool {
        let (merged, all_rel) = match self.store.env.fp_assumed.get(&n).copied() {
            Some((old_fmt, old_fl, old_rel)) if old_fmt == fmt => {
                let Some(m) = super::fp::Floats::meet(fmt, old_fl, fl) else {
                    self.infeasible(rel | old_rel);
                    return false;
                };
                if m == old_fl {
                    return true;
                }
                (m, rel | old_rel)
            }
            _ => (fl, rel),
        };
        self.store.env.fp_assumed.insert(n, (fmt, merged, all_rel));
        self.store.env.min = self.store.env.min.min(n);
        self.invalidate_from(n);
        self.changed.push(n);
        true
    }

    /// Records an IEEE-754 ordering relation between `a` and `b` in format `f` and closes
    /// transitive consequences (`fp.lt(a, b) && fp.lt(b, c) => fp.lt(a, c)`). `false` if infeasible.
    fn relate_fp(
        &mut self,
        f: crate::fp::FpFormat,
        op: crate::fp::FpOp,
        a: u32,
        b: u32,
        holds: bool,
        rel: Reliance,
    ) -> bool {
        self.narrow_fp(f, a, b, fp_worlds::holding(op, holds), rel)
    }

    fn narrow_fp(
        &mut self,
        f: crate::fp::FpFormat,
        a: u32,
        b: u32,
        m_init: u8,
        rel: Reliance,
    ) -> bool {
        let mut queue = vec![(a, b, m_init, rel)];
        while let Some((qa, qb, qm, qrel)) = queue.pop() {
            let ((ra, xa), (rb, xb)) = (self.store.env.find(qa), self.store.env.find(qb));
            let qrel = qrel | xa | xb;
            if ra == rb {
                let diag = qm & (fp_worlds::holding(crate::fp::FpOp::Eq, true) | 8);
                if diag == 0 {
                    self.infeasible(qrel);
                    return false;
                }
                continue;
            }
            let (lo, hi, m) = if ra < rb {
                (ra, rb, qm)
            } else {
                (rb, ra, fp_worlds::swap(qm))
            };
            let (old, old_rel) = self
                .store
                .env
                .fp_relations
                .get(&(lo, hi, f))
                .copied()
                .unwrap_or((fp_worlds::ALL, Reliance::NONE));
            let new = old & m;
            if new == 0 {
                self.infeasible(qrel | old_rel);
                return false;
            }
            if new == old {
                continue;
            }
            let all_rel = qrel | old_rel;
            self.store.env.min = self.store.env.min.min(lo);
            self.invalidate_from(lo);
            self.mark_classes(lo, hi);
            self.store
                .env
                .fp_relations
                .insert((lo, hi, f), (new, all_rel));
            if self.closure_steps > 0 && self.store.env.fp_relations.len() <= 128 {
                let mut derived = Vec::new();
                for (&(ea, eb, ef), &(em, erel)) in &self.store.env.fp_relations {
                    if ef != f || (ea, eb) == (lo, hi) {
                        continue;
                    }
                    let (u, v, dm) = if ea == hi {
                        (lo, eb, fp_worlds::compose(new, em))
                    } else if eb == hi {
                        (lo, ea, fp_worlds::compose(new, fp_worlds::swap(em)))
                    } else if eb == lo {
                        (ea, hi, fp_worlds::compose(em, new))
                    } else if ea == lo {
                        (eb, hi, fp_worlds::compose(fp_worlds::swap(em), new))
                    } else {
                        continue;
                    };
                    if dm == fp_worlds::ALL {
                        continue;
                    }
                    if u == v {
                        if (dm & (fp_worlds::holding(crate::fp::FpOp::Eq, true) | 8)) == 0 {
                            self.infeasible(all_rel | erel);
                            return false;
                        }
                        continue;
                    }
                    let (ul, uh, dmo) = if u < v {
                        (u, v, dm)
                    } else {
                        (v, u, fp_worlds::swap(dm))
                    };
                    if let Some(&(ex, _)) = self.store.env.fp_relations.get(&(ul, uh, f)) {
                        if (ex & dmo) != ex {
                            derived.push((ul, uh, dmo, all_rel | erel));
                        }
                    } else if fp_worlds::is_order(dmo) {
                        derived.push((ul, uh, dmo, all_rel | erel));
                    }
                }
                for item in derived {
                    if self.closure_steps == 0 {
                        break;
                    }
                    self.closure_steps -= 1;
                    queue.push(item);
                }
            }
        }
        true
    }

    /// Drops the cached facts that can depend on node `n`: those of `n` and above (operands
    /// always have lower indices than their users).
    fn invalidate_from(&mut self, n: u32) {
        self.overlay.retain_below(n);
    }

    /// Queues what `n`'s operands must satisfy given `r` about `n`, and records an assumed
    /// comparison. `false` if that is infeasible.
    fn backward(
        &mut self,
        cx: &mut Context,
        n: u32,
        r: Facts,
        rel: Reliance,
    ) -> Result<bool, Error> {
        let node = cx.node(n);
        let arity = node.op.arity();
        if arity == 0 {
            return Ok(true);
        }
        let kids: Vec<u32> = node.children().collect();
        let mut facts = [Facts::top(Width::W1); 3];
        let mut all = rel;
        for (k, &c) in kids.iter().enumerate() {
            let Some((f, r)) = self.current(cx, c) else {
                self.infeasible(all);
                return Ok(false);
            };
            facts[k] = f;
            all |= r;
        }
        let op = cx.top_of(n);
        let refs: [&Facts; 3] = [&facts[0], &facts[1], &facts[2]];
        let out = if let super::transfer::TOp::Fp(d) = op {
            let r_fp = self
                .overlay
                .get_fp(n)
                .map(|(fmt, fl, _)| (fmt, fl))
                .or_else(|| {
                    self.store
                        .env
                        .fp_assumed
                        .get(&n)
                        .map(|&(fmt, fl, _)| (fmt, fl))
                })
                .or_else(|| cx.cached_fp(n))
                .filter(|(fmt, _)| match d.op {
                    crate::fp::FpOp::Convert { to, .. } => *fmt == to,
                    _ => *fmt == d.format,
                })
                .map(|(_, fl)| fl);
            let mut arg_fp = [None; 3];
            for (k, &c) in kids.iter().enumerate() {
                if let Some((fmt, fl, frel)) = self.overlay.get_fp(c)
                    && fmt == d.format
                {
                    arg_fp[k] = Some(fl);
                    all |= frel;
                } else if let Some(&(fmt, fl, frel)) = self.store.env.fp_assumed.get(&c)
                    && fmt == d.format
                {
                    arg_fp[k] = Some(fl);
                    all |= frel;
                } else if let Some((fmt, fl)) = cx.cached_fp(c)
                    && fmt == d.format
                {
                    arg_fp[k] = Some(fl);
                }
            }
            let Some((bv_out, fp_out)) =
                super::fp::backward_floats(d, &r, r_fp, &refs[..arity], &arg_fp[..arity])
            else {
                self.infeasible(all);
                return Ok(false);
            };
            if matches!(
                d.op,
                crate::fp::FpOp::Eq | crate::fp::FpOp::Lt | crate::fp::FpOp::Le
            ) && let Some(v) = r.as_constant()
                && !self.relate_fp(d.format, d.op, kids[0], kids[1], !v.is_zero(), all)
            {
                return Ok(false);
            }
            for (k, f_opt) in fp_out.iter().enumerate().take(arity) {
                if let Some((fmt, fl)) = *f_opt
                    && !self.record_fp(kids[k], fmt, fl, all)
                {
                    return Ok(false);
                }
            }
            bv_out
        } else {
            let Some(out) = backward(&op, &r, &refs[..arity]) else {
                self.infeasible(all);
                return Ok(false);
            };
            out
        };
        if let (Some(cmp), Some(v)) = (node.op.as_cmp(), r.as_constant()) {
            let holds = !v.is_zero();
            if !self.relate(cmp, kids[0], kids[1], holds, all) {
                return Ok(false);
            }
            if !matches!(cmp, CmpOp::Eq | CmpOp::Ne) {
                let mut z_derived = super::zone::ZoneDerived::default();
                let z_step = super::zone::ZoneTable::record_cmp(
                    cx,
                    &mut self.store.env,
                    cmp,
                    kids[0],
                    kids[1],
                    holds,
                    all,
                    &mut self.zone_steps,
                    &mut z_derived,
                );
                if !self.handle_zone_step(z_step, z_derived) {
                    return Ok(false);
                }
            }
            if matches!(cmp, CmpOp::Eq | CmpOp::Ne) {
                let is_eq = (cmp == CmpOp::Eq) == holds;
                let (mut px, mut py) = (kids[0], kids[1]);
                struct PureOracle;
                impl crate::invert::Oracle for PureOracle {
                    type Err = ();
                    fn facts(&mut self, _: &mut Context, _: u32) -> Result<Option<Facts>, ()> {
                        Ok(None)
                    }
                    fn charge(&mut self, _: u64) -> Result<(), ()> {
                        Ok(())
                    }
                }
                while let Ok(Some((nx, ny))) =
                    crate::invert::cancel_layer(cx, &mut PureOracle, px, py)
                {
                    (px, py) = (nx, ny);
                }
                if (px, py) != (kids[0], kids[1])
                    && !self.relate(if is_eq { CmpOp::Eq } else { CmpOp::Ne }, px, py, true, all)
                {
                    return Ok(false);
                }
                if is_eq && !self.record_linear_eq(cx, px, py, all) {
                    return Ok(false);
                }
            }
            if (cmp == CmpOp::Eq && holds) || (cmp == CmpOp::Ne && !holds) {
                match crate::engine::pass::context::extract_slice_congruence(cx, kids[0], kids[1]) {
                    crate::engine::pass::context::SliceCheck::Conflict => {
                        self.infeasible(all);
                        return Ok(false);
                    }
                    crate::engine::pass::context::SliceCheck::FullEq(lo, hi) => {
                        if !self.relate(CmpOp::Eq, lo, hi, true, all) {
                            return Ok(false);
                        }
                    }
                    crate::engine::pass::context::SliceCheck::Slice {
                        hi,
                        lo,
                        mask,
                        xor_diff,
                    } => {
                        if self.store.env.slice_rels.len() < 128
                            && !self.store.env.slice_rels.iter().any(|(h, l, m, x, _)| {
                                *h == hi && *l == lo && *m == mask && *x == xor_diff
                            })
                        {
                            self.store.env.min = self.store.env.min.min(hi.min(lo));
                            self.store
                                .env
                                .slice_rels
                                .push((hi, lo, mask, xor_diff, all));
                        }
                    }
                    crate::engine::pass::context::SliceCheck::None => {}
                }
            }
        }
        for (k, f) in out.iter().enumerate().take(arity) {
            if let Some(f) = f {
                self.work.push((kids[k], *f, all));
            }
        }
        Ok(true)
    }

    /// Records that `op(a, b)` has the value `v`. `false` if that is infeasible.
    fn relate(&mut self, op: CmpOp, a: u32, b: u32, v: bool, rel: Reliance) -> bool {
        let (held, swap) = holding(op, v);
        let (a, b) = if swap { (b, a) } else { (a, b) };
        let env = &self.store.env;
        let ((ra, xa), (rb, xb)) = (env.find(a), env.find(b));
        let rel = rel | xa | xb;
        let mut m = worlds::holding(held);
        if ra == rb {
            if m & worlds::holding(CmpOp::Eq) == 0 {
                self.infeasible(rel);
                return false;
            }
            return true;
        }
        let (lo, hi) = if ra < rb {
            (ra, rb)
        } else {
            m = worlds::swap(m);
            (rb, ra)
        };
        self.store.env.min = self.store.env.min.min(a.min(b));
        self.narrow(lo, hi, m, rel)
    }

    /// Narrows the orderings between the classes `lo < hi` to `m`, merging them if only
    /// equality is left, and closing transitive implications iteratively. `false` if infeasible.
    fn narrow(&mut self, lo: u32, hi: u32, m: u8, rel: Reliance) -> bool {
        self.rel_queue.push((lo, hi, m, rel));
        if self.draining_rels {
            return self.store.infeasible.is_none();
        }
        self.draining_rels = true;
        while let Some((qa, qb, qm, qrel)) = self.rel_queue.pop() {
            if self.store.infeasible.is_some() {
                self.rel_queue.clear();
                self.draining_rels = false;
                return false;
            }
            let ((ra, xa), (rb, xb)) = (self.store.env.find(qa), self.store.env.find(qb));
            let qrel = qrel | xa | xb;
            if ra == rb {
                if qm & worlds::holding(CmpOp::Eq) == 0 {
                    self.infeasible(qrel);
                    self.rel_queue.clear();
                    self.draining_rels = false;
                    return false;
                }
                continue;
            }
            let (ul, uh, um) = if ra < rb {
                (ra, rb, qm)
            } else {
                (rb, ra, worlds::swap(qm))
            };
            if !self.narrow_one(ul, uh, um, qrel) {
                self.rel_queue.clear();
                self.draining_rels = false;
                return false;
            }
        }
        self.draining_rels = false;
        self.store.infeasible.is_none()
    }

    fn narrow_one(&mut self, lo: u32, hi: u32, m: u8, rel: Reliance) -> bool {
        let (old, old_rel) = self
            .store
            .env
            .relations
            .get(&(lo, hi))
            .copied()
            .unwrap_or((worlds::ALL, Reliance::NONE));
        let new = old & m;
        if new == 0 {
            self.infeasible(rel | old_rel);
            return false;
        }
        if new == old {
            return true;
        }
        let rel = rel | old_rel;
        // Comparisons over the two classes change: their members all have indices at least
        // their representatives'.
        self.invalidate_from(lo.min(hi));
        self.mark_classes(lo, hi);
        if new == worlds::holding(CmpOp::Eq) {
            self.store.env.relations.remove(&(lo, hi));
            return self.merge(lo, hi, rel);
        }
        self.store.env.relations.insert((lo, hi), (new, rel));
        if self.closure_steps > 0 && self.store.env.relations.len() <= 128 {
            let mut derived = Vec::new();
            for (&(ea, eb), &(em, erel)) in &self.store.env.relations {
                if (ea, eb) == (lo, hi) {
                    continue;
                }
                let (u, v, dm) = if ea == hi {
                    (lo, eb, worlds::compose(new, em))
                } else if eb == hi {
                    (lo, ea, worlds::compose(new, worlds::swap(em)))
                } else if eb == lo {
                    (ea, hi, worlds::compose(em, new))
                } else if ea == lo {
                    (eb, hi, worlds::compose(worlds::swap(em), new))
                } else {
                    continue;
                };
                if u == v {
                    if dm & worlds::holding(CmpOp::Eq) == 0 {
                        self.infeasible(rel | erel);
                        return false;
                    }
                    continue;
                }
                if dm == 0 {
                    self.infeasible(rel | erel);
                    return false;
                }
                let (ul, uh, dmo) = if u < v {
                    (u, v, dm)
                } else {
                    (v, u, worlds::swap(dm))
                };
                if let Some(&(ex, _)) = self.store.env.relations.get(&(ul, uh)) {
                    if (ex & dmo) != ex {
                        derived.push((ul, uh, dmo, rel | erel));
                    }
                } else if worlds::is_order(dmo) {
                    derived.push((ul, uh, dmo, rel | erel));
                }
            }
            for item in derived {
                if self.closure_steps == 0 {
                    break;
                }
                self.closure_steps -= 1;
                self.rel_queue.push(item);
            }
        }
        true
    }

    /// Records every member of the classes of `a` and `b` as changed (their comparisons are).
    fn mark_classes(&mut self, a: u32, b: u32) {
        let env = &self.store.env;
        for r in [a, b] {
            let (rep, _) = env.find(r);
            self.changed.push(rep);
            if let Some(ms) = env.members.get(&rep) {
                self.changed.extend(ms.iter().copied());
            }
        }
    }

    /// Extracts `u == v + offset (mod 2^W)` (or `u == v` when `offset == 0`) from an assumed
    /// equality `lhs == rhs` such as `a - b == 0`, `(a ^ b) == 0`, or `idx == base + 4`.
    fn record_linear_eq(&mut self, cx: &Context, lhs: u32, rhs: u32, rel: Reliance) -> bool {
        use crate::expr::OpCode;
        use crate::ops::{BinOp, UnOp};
        let w = cx.width_of(lhs);
        if w.bits() == 0 {
            return true;
        }
        // `(a ^ b) == 0` => `a == b`.
        let (nl, nr) = (cx.node(lhs), cx.node(rhs));
        if cx.const_val(rhs).is_some_and(|v| v.is_zero()) && nl.op == OpCode::Xor {
            return self.relate(CmpOp::Eq, nl.a, nl.b, true, rel);
        }
        if cx.const_val(lhs).is_some_and(|v| v.is_zero()) && nr.op == OpCode::Xor {
            return self.relate(CmpOp::Eq, nr.a, nr.b, true, rel);
        }
        // Flatten `lhs - rhs == 0` into `konst + sum coeff_i * atom_i == 0`.
        let one = BitVec::one(w);
        let neg_one = BitVec::ones(w);
        let mut konst = BitVec::zero(w);
        let mut terms: Vec<(u32, BitVec)> = Vec::new();
        let mut todo: Vec<(u32, BitVec)> = vec![(rhs, neg_one), (lhs, one)];
        let mut steps = 0usize;
        while let Some((cur, scale)) = todo.pop() {
            if scale.is_zero() {
                continue;
            }
            steps += 1;
            if steps > 16 {
                return true;
            }
            if let Some(cv) = cx.const_val(cur) {
                let prod = BitVec::bin_unchecked(BinOp::Mul, &cv, &scale);
                konst = BitVec::bin_unchecked(BinOp::Add, &konst, &prod);
                continue;
            }
            let nd = cx.node(cur);
            match nd.op {
                OpCode::Add => {
                    todo.push((nd.b, scale));
                    todo.push((nd.a, scale));
                }
                OpCode::Sub => {
                    todo.push((nd.b, BitVec::un_unchecked(UnOp::Neg, &scale)));
                    todo.push((nd.a, scale));
                }
                OpCode::Neg => todo.push((nd.a, BitVec::un_unchecked(UnOp::Neg, &scale))),
                OpCode::Not => {
                    konst = BitVec::bin_unchecked(BinOp::Sub, &konst, &scale);
                    todo.push((nd.a, BitVec::un_unchecked(UnOp::Neg, &scale)));
                }
                _ => match terms.iter_mut().find(|t| t.0 == cur) {
                    Some(slot) => slot.1 = BitVec::bin_unchecked(BinOp::Add, &slot.1, &scale),
                    None => {
                        if terms.len() >= 4 {
                            return true;
                        }
                        terms.push((cur, scale));
                    }
                },
            }
        }
        terms.retain(|(_, c)| !c.is_zero());
        if terms.is_empty() {
            if !konst.is_zero() {
                self.infeasible(rel);
                return false;
            }
            return true;
        }
        // Look for `1 * u + (-1) * v + konst == 0` => `u == v - konst`.
        if let [(t0, c0), (t1, c1)] = &terms[..] {
            let pair = if *c0 == one && *c1 == neg_one {
                Some((*t0, *t1, BitVec::un_unchecked(UnOp::Neg, &konst)))
            } else if *c0 == neg_one && *c1 == one {
                Some((*t1, *t0, BitVec::un_unchecked(UnOp::Neg, &konst)))
            } else {
                None
            };
            if let Some((u, v, off)) = pair {
                return self.add_offset_rel(u, v, off, rel);
            }
        }
        true
    }

    /// Records `u == v + off (mod 2^W)`.
    fn add_offset_rel(&mut self, u: u32, v: u32, off: BitVec, rel: Reliance) -> bool {
        use crate::ops::{BinOp, UnOp};
        let w = off.width();
        let (bu, ou, ru) = self.store.env.offset_of(u, w);
        let (bv, ov, rv) = self.store.env.offset_of(v, w);
        let all = rel | ru | rv;
        // `bu + ou == bv + ov + off` => `bu - bv == ov + off - ou`.
        let net = BitVec::bin_unchecked(
            BinOp::Sub,
            &BitVec::bin_unchecked(BinOp::Add, &ov, &off),
            &ou,
        );
        if bu == bv {
            if !net.is_zero() {
                self.infeasible(all);
                return false;
            }
            return true;
        }
        if net.is_zero() {
            return self.relate(CmpOp::Eq, bu, bv, true, all);
        }
        let (hi, lo, hi_off) = if bu > bv {
            // `bu == bv + net`
            (bu, bv, net)
        } else {
            // `bv == bu - net`
            (bv, bu, BitVec::un_unchecked(UnOp::Neg, &net))
        };
        self.store.env.min = self.store.env.min.min(lo);
        self.invalidate_from(lo);
        // Rewrite any existing entry whose base was `hi` so all offsets point directly to `lo`.
        // Any entry whose resulting offset collapses to zero becomes an exact equality class merge.
        let mut zero_merges: Vec<(u32, u32, Reliance)> = Vec::new();
        self.store.env.offset_rels.retain_mut(|entry| {
            if entry.1 == hi && entry.2.width() == w {
                entry.1 = lo;
                entry.2 = BitVec::bin_unchecked(BinOp::Add, &entry.2, &hi_off);
                entry.3 |= all;
                if entry.2.is_zero() {
                    zero_merges.push((entry.0, lo, entry.3));
                    return false;
                }
            }
            true
        });
        if self.store.env.offset_rels.len() < 128 {
            self.store.env.offset_rels.push((hi, lo, hi_off, all));
        }
        if let Some(&(f_lo, r_lo)) = self.store.env.assumed.get(&lo) {
            self.work
                .push((hi, super::backward::plus_const(&f_lo, &hi_off), all | r_lo));
        }
        if let Some(&(f_hi, r_hi)) = self.store.env.assumed.get(&hi) {
            let neg_off = BitVec::un_unchecked(UnOp::Neg, &hi_off);
            self.work
                .push((lo, super::backward::plus_const(&f_hi, &neg_off), all | r_hi));
        }
        for (member, base, mrel) in zero_merges {
            if !self.relate(CmpOp::Eq, member, base, true, mrel) {
                return false;
            }
        }
        true
    }

    /// Merges the class of `hi` into the class of `lo` (both representatives), because they
    /// are equal by `rel`. `false` if that is infeasible.
    fn merge(&mut self, lo: u32, hi: u32, rel: Reliance) -> bool {
        let env = &mut self.store.env;
        if let Some(product) = env.preimages.remove(&hi) {
            product.retain(&mut env.preimages, lo);
        }
        if let Some(&(f_hi, r_hi)) = env.assumed.get(&hi) {
            self.work.push((lo, f_hi, rel | r_hi));
        }
        if let Some(&(f_lo, r_lo)) = env.assumed.get(&lo) {
            self.work.push((hi, f_lo, rel | r_lo));
        }
        let mut moved = env.members.remove(&hi).unwrap_or_default();
        moved.push(hi);
        for &x in &moved {
            let (_, xr) = env.find(x);
            env.root.insert(x, (lo, xr | rel));
        }
        env.members.entry(lo).or_default().extend(moved);
        // Orderings with `hi` become orderings with `lo`.
        let mut rekey: Vec<((u32, u32), (u8, Reliance))> = env
            .relations
            .iter()
            .filter(|((a, b), _)| *a == hi || *b == hi)
            .map(|(&k, &v)| (k, v))
            .collect();
        rekey.sort_unstable_by_key(|&(k, _)| k);
        for &(k, _) in &rekey {
            env.relations.remove(&k);
        }
        for ((a, b), (m, r)) in rekey {
            // Seen from (hi, other) after the swap below. A merge made by an earlier iteration
            // may have moved either class again, so both sides are looked up afresh.
            let (other, m) = if a == hi {
                (b, m)
            } else {
                (a, worlds::swap(m))
            };
            let env = &self.store.env;
            let ((x, xr), (y, yr)) = (env.find(hi), env.find(other));
            let rel = r | rel | xr | yr;
            let ok = if x == y {
                m & worlds::holding(CmpOp::Eq) != 0 || {
                    self.infeasible(rel);
                    false
                }
            } else if x < y {
                self.narrow(x, y, m, rel)
            } else {
                self.narrow(y, x, worlds::swap(m), rel)
            };
            if !ok {
                return false;
            }
        }
        // Rekey difference-bound zones referencing `hi` onto `lo`.
        if !self.store.env.zones.is_empty() {
            let mut z_derived = super::zone::ZoneDerived::default();
            let z_step =
                self.store
                    .env
                    .zones
                    .merge_nodes(lo, hi, rel, &mut self.zone_steps, &mut z_derived);
            if !self.handle_zone_step(z_step, z_derived) {
                return false;
            }
        }
        // Rekey modular-offset relations referencing `hi` onto `lo`.
        let mut rekey_offsets = Vec::new();
        let mut kept_offsets = Vec::with_capacity(self.store.env.offset_rels.len());
        for entry in self.store.env.offset_rels.drain(..) {
            if entry.0 == hi || entry.1 == hi {
                rekey_offsets.push(entry);
            } else {
                kept_offsets.push(entry);
            }
        }
        self.store.env.offset_rels = kept_offsets;
        for (m, b, off, r) in rekey_offsets {
            let m = if m == hi { lo } else { m };
            let b = if b == hi { lo } else { b };
            if !self.add_offset_rel(m, b, off, r | rel) {
                return false;
            }
        }
        // Rekey projected bit-slice congruences referencing `hi` onto `lo`.
        let old_slices = core::mem::take(&mut self.store.env.slice_rels);
        let mut kept_slices = Vec::with_capacity(old_slices.len());
        for (mut sh, mut sl, mask, xor_diff, mut r) in old_slices {
            if sh == hi {
                sh = lo;
                r |= rel;
            }
            if sl == hi {
                sl = lo;
                r |= rel;
            }
            if sh == sl {
                if !xor_diff.is_zero() {
                    self.infeasible(r);
                    return false;
                }
                continue;
            }
            if sh < sl {
                core::mem::swap(&mut sh, &mut sl);
            }
            if !kept_slices
                .iter()
                .any(|(h, l, m, x, _)| *h == sh && *l == sl && *m == mask && *x == xor_diff)
            {
                kept_slices.push((sh, sl, mask, xor_diff, r));
            }
        }
        self.store.env.slice_rels = kept_slices;
        // Rekey FP ordering relations referencing `hi` onto `lo`.
        if !self.store.env.fp_relations.is_empty() {
            type FpRelEntry = ((u32, u32, crate::fp::FpFormat), (u8, Reliance));
            let mut rekey_fp: Vec<FpRelEntry> = self
                .store
                .env
                .fp_relations
                .iter()
                .filter(|((a, b, _), _)| *a == hi || *b == hi)
                .map(|(&k, &v)| (k, v))
                .collect();
            rekey_fp.sort_unstable_by_key(|&(k, _)| (k.0, k.1));
            for &(k, _) in &rekey_fp {
                self.store.env.fp_relations.remove(&k);
            }
            for ((a, b, f), (m, r)) in rekey_fp {
                let (other, m) = if a == hi {
                    (b, m)
                } else {
                    (a, fp_worlds::swap(m))
                };
                if !self.narrow_fp(f, lo, other, m, r | rel) {
                    return false;
                }
            }
        }
        true
    }

    /// Re-propagates from the recorded facts a change since the last sweep can reach (an entry
    /// whose operands have a changed node below them); whether anything new was learned. Each
    /// entry revisited costs a step.
    fn sweep(&mut self, cx: &mut Context) -> Result<bool, Error> {
        let changed = core::mem::take(&mut self.changed);
        let Some(&lo) = changed.iter().min() else {
            return Ok(false);
        };
        // The overlay also reads the facts of a class's representative at its members.
        // Representatives have the lowest index in their class, so nothing below `lo` changed.
        let env = &self.store.env;
        let mut from = changed;
        from.sort_unstable();
        from.dedup();
        if (from.iter()).any(|i| env.has_equal_members(*i) && env.assumed.contains_key(i)) {
            for k in 0..from.len() {
                if let Some(members) = env.members.get(&from[k]) {
                    from.extend_from_slice(members);
                }
            }
        }
        let above = self.store.env.cone.above(cx, lo, &from);
        self.store.env.work += above.len() as u64;
        // The entries among them, in the order they were recorded.
        let env = &self.store.env;
        let slot = |n: &u32| env.entry_slot.get(n).map(|&k| (k, *n));
        let mut entries: Vec<(usize, u32)> = above.iter().filter_map(slot).collect();
        entries.sort_unstable();
        let mut learned = false;
        for (_, n) in entries {
            if self.store.infeasible.is_some() {
                break;
            }
            if self.steps == 0 {
                self.store.truncated = true;
                break;
            }
            self.steps -= 1;
            let Some((f, rel)) = self.current(cx, n) else {
                return Ok(true);
            };
            if !self.backward(cx, n, f, rel)? {
                return Ok(true);
            }
            learned |= self.drain(cx)?;
        }
        Ok(learned)
    }
}
