//! Bit-level facts: known bits, unsigned and signed ranges, and tri-state proofs.
//!
//! Facts about an expression are sound over-approximations of the set of values it can take.
//! They are computed lazily, iteratively (no recursion), cached per node for the life of the
//! context, and bounded by a per-query work cap: when the cap is reached the answer is `top`
//! (always sound), the nodes whose transfer completed stay cached, and the next query
//! continues from there. Fact queries never create expression nodes.

mod backward;
pub(crate) mod constraint;
pub(crate) mod finite;
pub(crate) mod fp;
mod guarded;
pub(crate) mod known;
mod narrow;
mod range;
#[cfg(test)]
mod tests;
mod transfer;
pub(crate) mod zone;

use core::fmt;
use std::sync::Arc;

pub(crate) use constraint::Env;
#[cfg(feature = "smtlib")]
pub(crate) use constraint::facts_predicate;
pub use constraint::{Assumptions, ConstraintId, Reliance};
pub use known::KnownBits;
pub use range::{SRange, URange};

use crate::error::Error;
use crate::expr::{Context, Expr, OpCode};
use crate::hash::IdMap;
use crate::ops::{CmpOp, CmpOpExt, UnOp};
use crate::{BitVec, Width};
pub(crate) use fp::may_be as fp_may_be;
use range::{sle, slt, ule, ult};
#[cfg(feature = "prove")]
pub(crate) use transfer::add_carry_known;
pub(crate) use transfer::decide as decide_cmp;
use transfer::{TOp, decide, transfer};

/// What is known about the values of a `W`-bit expression: known bits, an unsigned strided
/// interval (the values `lo, lo + stride, …, hi`) and a signed interval. The three are kept
/// consistent with each other (a reduced product): known bits snap the intervals' ends to the
/// nearest values they allow and give the strided interval their known low bits as a residue
/// class; the intervals give the known bits their bounds' common high bits, and the stride its
/// factor of two as known low bits. A value is possible only if every component allows it.
#[derive(Copy, Clone, PartialEq, Eq, Hash)]
pub struct Facts {
    pub(crate) known: KnownBits,
    pub(crate) urange: URange,
    pub(crate) srange: SRange,
}

impl fmt::Debug for Facts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Facts({:?}, u[{}, {}] by {}, s[{}, {}])",
            self.known,
            self.urange.lo(),
            self.urange.hi(),
            self.urange.stride(),
            self.srange.lo(),
            self.srange.hi()
        )
    }
}

impl Facts {
    /// Nothing known.
    pub fn top(w: Width) -> Facts {
        Facts {
            known: KnownBits::unknown(w),
            urange: URange::full(w),
            srange: SRange::full(w),
        }
    }

    /// Exactly one value.
    pub fn constant(v: &BitVec) -> Facts {
        Facts {
            known: KnownBits::constant(v),
            urange: URange::constant(v),
            srange: SRange::constant(v),
        }
    }

    /// Facts from their three components, reduced against each other. `None` if the widths
    /// differ or no value satisfies all three.
    pub fn new(known: KnownBits, urange: URange, srange: SRange) -> Option<Facts> {
        if known.width() != urange.width() || known.width() != srange.width() {
            return None;
        }
        Facts::reduce(known, urange, srange)
    }

    /// Known bits.
    pub fn known(&self) -> KnownBits {
        self.known
    }

    /// The unsigned strided interval.
    pub fn urange(&self) -> URange {
        self.urange
    }

    /// The signed interval.
    pub fn srange(&self) -> SRange {
        self.srange
    }

    /// The facts implied by known bits alone.
    pub fn from_known(k: KnownBits) -> Facts {
        let w = k.width();
        Facts::reduce(k, URange::full(w), SRange::full(w)).unwrap_or_else(|| Facts::top(w))
    }

    /// The width.
    pub fn width(&self) -> Width {
        self.known.width()
    }

    /// The value, if the facts pin exactly one.
    pub fn as_constant(&self) -> Option<BitVec> {
        self.known.as_constant()
    }

    /// Whether `v` is consistent with every component.
    pub fn contains(&self, v: &BitVec) -> bool {
        self.known.contains(v) && self.urange.contains(v) && self.srange.contains(v)
    }

    /// Enumerates every value consistent with all three components, in ascending unsigned
    /// order. Returns `None` if more than `limit` values survive or scanning would exceed
    /// the work bound.
    pub fn enumerate_values(&self, limit: u32) -> Option<Vec<BitVec>> {
        self.enumerate_bounded(limit, None, || {})
    }

    /// Enumerate within the finite search budget, charging each candidate actually inspected.
    fn enumerate_with_work(&self, limit: u32, left: &mut usize) -> Option<Vec<BitVec>> {
        let cap = (*left as u128).min((4 * u128::from(limit)).max(64));
        self.enumerate_bounded(limit, Some(cap), || *left -= 1)
    }

    /// An explicit cap bounds every scan and allows sparse-mask scans up to the cap
    /// regardless of the result limit. Other scans stay proportional to that limit.
    fn enumerate_bounded(
        &self,
        limit: u32,
        scan_cap: Option<u128>,
        mut visit: impl FnMut(),
    ) -> Option<Vec<BitVec>> {
        if limit == 0 {
            return None;
        }
        if let Some(c) = self.as_constant() {
            return Some(vec![c]);
        }
        let usual_budget = (u128::from(limit) * 4).max(64);
        let mask_budget = scan_cap.unwrap_or(usual_budget);
        let range_budget = usual_budget.min(mask_budget);
        let unsigned = self.urange.cardinality().unwrap_or(u128::MAX);
        let signed = self.srange.cardinality().unwrap_or(u128::MAX);
        let span = unsigned.min(signed);
        let unknown = known::count_ones(&self.known.unknown_mask());
        if unknown <= 20 {
            let masks = 1u128 << unknown;
            if masks <= mask_budget && (masks < span || span > range_budget) {
                return self.known.enumerate_where(unknown, limit as usize, |v| {
                    visit();
                    self.urange.contains(v) && self.srange.contains(v)
                });
            }
        }
        if span > range_budget {
            return None;
        }

        // Every possible value lies in each candidate domain. Scan the smallest one,
        // checking only the other components.
        let scan_signed = signed < unsigned;
        let (mut value, stride) = if scan_signed {
            (self.srange.lo(), 1)
        } else {
            (self.urange.lo(), self.urange.stride().max(1))
        };
        let step = BitVec::wrapping_from_u64(self.width(), stride);
        let mut out = Vec::new();
        for _ in 0..span {
            visit();
            let in_other_range = if scan_signed {
                self.urange.contains(&value)
            } else {
                self.srange.contains(&value)
            };
            if in_other_range && self.known.contains(&value) {
                if out.len() == limit as usize {
                    return None;
                }
                out.push(value);
            }
            value = BitVec::bin_unchecked(crate::BinOp::Add, &value, &step);
        }
        if scan_signed && self.srange.lo().msb() && !self.srange.hi().msb() {
            // The negative and nonnegative portions are already individually sorted.
            let negatives = out.partition_point(|v| v.msb());
            out.rotate_left(negatives);
        }
        Some(out)
    }

    /// Facts true of both (the intersection); `None` if contradictory or of different widths.
    pub fn meet(&self, o: &Facts) -> Option<Facts> {
        if self.width() != o.width() {
            return None;
        }
        // Facts are always reduced, so when one refines the other it is the meet.
        if self.refines(o) {
            return Some(*self);
        }
        if o.refines(self) {
            return Some(*o);
        }
        Facts::reduce(
            self.known.meet(&o.known)?,
            self.urange.meet(&o.urange)?,
            self.srange.meet(&o.srange)?,
        )
    }

    /// Whether every value `self` allows, `o` allows too, component by component.
    fn refines(&self, o: &Facts) -> bool {
        let (k, ok) = (&self.known, &o.known);
        let bits = |a: &BitVec, b: &BitVec| known::bv_and(a, &known::bv_not(b)).is_zero();
        bits(&ok.known_zero(), &k.known_zero())
            && bits(&ok.known_one(), &k.known_one())
            && self.urange.within(&o.urange)
            && sle(&o.srange.lo(), &self.srange.lo())
            && sle(&self.srange.hi(), &o.srange.hi())
    }

    /// Facts true of either (the hull); `None` if the widths differ.
    pub fn join(&self, o: &Facts) -> Option<Facts> {
        (self.width() == o.width()).then(|| self.hull(o))
    }

    /// `join` for operands known to have the same width.
    pub(crate) fn hull(&self, o: &Facts) -> Facts {
        let w = self.width();
        Facts::reduce(
            self.known.hull(&o.known),
            self.urange.hull(&o.urange),
            self.srange.hull(&o.srange),
        )
        .unwrap_or_else(|| Facts::top(w))
    }

    pub(crate) fn meet_known(&self, k: &KnownBits) -> Option<Facts> {
        Facts::reduce(self.known.meet(k)?, self.urange, self.srange)
    }

    pub(crate) fn meet_urange(&self, u: &URange) -> Option<Facts> {
        Facts::reduce(self.known, self.urange.meet(u)?, self.srange)
    }

    /// The reduced product: tightens each component with the others. `None` if the
    /// components are contradictory (no value satisfies all three).
    pub(crate) fn reduce(k: KnownBits, u: URange, s: SRange) -> Option<Facts> {
        match k.width().bits() {
            ..=64 => narrow::reduce::<u64>(&k, &u, &s),
            65..=128 => narrow::reduce::<u128>(&k, &u, &s),
            _ => Facts::reduce_wide(k, u, s),
        }
    }

    /// `reduce` at any width, on `BitVec`s.
    pub(crate) fn reduce_wide(mut k: KnownBits, mut u: URange, mut s: SRange) -> Option<Facts> {
        let w = k.width();
        let sign = BitVec::smin(w);
        let flip = |v: &BitVec| known::bv_xor(v, &sign);
        for _ in 0..3 {
            let before = (k, u, s);
            // Known bits move each unsigned end to the nearest value they allow, and their known
            // low bits are a residue class of the stride. (With no bit known, nothing moves.)
            if !k.known().is_zero() {
                u = u.meet(&URange::new(
                    k.next_member(&u.lo())?,
                    k.prev_member(&u.hi())?,
                )?)?;
                let t = k.known_low_prefix().min(63);
                if t > 0 {
                    let m = 1u64 << t;
                    u = u.meet_class(k.known_one().limbs()[0] & (m - 1), m)?;
                }
                // Likewise for the signed ends (signed order is unsigned order with the sign
                // bit flipped).
                let ks = k.sign_flipped();
                s = s.meet(&SRange::new(
                    flip(&ks.next_member(&flip(&s.lo()))?),
                    flip(&ks.prev_member(&flip(&s.hi()))?),
                )?)?;
            }
            // The unsigned values fix their bounds' common high bits, and a stride with the
            // factor 2^a their low a bits.
            k = k.meet(&prefix_bits(&u.lo(), &u.hi()))?;
            let a = u.stride().trailing_zeros();
            if u.stride() >= 2 && a > 0 {
                k = k.meet(&KnownBits::low_bits_of(&u.lo(), a))?;
            }
            // A signed range on one side of zero orders like an unsigned one.
            let zero = BitVec::zero(w);
            let non_negative = sle(&zero, &s.lo());
            let negative = slt(&s.hi(), &zero);
            if non_negative || negative {
                k = k.meet(&prefix_bits(&s.lo(), &s.hi()))?;
                u = u.meet(&URange::new(s.lo(), s.hi())?)?;
            }
            // An unsigned range on one side of the sign boundary is also a signed range.
            let smax = BitVec::smax(w);
            if ule(&u.hi(), &smax) || ult(&smax, &u.lo()) {
                s = s.meet(&SRange::new(u.lo(), u.hi())?)?;
            }
            // A round that changed nothing is a fixed point.
            if before == (k, u, s) {
                break;
            }
        }
        Some(Facts {
            known: k,
            urange: u,
            srange: s,
        })
    }
}

/// Transfer functions over facts, for hosts composing their own (for example the known bits of
/// an extension operation): the facts of an operator's result for every operand value inside
/// the operands' facts. Sound; as precise as the context's own.
impl Facts {
    /// Facts of `op(a)`.
    pub fn apply_un(op: UnOp, a: &Facts) -> Result<Facts, crate::WidthError> {
        BitVec::apply_un(op, &BitVec::zero(a.width()))?;
        Ok(transfer(&TOp::Un(op), &[a]))
    }

    /// Facts of `op(a, b)`.
    pub fn apply_bin(op: crate::BinOp, a: &Facts, b: &Facts) -> Result<Facts, crate::WidthError> {
        same_width(a, b)?;
        Ok(transfer(&TOp::Bin(op), &[a, b]))
    }

    /// Facts of the 1-bit comparison `op(a, b)`.
    pub fn apply_cmp(
        op: impl Into<CmpOpExt>,
        a: &Facts,
        b: &Facts,
    ) -> Result<Facts, crate::WidthError> {
        same_width(a, b)?;
        let (op, swap) = op.into().canonical();
        let (a, b) = if swap { (b, a) } else { (a, b) };
        Ok(transfer(&TOp::Cmp(op), &[a, b]))
    }

    /// Facts of the zero extension to `to` bits (`to` at least the width).
    pub fn zext(&self, to: Width) -> Result<Facts, crate::WidthError> {
        if to == self.width() {
            return Ok(*self);
        }
        crate::BitVec::zero(self.width()).zext(to)?;
        Ok(transfer(&TOp::Zext(to), &[self]))
    }

    /// Facts of the sign extension to `to` bits (`to` at least the width).
    pub fn sext(&self, to: Width) -> Result<Facts, crate::WidthError> {
        if to == self.width() {
            return Ok(*self);
        }
        crate::BitVec::zero(self.width()).sext(to)?;
        Ok(transfer(&TOp::Sext(to), &[self]))
    }

    /// Facts of bits `[lo, lo + len)`.
    pub fn extract(&self, lo: u16, len: Width) -> Result<Facts, crate::WidthError> {
        crate::BitVec::zero(self.width()).extract(lo, len)?;
        Ok(transfer(&TOp::Extract { lo, width: len }, &[self]))
    }

    /// Facts of `hi · 2^L + lo`.
    pub fn concat(hi: &Facts, lo: &Facts) -> Result<Facts, crate::WidthError> {
        crate::BitVec::concat(&BitVec::zero(hi.width()), &BitVec::zero(lo.width()))?;
        Ok(transfer(&TOp::Concat, &[hi, lo]))
    }

    /// Facts of `c ? t : f` (`c` of 1 bit).
    pub fn select(c: &Facts, t: &Facts, f: &Facts) -> Result<Facts, crate::WidthError> {
        crate::BitVec::select(
            &BitVec::zero(c.width()),
            &BitVec::zero(t.width()),
            &BitVec::zero(f.width()),
        )?;
        Ok(transfer(&TOp::Select, &[c, t, f]))
    }
}

/// The same transfers on known bits alone (through [`Facts`]: the result may be sharper than
/// a bits-only transfer, never less sound).
impl KnownBits {
    /// Known bits of `op(a)`.
    pub fn apply_un(op: UnOp, a: &KnownBits) -> Result<KnownBits, crate::WidthError> {
        Ok(Facts::apply_un(op, &Facts::from_known(*a))?.known)
    }

    /// Known bits of `op(a, b)`.
    pub fn apply_bin(
        op: crate::BinOp,
        a: &KnownBits,
        b: &KnownBits,
    ) -> Result<KnownBits, crate::WidthError> {
        Ok(Facts::apply_bin(op, &Facts::from_known(*a), &Facts::from_known(*b))?.known)
    }
}

fn same_width(a: &Facts, b: &Facts) -> Result<(), crate::WidthError> {
    if a.width() == b.width() {
        Ok(())
    } else {
        Err(crate::WidthError::Mismatch {
            left: a.width().bits(),
            right: b.width().bits(),
        })
    }
}

/// Known bits shared by every value in `[lo, hi]` (unsigned): the common high bits.
fn prefix_bits(lo: &BitVec, hi: &BitVec) -> KnownBits {
    let w = lo.width();
    let diff = known::bv_xor(lo, hi);
    let p = known::leading_zeros(&diff);
    let mask = known::high_mask(w, p);
    KnownBits::from_masks(
        known::bv_and(&known::bv_not(lo), &mask),
        known::bv_and(lo, &mask),
    )
}

/// A three-valued answer. `Unknown` is always a correct answer.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum Truth {
    /// Proved true.
    True,
    /// Proved false.
    False,
    /// Not decided.
    Unknown,
}

impl Truth {
    fn from_opt(b: Option<bool>) -> Truth {
        match b {
            Some(true) => Truth::True,
            Some(false) => Truth::False,
            None => Truth::Unknown,
        }
    }
}

impl core::ops::Not for Truth {
    type Output = Truth;
    /// The logical negation (`Unknown` stays `Unknown`).
    fn not(self) -> Truth {
        match self {
            Truth::True => Truth::False,
            Truth::False => Truth::True,
            Truth::Unknown => Truth::Unknown,
        }
    }
}

/// A question about expression values, answered by [`Context::prove`].
#[derive(Copy, Clone, Debug)]
#[non_exhaustive]
pub enum Query<'q> {
    /// The value is zero.
    IsZero(Expr),
    /// The value is not zero.
    IsNonZero(Expr),
    /// Bit `bit` has value `value`.
    Bit {
        /// The expression.
        e: Expr,
        /// The bit index.
        bit: u16,
        /// The value asked about.
        value: bool,
    },
    /// The two values are equal.
    Eq(Expr, Expr),
    /// The comparison holds.
    Cmp(CmpOpExt, Expr, Expr),
    /// The value is in `[lo, hi]` (unsigned).
    InURange {
        /// The expression.
        e: Expr,
        /// Lower bound.
        lo: &'q BitVec,
        /// Upper bound.
        hi: &'q BitVec,
    },
    /// The value is in `[lo, hi]` (signed).
    InSRange {
        /// The expression.
        e: Expr,
        /// Lower bound.
        lo: &'q BitVec,
        /// Upper bound.
        hi: &'q BitVec,
    },
    /// The value is a multiple of `2^log2`.
    Aligned {
        /// The expression.
        e: Expr,
        /// Alignment exponent.
        log2: u16,
    },
    /// `e & mask == e`.
    MaskRedundant {
        /// The expression.
        e: Expr,
        /// The mask.
        mask: &'q BitVec,
    },
    /// The unsigned value fits in `bits` bits.
    FitsUnsigned {
        /// The expression.
        e: Expr,
        /// Number of bits.
        bits: u16,
    },
    /// The signed value fits in `bits` bits.
    FitsSigned {
        /// The expression.
        e: Expr,
        /// Number of bits.
        bits: u16,
    },
    /// The facts pin the value to one constant.
    IsConstant(Expr),
    /// `e` is an injective function of its subexpression `of`: with every value that does not
    /// depend on `of` held fixed, distinct values put in place of `of` give distinct values of
    /// `e`. Proved through a chain of invertible layers from `of` up to `e` (operators
    /// injective in one operand with the others fixed, such as `x ^ k`, `x * k` for odd `k`,
    /// rotations, `zext`, declared extension operations, and triangular maps such as
    /// `h ^ ((h >>u 32) >>u (h >>u 60))`); `False` when `e` does not depend on `of` or is
    /// narrower than it.
    Injective {
        /// The expression.
        e: Expr,
        /// The subexpression it is read as a function of.
        of: Expr,
    },
    /// `e` is a bijective function of its subexpression `of`: injective (see
    /// [`Query::Injective`]), of the same width. `False` when `e` does not depend on `of` or
    /// their widths differ.
    Bijective {
        /// The expression.
        e: Expr,
        /// The subexpression it is read as a function of.
        of: Expr,
    },
}

/// An answer from [`Context::prove_under`]: the truth value, and the constraints it relies on
/// (none for `Unknown`).
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
#[non_exhaustive]
pub struct Proof {
    /// The answer.
    pub truth: Truth,
    /// The constraints the answer relies on.
    pub relies_on: Reliance,
}

/// A suspended post-order traversal. Each frame remembers the next operand to visit.
#[derive(Clone, Debug)]
struct Pending {
    root: u32,
    stack: Vec<(u32, u8)>,
}

#[derive(Clone, Debug, Default)]
struct PendingWalks {
    full: Vec<Pending>,
    displaced: IdMap<u32, Bookmark>,
    // Under contention keep one return edge per unfinished dependency. Disjoint
    // walks can then unwind their displaced frames without retracing the DAG.
    // Overlapping walks may replace an edge, so check the owner before use.
    parents: IdMap<u32, SavedParent>,
}

#[derive(Clone, Copy, Debug)]
struct SavedParent {
    root: u32,
    frame: (u32, u8),
}

#[derive(Clone, Copy, Debug)]
struct Bookmark {
    // Another root may still have the full walk through this dependency.
    branch: u32,
    // Otherwise continue at the deepest dependency this root already reached.
    frame: (u32, u8),
}

/// End points for both kinds of fact work during a single query, shared by scoped
/// transfers and any base-fact queries on which they depend.
#[derive(Clone, Copy)]
struct FactLimit {
    work: u64,
    steps: u64,
}

impl PendingWalks {
    fn resume(&mut self, root: u32) -> Pending {
        if let Some(pos) = self.full.iter().position(|walk| walk.root == root) {
            return self.full.remove(pos);
        }
        let frame = if let Some(mark) = self.displaced.remove(&root) {
            if mark.branch != root
                && let Some(shared) = self.take_shared(root, mark.branch)
            {
                return shared;
            }
            mark.frame
        } else {
            (root, 0)
        };
        let stack = if frame.0 == root {
            vec![frame]
        } else {
            // The zero cursor marks a restart at the root if no saved parent
            // is available when this dependency finishes.
            vec![(root, 0), frame]
        };
        Pending { root, stack }
    }

    fn suspend(&mut self, walk: Pending) {
        if self.full.len() == MAX_PENDING_ROOTS {
            let old = self.full.remove(0);
            self.save_frame(&old);
        }
        self.full.push(walk);
    }

    fn save_frame(&mut self, walk: &Pending) {
        if let Some(&frame) = walk.stack.last() {
            let branch = walk.stack.get(1).map_or(walk.root, |&(id, _)| id);
            self.displaced.insert(walk.root, Bookmark { branch, frame });
        }
    }

    fn take_shared(&mut self, root: u32, child: u32) -> Option<Pending> {
        // A walk suspended inside this same dependency already has its
        // postorder stack. Move it across instead of rediscovering the cone.
        let pos = self
            .full
            .iter()
            .position(|other| other.stack.get(1).is_some_and(|&(id, _)| id == child))?;
        let mut other = self.full.remove(pos);
        self.save_frame(&other);
        other.root = root;
        // The intermediate parents between this root and child will be
        // revisited against the completed facts when the shared stack unwinds.
        other.stack[0] = (root, 0);
        Some(other)
    }

    fn descend(&mut self, walk: &mut Pending, child: u32) {
        if let Some(shared) = self.take_shared(walk.root, child) {
            *walk = shared;
        } else {
            if self.full.len() == MAX_PENDING_ROOTS || !self.displaced.is_empty() {
                let frame = *walk.stack.last().expect("descending from a parent");
                self.parents.insert(
                    child,
                    SavedParent {
                        root: walk.root,
                        frame,
                    },
                );
            }
            walk.stack.push((child, 0));
        }
    }

    fn finish_frame(&mut self, walk: &mut Pending) {
        let (id, _) = walk.stack.pop().expect("completed a pending frame");
        self.displaced.remove(&id);
        if let Some(parent) = self.parents.remove(&id)
            && parent.root == walk.root
            && walk.stack.as_slice() == [(walk.root, 0)]
        {
            // The child has completed. Its parent had already processed every
            // earlier operand when it descended, so its saved cursor is valid.
            if parent.frame.0 == walk.root {
                walk.stack[0] = parent.frame;
            } else {
                walk.stack.push(parent.frame);
            }
        }
    }

    fn clear(&mut self) {
        self.full.clear();
        self.displaced.clear();
        self.parents.clear();
    }

    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.full.is_empty() && self.displaced.is_empty() && self.parents.is_empty()
    }
}

// Edge and cache probes are much cheaper than transfers. Bound both costs while letting
// a 1,000-transfer call descend an ordinary 100,000-node arithmetic chain.
const WALK_STEPS_PER_TRANSFER: u64 = 128;
const MAX_PENDING_ROOTS: usize = 4;

/// Facts of width up to 64 as seven words: the known zero and one bits, the unsigned bounds and
/// stride, and the signed bounds.
fn to_words(f: &Facts) -> [u64; 7] {
    let w = |v: BitVec| v.limbs()[0];
    [
        w(f.known.known_zero()),
        w(f.known.known_one()),
        w(f.urange.lo()),
        w(f.urange.hi()),
        f.urange.stride(),
        w(f.srange.lo()),
        w(f.srange.hi()),
    ]
}

/// The facts of width `w` (at most 64) from their seven words.
fn from_words(w: Width, x: &[u64; 7]) -> Facts {
    let v = |x: u64| BitVec::from_canonical_u64(w, x);
    Facts {
        known: KnownBits::from_masks(v(x[0]), v(x[1])),
        urange: URange::from_raw(v(x[2]), v(x[3]), x[4]),
        srange: SRange::from_bounds(v(x[5]), v(x[6])),
    }
}

/// Facts stored compactly: seven words up to 64 bits, whole beyond.
#[derive(Clone, Debug)]
enum Packed {
    Narrow([u64; 7]),
    Wide(Box<Facts>),
}

impl Packed {
    fn new(f: &Facts) -> Packed {
        if f.width().bits() <= 64 {
            Packed::Narrow(to_words(f))
        } else {
            Packed::Wide(Box::new(*f))
        }
    }

    /// The facts, of width `w`.
    fn get(&self, w: Width) -> Facts {
        match self {
            Packed::Narrow(x) => from_words(w, x),
            Packed::Wide(f) => **f,
        }
    }
}

/// Facts and the constraints they rely on per node, packed: the overlays of facts under
/// assumptions, plus a sparse non-lossy floating-point sidecar.
#[derive(Clone, Debug, Default)]
pub(crate) struct FactMap {
    pending: PendingWalks,
    bv: IdMap<u32, (Packed, Reliance)>,
    fp: IdMap<u32, (crate::fp::FpFormat, fp::Floats, Reliance)>,
}

impl FactMap {
    /// The entry of node `i`, of width `w`.
    pub(crate) fn get(&self, i: u32, w: Width) -> Option<(Facts, Reliance)> {
        self.bv.get(&i).map(|(p, r)| (p.get(w), *r))
    }

    pub(crate) fn get_fp(&self, i: u32) -> Option<(crate::fp::FpFormat, fp::Floats, Reliance)> {
        self.fp.get(&i).copied()
    }

    pub(crate) fn contains_key(&self, i: u32) -> bool {
        self.bv.contains_key(&i)
    }

    pub(crate) fn insert(&mut self, i: u32, (f, r): (Facts, Reliance)) {
        self.bv.insert(i, (Packed::new(&f), r));
    }

    pub(crate) fn insert_fp(
        &mut self,
        i: u32,
        fmt: crate::fp::FpFormat,
        fl: fp::Floats,
        r: Reliance,
    ) {
        self.fp.insert(i, (fmt, fl, r));
    }

    pub(crate) fn clear(&mut self) {
        self.pending.clear();
        self.bv.clear();
        self.fp.clear();
    }

    /// Drops the entries of nodes `n` and above.
    pub(crate) fn retain_below(&mut self, n: u32) {
        self.pending.full.retain(|walk| walk.root < n);
        self.pending.displaced.retain(|&root, _| root < n);
        self.pending.parents.retain(|_, parent| parent.root < n);
        self.bv.retain(|&k, _| k < n);
        if !self.fp.is_empty() {
            self.fp.retain(|&k, _| k < n);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Inputs {
    // Two exact, sorted symbol IDs (equal for a singleton). For larger sets
    // the first word is the unused node ID and the second is a membership mask.
    first: u32,
    second: u32,
}

impl Inputs {
    const EMPTY: Self = Self {
        first: u32::MAX,
        second: 0,
    };
    const UNKNOWN: Self = Self {
        first: u32::MAX,
        second: u32::MAX,
    };

    fn symbol(id: u32) -> Self {
        Self {
            first: id,
            second: id,
        }
    }

    fn exact_pair(self) -> bool {
        self.first != u32::MAX
    }

    fn mask(self) -> u32 {
        if self.exact_pair() {
            let bit = |id: u32| 1u32 << (id.wrapping_mul(0x9e37_79b9) >> 27);
            bit(self.first) | bit(self.second)
        } else {
            self.second
        }
    }

    fn union(self, other: Self) -> Self {
        if self == Self::EMPTY {
            return other;
        }
        if self == other || other == Self::EMPTY {
            return self;
        }
        if self.exact_pair() && other.exact_pair() {
            let first = self.first.min(other.first);
            let second = self.second.max(other.second);
            if [self.first, self.second, other.first, other.second]
                .into_iter()
                .all(|i| i == first || i == second)
            {
                return Self { first, second };
            }
        }
        Self {
            first: u32::MAX,
            second: self.mask() | other.mask(),
        }
    }

    fn may_overlap(self, other: Self) -> bool {
        if self == Self::EMPTY || other == Self::EMPTY {
            false
        } else if self.exact_pair() && other.exact_pair() {
            self.first == other.first
                || self.first == other.second
                || self.second == other.first
                || self.second == other.second
        } else {
            self.mask() & other.mask() != 0
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct CachedFacts<T> {
    value: T,
    /// Symbolic inputs to the expression, recorded during its base transfer.
    inputs: Inputs,
}

/// Base facts per node, stored compactly: facts of width up to 64 bits as seven words (the known
/// zero and one bits, the ranges' bounds and the stride) instead of 512-bit values, wider ones
/// whole.
/// Entries are appended in the order they are computed (bottom-up), and found through a slot per
/// node index, so a query walks both tables mostly in order.
#[derive(Clone, Debug, Default)]
struct BaseFacts {
    /// Per node index: 0 if not cached, else `1 + k` for entry `k` of `narrow` (nodes of width up
    /// to 64) or of `wide`.
    slot: Vec<u32>,
    narrow: Vec<CachedFacts<[u64; 7]>>,
    wide: Vec<CachedFacts<Facts>>,
    /// Sparse non-lossy floating-point sidecar for FP nodes (empty when there are no FP nodes).
    fp: IdMap<u32, (crate::fp::FpFormat, fp::Floats)>,
    /// The nodes with an entry.
    live: usize,
}

impl BaseFacts {
    fn contains(&self, i: u32) -> bool {
        self.slot.get(i as usize).is_some_and(|&s| s != 0)
    }

    /// The facts of node `i`, of width `w`.
    fn get(&self, i: u32, w: Width) -> Option<Facts> {
        let k = (*self.slot.get(i as usize)?).checked_sub(1)? as usize;
        if w.bits() > 64 {
            return Some(self.wide[k].value);
        }
        Some(from_words(w, &self.narrow[k].value))
    }

    fn get_fp(&self, i: u32) -> Option<(crate::fp::FpFormat, fp::Floats)> {
        self.fp.get(&i).copied()
    }

    fn insert_fp(&mut self, i: u32, fmt: crate::fp::FpFormat, fl: fp::Floats) {
        self.fp.insert(i, (fmt, fl));
    }

    /// The known-zero and known-one words of node `i`, of width at most 64.
    fn known_words(&self, i: u32) -> Option<[u64; 2]> {
        let k = (*self.slot.get(i as usize)?).checked_sub(1)? as usize;
        let x = &self.narrow.get(k)?.value;
        Some([x[0], x[1]])
    }

    /// The known bits of node `i`, of width `w`, without the other facts.
    fn known(&self, i: u32, w: Width) -> Option<KnownBits> {
        let k = (*self.slot.get(i as usize)?).checked_sub(1)? as usize;
        if w.bits() > 64 {
            return Some(self.wide[k].value.known);
        }
        let x = &self.narrow[k].value;
        Some(KnownBits::from_masks(
            BitVec::from_canonical_u64(w, x[0]),
            BitVec::from_canonical_u64(w, x[1]),
        ))
    }

    fn inputs(&self, i: u32, width: u16) -> Inputs {
        let Some(k) = self.slot.get(i as usize).and_then(|s| s.checked_sub(1)) else {
            return Inputs::UNKNOWN;
        };
        if width <= 64 {
            self.narrow[k as usize].inputs
        } else {
            self.wide[k as usize].inputs
        }
    }

    fn insert(&mut self, i: u32, f: Facts, inputs: Inputs) {
        let i = i as usize;
        if i >= self.slot.len() {
            self.slot.resize(i + 1, 0);
        }
        let narrow = f.width().bits() <= 64;
        let at = self.slot[i].checked_sub(1).map(|k| k as usize);
        if !narrow {
            let f = CachedFacts { value: f, inputs };
            match at {
                Some(k) => self.wide[k] = f,
                None => {
                    self.wide.push(f);
                    self.slot[i] = self.wide.len() as u32;
                    self.live += 1;
                }
            }
            return;
        }
        let x = CachedFacts {
            value: to_words(&f),
            inputs,
        };
        match at {
            Some(k) => self.narrow[k] = x,
            None => {
                self.narrow.push(x);
                self.slot[i] = self.narrow.len() as u32;
                self.live += 1;
            }
        }
    }

    fn clear(&mut self) {
        self.slot.clear();
        self.narrow.clear();
        self.wide.clear();
        self.fp.clear();
        self.live = 0;
    }

    /// Forgets the nodes `len` and above, at the cost of what is forgotten: their entries
    /// are left behind in the tables, which are packed again (`width_of` a node's width) once
    /// more than half of their entries belong to no node.
    fn truncate(&mut self, len: usize, width_of: impl Fn(u32) -> Width) {
        if !self.fp.is_empty() {
            self.fp.retain(|&k, _| (k as usize) < len);
        }
        if len >= self.slot.len() {
            return;
        }
        self.live -= self.slot[len..].iter().filter(|&&s| s != 0).count();
        self.slot.truncate(len);
        if self.narrow.len() + self.wide.len() <= 2 * self.live.max(64) {
            return;
        }
        let (mut narrow, mut wide) = (Vec::new(), Vec::new());
        for (i, s) in self.slot.iter_mut().enumerate() {
            let Some(k) = s.checked_sub(1) else { continue };
            if width_of(i as u32).bits() > 64 {
                wide.push(self.wide[k as usize]);
                *s = wide.len() as u32;
            } else {
                narrow.push(self.narrow[k as usize]);
                *s = narrow.len() as u32;
            }
        }
        self.narrow = narrow;
        self.wide = wide;
    }
}

/// The per-context fact cache: base facts per node, one overlay for the most recent
/// assumption set (keyed by an exact copy of it), and the resumable capped computation.
#[derive(Clone, Debug, Default)]
pub(crate) struct FactCache {
    base: BaseFacts,
    overlay: FactMap,
    overlay_key: Option<Assumptions>,
    pending: PendingWalks,
    /// Fact work units spent so far (transfers or batches of traversal steps).
    pub(crate) work: u64,
    /// Edges and cache probes for base and scoped queries, accumulated across suspensions.
    walk_steps: u64,
    /// Queries answered imprecisely because a work cap was reached (never reset).
    pub(crate) capped: u64,
    /// Nodes the overlay walks visited (never reset; for tests of its cost).
    #[cfg(test)]
    pub(crate) walked: u64,
}

impl FactCache {
    /// Stops keying the overlay by `a` (if it is), so `a` can change without a copy.
    pub(crate) fn forget(&mut self, a: &Assumptions) {
        if self
            .overlay_key
            .as_ref()
            .is_some_and(|k| Arc::ptr_eq(&k.store, &a.store))
        {
            self.overlay_key = None;
            self.overlay.clear();
        }
    }

    pub(crate) fn clear(&mut self) {
        self.base.clear();
        self.overlay.clear();
        self.overlay_key = None;
        self.pending.clear();
    }

    /// Forgets the nodes `len` and above (a rollback): their facts, and everything under
    /// assumptions, which may be about them.
    pub(crate) fn truncate(&mut self, len: usize, width_of: impl Fn(u32) -> Width) {
        self.base.truncate(len, width_of);
        self.overlay.clear();
        self.overlay_key = None;
        self.pending.clear();
    }
}

impl Context {
    pub(crate) fn top_of(&self, i: u32) -> TOp {
        let n = self.node(i);
        let w = self.width_of(i);
        match n.op {
            OpCode::Const => TOp::Const(self.const_val(i).unwrap_or(BitVec::zero(w))),
            OpCode::Sym => TOp::Top(w),
            OpCode::Zext => TOp::Zext(w),
            OpCode::Sext => TOp::Sext(w),
            OpCode::Extract => TOp::Extract {
                lo: n.b as u16,
                width: w,
            },
            OpCode::Concat => TOp::Concat,
            OpCode::Select => TOp::Select,
            op => {
                if let Some(u) = op.as_un() {
                    TOp::Un(u)
                } else if let Some(b) = op.as_bin() {
                    TOp::Bin(b)
                } else if let Some(c) = op.as_cmp() {
                    TOp::Cmp(c)
                } else if let Some(d) = self.fp_desc(i) {
                    TOp::Fp(d)
                } else {
                    TOp::Top(w)
                }
            }
        }
    }

    /// The facts of node `i` from the given operand facts alone: [`Self::transfer_at`] without
    /// the refinements that read other nodes' cached facts. For facts computed over a region
    /// whose operands stand for other values than their own (an unknown input, say).
    pub(crate) fn transfer_local(&self, i: u32, args: &[&Facts]) -> Facts {
        let op = self.top_of(i);
        if self.node(i).op == OpCode::Concat {
            return transfer(&op, args);
        }
        self.transfer_at(i, &op, args)
    }

    /// Runs the transfer function of node `i` over facts of its children taken from `get`.
    fn transfer_node_with_fp(
        &self,
        i: u32,
        get: impl Fn(u32) -> Facts,
        get_fp: impl Fn(u32) -> Option<(crate::fp::FpFormat, fp::Floats)>,
    ) -> (Facts, Option<(crate::fp::FpFormat, fp::Floats)>) {
        let op = self.top_of(i);
        let n = self.node(i);
        let mut kids = [Facts::top(Width::W1); 3];
        let mut k = 0;
        for c in n.children() {
            kids[k] = get(c);
            k += 1;
        }
        let refs: [&Facts; 3] = [&kids[0], &kids[1], &kids[2]];
        self.transfer_at_with_fp(i, &op, &refs[..k], &get_fp)
    }

    /// [`Self::transfer_at`] augmented with non-lossy FP summary sidecar propagation.
    fn transfer_at_with_fp(
        &self,
        i: u32,
        op: &TOp,
        args: &[&Facts],
        get_fp: &dyn Fn(u32) -> Option<(crate::fp::FpFormat, fp::Floats)>,
    ) -> (Facts, Option<(crate::fp::FpFormat, fp::Floats)>) {
        let n = self.node(i);
        if let TOp::Fp(d) = *op {
            let mut fp_args = [None; 3];
            for (k, c) in n.children().enumerate() {
                if let Some((fmt, fl)) = get_fp(c)
                    && fmt == d.format
                {
                    fp_args[k] = Some(fl);
                }
            }
            return fp::transfer_floats(&d, args, &fp_args[..args.len()], n.a == n.b);
        }
        let mut bv = self.transfer_at(i, op, args);
        let mut side = None;
        let w = self.width_of(i);
        match n.op {
            OpCode::Xor if args.len() == 2 => {
                let smin = BitVec::smin(w);
                let other = if self.const_val(n.a).as_ref() == Some(&smin) {
                    Some(n.b)
                } else if self.const_val(n.b).as_ref() == Some(&smin) {
                    Some(n.a)
                } else {
                    None
                };
                if let Some(u) = other
                    && let Some((fmt, fl)) = get_fp(u)
                    && fmt.width() == w
                {
                    side = Some((fmt, fp::Floats::negated(fmt, fl)));
                }
            }
            OpCode::And if args.len() == 2 => {
                let smax = BitVec::smax(w);
                let other = if self.const_val(n.a).as_ref() == Some(&smax) {
                    Some(n.b)
                } else if self.const_val(n.b).as_ref() == Some(&smax) {
                    Some(n.a)
                } else {
                    None
                };
                if let Some(u) = other
                    && let Some((fmt, fl)) = get_fp(u)
                    && fmt.width() == w
                {
                    side = Some((fmt, fp::Floats::abs_val(fmt, fl)));
                }
            }
            OpCode::Or if args.len() == 2 => {
                // `copysign(a, b)` is encoded as `(a & smax) | (b & smin)`.
                let smax = BitVec::smax(w);
                let smin = BitVec::smin(w);
                let extract_masked = |id: u32, mask: &BitVec| -> Option<u32> {
                    let cn = self.node(id);
                    if cn.op != OpCode::And {
                        return None;
                    }
                    if self.const_val(cn.a).as_ref() == Some(mask) {
                        Some(cn.b)
                    } else if self.const_val(cn.b).as_ref() == Some(mask) {
                        Some(cn.a)
                    } else {
                        None
                    }
                };
                let copysign_pair = match (extract_masked(n.a, &smax), extract_masked(n.b, &smin)) {
                    (Some(mag), Some(_)) => Some((mag, 1usize)),
                    _ => match (extract_masked(n.b, &smax), extract_masked(n.a, &smin)) {
                        (Some(mag), Some(_)) => Some((mag, 0usize)),
                        _ => None,
                    },
                };
                if let Some((mag, sign_idx)) = copysign_pair
                    && let Some((fmt, fl)) = get_fp(mag)
                    && fmt.width() == w
                {
                    let abs = fp::Floats::abs_val(fmt, fl);
                    let sign_kb = args[sign_idx].known();
                    let sign_zero = sign_kb.known_zero().msb();
                    let sign_one = sign_kb.known_one().msb();
                    let res = if sign_zero {
                        abs
                    } else if sign_one {
                        fp::Floats::negated(fmt, abs)
                    } else {
                        fp::Floats::join(fmt, abs, fp::Floats::negated(fmt, abs))
                    };
                    side = Some((fmt, res));
                }
            }
            OpCode::Select if args.len() == 3 => {
                let f1 = get_fp(n.b);
                let f2 = get_fp(n.c);
                let joined = match (f1, f2) {
                    (Some((fmt1, fl1)), Some((fmt2, fl2))) if fmt1 == fmt2 => {
                        Some((fmt1, fp::Floats::join(fmt1, fl1, fl2)))
                    }
                    (Some((fmt, fl)), None) => {
                        let dec = fp::decode(fmt, args[2]);
                        Some((fmt, fp::Floats::join(fmt, fl, dec)))
                    }
                    (None, Some((fmt, fl))) => {
                        let dec = fp::decode(fmt, args[1]);
                        Some((fmt, fp::Floats::join(fmt, dec, fl)))
                    }
                    _ => None,
                };
                if let Some((fmt, fl)) = joined
                    && fmt.width() == w
                {
                    side = Some((fmt, fl));
                }
            }
            OpCode::Eq | OpCode::Ne if args.len() == 2 => {
                let pair = match (self.const_val(n.a), self.const_val(n.b)) {
                    (Some(c), None) => Some((n.b, c)),
                    (None, Some(c)) => Some((n.a, c)),
                    _ => None,
                };
                if let Some((u, c)) = pair
                    && let Some((fmt, fl)) = get_fp(u)
                    && fmt.width() == c.width()
                    && !fp::Floats::contains(fmt, &fl, &c)
                {
                    let eq = false;
                    let ans = if n.op == OpCode::Eq { eq } else { !eq };
                    bv = Facts::constant(&BitVec::from_bool(ans));
                }
            }
            _ => {}
        }
        (bv, side)
    }

    /// The facts of node `i` (whose operator is `op`) from its operands' facts: the transfer
    /// function, or for an extension node its operation's known bits (exact when every
    /// argument is).
    pub(crate) fn transfer_at(&self, i: u32, op: &TOp, args: &[&Facts]) -> Facts {
        let n = self.node(i);
        // A symbol: what the host declared of it, else nothing.
        if let Some(k) = self.declared_at(i) {
            return Facts::from_known(k);
        }
        if n.op == OpCode::Add && n.a == n.b && args.len() == 2 {
            // `a + a` is `a << 1`, whose transfer knows the low bit (an addition's does not
            // know its operands are one value).
            let one = Facts::constant(&BitVec::one(args[0].width()));
            return transfer(&TOp::Bin(crate::ops::BinOp::Shl), &[args[0], &one]);
        }
        if n.op == OpCode::Mul && args.len() == 2 {
            let mut f = transfer(op, args);
            if n.a == n.b {
                // A square: its low bits follow from its operand's, and where it cannot wrap it is
                // at least 0 (a product's transfer does not know the operands are one value).
                f = f.meet(&square_known(args[0])).unwrap_or(f);
                let inner = self.node(n.a);
                if inner.op == OpCode::Mul && inner.a == inner.b && args[0].width().bits() >= 4 {
                    // Any fourth power `u^4` is `0` (even `u`) or `1` (odd `u`) modulo 16, so
                    // bits 1, 2, and 3 are all zero regardless of `u`.
                    let w = args[0].width();
                    let z = known::bv_and(&known::low_mask(w, 4), &known::bv_not(&BitVec::one(w)));
                    let q4 = KnownBits::from_masks(z, BitVec::zero(w));
                    f = f.meet_known(&q4).unwrap_or(f);
                }
                return square_range(args[0]).and_then(|g| f.meet(&g)).unwrap_or(f);
            }
            if args[0].width().bits() > 1 && self.opposite_bit0(n.a, n.b) {
                // A product of opposite-parity values (`u * (u + 1)`, `u * ~u`, `(x ^ 2) * (x ^ 5)`)
                // always has an even result (bit 0 == 0).
                let w = args[0].width();
                let even = KnownBits::from_masks(BitVec::one(w), BitVec::zero(w));
                f = f.meet_known(&even).unwrap_or(f);
            }
            return f;
        }
        if n.op == OpCode::Select {
            let mut f = transfer(op, args);
            if let Some(g) = self.min_max_bound(i, args) {
                f = f.meet(&g).unwrap_or(f);
            }
            if let Some(g) = self.nonzero_select_bound(i, args) {
                f = f.meet(&g).unwrap_or(f);
            }
            if let Some(g) = self.abs_and_sat_bound(i, args) {
                f = f.meet(&g).unwrap_or(f);
            }
            return f;
        }
        if n.op == OpCode::Concat {
            let f = transfer(op, args);
            return self
                .wide_product_bound(i)
                .and_then(|g| f.meet(&g))
                .unwrap_or(f);
        }
        if n.op == OpCode::LShr {
            let f = transfer(op, args);
            return self
                .self_shift_bound(i, args)
                .and_then(|g| f.meet(&g))
                .unwrap_or(f);
        }
        if n.op == OpCode::Xor && args.len() == 2 {
            for (source, shifted, facts) in [(n.a, n.b, args[0]), (n.b, n.a, args[1])] {
                if self.node(shifted).op == OpCode::LShr
                    && !facts.contains(&BitVec::zero(facts.width()))
                    && self.positive_right_shift_of(shifted, source)
                {
                    // A positive logical right shift cannot reach the
                    // source's highest set bit, so XOR preserves that bit.
                    let f = transfer(op, args);
                    return f
                        .meet_urange(
                            &URange::new(BitVec::one(f.width()), BitVec::ones(f.width())).unwrap(),
                        )
                        .unwrap_or(f);
                }
            }
        }
        let Some((_, k)) = n.op.as_ext() else {
            return transfer(op, args);
        };
        let w = self.width_of(i);
        let Some(o) = self.registry.as_deref().and_then(|r| r.op_at(n.aux)) else {
            return Facts::top(w);
        };
        // Exact when every argument is.
        let vals: Option<Vec<BitVec>> = args.iter().map(|f| f.as_constant()).collect();
        if let Some(vals) = vals {
            return match crate::ext::run_eval(o, &vals) {
                Ok(out) if out.get(k).is_some_and(|v| v.width() == w) => Facts::constant(&out[k]),
                _ => Facts::top(w),
            };
        }
        let widths: Vec<Width> = args.iter().map(|f| f.width()).collect();
        let Ok(sig) = o.signature(&widths) else {
            return Facts::top(w);
        };
        let kb: Vec<KnownBits> = args.iter().map(|f| f.known).collect();
        match crate::ext::run_known_bits(o, &sig, &kb) {
            Ok(out) => out
                .get(k)
                .filter(|kb| kb.width() == w)
                .map_or(Facts::top(w), |kb| Facts::from_known(*kb)),
            Err(_) => Facts::top(w),
        }
    }

    /// Match at most four logical shifts of exactly `source`, with at least
    /// one globally positive count. Counts may depend on the source. Literal
    /// counts, nonwrapping offsets of constant shifts, and cached base facts
    /// avoid untracked conditional dependencies or extra fact traversal.
    fn positive_right_shift_of(&self, mut shifted: u32, source: u32) -> bool {
        let mut positive = false;
        for _ in 0..4 {
            let n = self.node(shifted);
            if n.op != OpCode::LShr {
                return false;
            }
            positive |= self.globally_positive_shift_count(n.b);
            shifted = n.a;
            if shifted == source {
                return positive;
            }
        }
        false
    }

    fn globally_positive_shift_count(&self, i: u32) -> bool {
        if let Some(c) = self.const_val(i) {
            return !c.is_zero();
        }
        if self
            .cached_facts(i)
            .is_some_and(|f| !f.urange.lo().is_zero())
        {
            return true;
        }
        // `offset + (v >>u k)` can be checked without fetching conditional
        // facts of the count. An offset alone is insufficient if it wraps.
        let n = self.node(i);
        if n.op != OpCode::Add {
            return false;
        }
        let (raw, offset) = match (self.const_val(n.a), self.const_val(n.b)) {
            (Some(c), _) => (n.b, c),
            (_, Some(c)) => (n.a, c),
            _ => return false,
        };
        if offset.is_zero() {
            return false;
        }
        let raw = self.node(raw);
        if raw.op != OpCode::LShr {
            return false;
        }
        let Some(count) = self.const_val(raw.b) else {
            return false;
        };
        let count = count.to_u64().unwrap_or(u64::MAX).min(u64::from(u32::MAX)) as u32;
        let maximum = known::bv_lshr(&BitVec::ones(offset.width()), count);
        ule(&maximum, &known::bv_not(&offset))
    }

    /// A select choosing between the two operands of its own ordered comparison is a minimum or
    /// maximum (`select(p <u q, p, q)` is `umin(p, q)`): the range of the choice is then bounded
    /// on both sides, which the join of the arms alone does not give.
    fn min_max_bound(&self, i: u32, args: &[&Facts]) -> Option<Facts> {
        let n = self.node(i);
        let c = self.node(n.a);
        let op = c.op.as_cmp()?;
        let min = if (n.b, n.c) == (c.a, c.b) {
            true
        } else if (n.b, n.c) == (c.b, c.a) {
            false
        } else {
            return None;
        };
        let (t, f) = (args[1], args[2]);
        let w = t.width();
        let pick = |x: BitVec, y: BitVec, less: fn(&BitVec, &BitVec) -> bool, low: bool| {
            if less(&x, &y) == low { x } else { y }
        };
        match op {
            CmpOp::Ult | CmpOp::Ule => {
                let (a, b) = (t.urange, f.urange);
                let lo = pick(a.lo(), b.lo(), ult, min);
                let hi = pick(a.hi(), b.hi(), ult, min);
                Facts::new(KnownBits::unknown(w), URange::new(lo, hi)?, SRange::full(w))
            }
            CmpOp::Slt | CmpOp::Sle => {
                let (a, b) = (t.srange, f.srange);
                let lo = pick(a.lo(), b.lo(), slt, min);
                let hi = pick(a.hi(), b.hi(), slt, min);
                Facts::new(KnownBits::unknown(w), URange::full(w), SRange::new(lo, hi)?)
            }
            _ => None,
        }
    }

    /// A select guarding against zero (`select(u == 0, k, u)` or `select(u == 0, k, zext(u))`,
    /// and `!=` swapped) excludes `0` from the `u != 0` arm before joining the two arms, so
    /// division-by-zero guards like `select(x == 0, 1, x)` get unsigned lower bound `>= 1`.
    fn nonzero_select_bound(&self, i: u32, args: &[&Facts]) -> Option<Facts> {
        if args.len() != 3 {
            return None;
        }
        let n = self.node(i);
        let c = self.node(n.a);
        let op = c.op.as_cmp()?;
        let is_zero_node = |id: u32| self.const_val(id).is_some_and(|v| v.is_zero());
        let u = if is_zero_node(c.b) {
            c.a
        } else if is_zero_node(c.a) {
            c.b
        } else {
            return None;
        };
        let (zero_arg, nz_node, nz_arg) = match op {
            CmpOp::Eq => (args[1], n.c, args[2]),
            CmpOp::Ne => (args[2], n.b, args[1]),
            _ => return None,
        };
        let matches_u =
            nz_node == u || (self.node(nz_node).op == OpCode::Zext && self.node(nz_node).a == u);
        if !matches_u {
            return None;
        }
        let w = nz_arg.width();
        let nz_range = URange::new(BitVec::one(w), BitVec::ones(w))?;
        Some(match nz_arg.meet_urange(&nz_range) {
            Some(refined_nz) => zero_arg.hull(&refined_nz),
            None => *zero_arg,
        })
    }

    /// Tightens `abs(x)` (`select(x <s 0, -x, x)` and signed-zero variants), `usub_sat(x, y)`
    /// (`select(x <u y, 0, x - y)`), and `uadd_sat(x, y)` (`select(x + y <u x, ones, x + y)`).
    fn abs_and_sat_bound(&self, i: u32, args: &[&Facts]) -> Option<Facts> {
        if args.len() != 3 {
            return None;
        }
        let n = self.node(i);
        let c = self.node(n.a);
        let op = c.op.as_cmp()?;
        let w = self.width_of(i);
        let is_zero = |id: u32| self.const_val(id).is_some_and(|v| v.is_zero());
        let is_ones = |id: u32| self.const_val(id).is_some_and(|v| v.is_ones());
        let is_neg_of = |neg_id: u32, x_id: u32| {
            let nn = self.node(neg_id);
            (nn.op == OpCode::Neg && nn.a == x_id)
                || (nn.op == OpCode::Sub && is_zero(nn.a) && nn.b == x_id)
        };
        // 1. `abs(x)`: `select(x <s 0 | x <=s 0, -x, x)` or `select(0 <s x | 0 <=s x, x, -x)`.
        let abs_x = if is_neg_of(n.b, n.c)
            && matches!(op, CmpOp::Slt | CmpOp::Sle)
            && c.a == n.c
            && is_zero(c.b)
        {
            Some(args[2])
        } else if is_neg_of(n.c, n.b)
            && matches!(op, CmpOp::Slt | CmpOp::Sle)
            && is_zero(c.a)
            && c.b == n.b
        {
            Some(args[1])
        } else {
            None
        };
        if let Some(xf) = abs_x {
            let zero = BitVec::zero(w);
            let smin = BitVec::smin(w);
            let (slo, shi) = (xf.srange.lo(), xf.srange.hi());
            let neg = |v: &BitVec| BitVec::un_unchecked(crate::ops::UnOp::Neg, v);
            if slo == smin {
                if shi == smin {
                    return Some(Facts::constant(&smin));
                }
                let lo = if slt(&shi, &zero) { neg(&shi) } else { zero };
                return Facts::reduce(
                    KnownBits::unknown(w),
                    URange::new(lo, smin)?,
                    SRange::full(w),
                );
            }
            let (lo, hi) = if !slo.msb() {
                (slo, shi)
            } else if sle(&shi, &zero) {
                (neg(&shi), neg(&slo))
            } else {
                let nslo = neg(&slo);
                (zero, if ult(&nslo, &shi) { shi } else { nslo })
            };
            return Facts::reduce(
                KnownBits::unknown(w),
                URange::new(lo, hi)?,
                SRange::new(lo, hi)?,
            );
        }
        let base_facts = |id: u32| -> Option<Facts> {
            self.const_val(id)
                .map(|v| Facts::constant(&v))
                .or_else(|| self.cached_facts(id))
        };
        // 2. `usub_sat(x, y)`: `select(x <u= y, 0, x - y)` or `select(y <u= x, x - y, 0)`.
        let usub = if is_zero(n.b) && self.node(n.c).op == OpCode::Sub {
            let sub = self.node(n.c);
            (matches!(op, CmpOp::Ult | CmpOp::Ule) && c.a == sub.a && c.b == sub.b)
                .then_some((sub.a, sub.b))
        } else if is_zero(n.c) && self.node(n.b).op == OpCode::Sub {
            let sub = self.node(n.b);
            (matches!(op, CmpOp::Ult | CmpOp::Ule) && c.a == sub.b && c.b == sub.a)
                .then_some((sub.a, sub.b))
        } else {
            None
        };
        if let Some((x_id, y_id)) = usub {
            let (xf, yf) = (base_facts(x_id)?, base_facts(y_id)?);
            let sat = |a: &BitVec, b: &BitVec| {
                if ult(a, b) {
                    BitVec::zero(w)
                } else {
                    BitVec::bin_unchecked(crate::ops::BinOp::Sub, a, b)
                }
            };
            let lo = sat(&xf.urange.lo(), &yf.urange.hi());
            let hi = sat(&xf.urange.hi(), &yf.urange.lo());
            return Facts::reduce(KnownBits::unknown(w), URange::new(lo, hi)?, SRange::full(w));
        }
        // 3. `uadd_sat(x, y)`: `select(x + y <u x, ones, x + y)` or `select(x <=u x + y, x + y, ones)`,
        // and `~x <u y` / `y <=u ~x` forms.
        let is_not_of = |not_id: u32, id: u32| {
            let nn = self.node(not_id);
            nn.op == OpCode::Not && nn.a == id
        };
        let uadd = if is_ones(n.b) && self.node(n.c).op == OpCode::Add {
            let add_id = n.c;
            let add = self.node(add_id);
            let matches_ovf = op == CmpOp::Ult
                && ((c.a == add_id && (c.b == add.a || c.b == add.b))
                    || (is_not_of(c.a, add.a) && c.b == add.b)
                    || (is_not_of(c.a, add.b) && c.b == add.a));
            matches_ovf.then_some((add.a, add.b))
        } else if is_ones(n.c) && self.node(n.b).op == OpCode::Add {
            let add_id = n.b;
            let add = self.node(add_id);
            let matches_no_ovf = op == CmpOp::Ule
                && (((c.a == add.a || c.a == add.b) && c.b == add_id)
                    || (c.a == add.b && is_not_of(c.b, add.a))
                    || (c.a == add.a && is_not_of(c.b, add.b)));
            matches_no_ovf.then_some((add.a, add.b))
        } else {
            None
        };
        if let Some((x_id, y_id)) = uadd {
            let (xf, yf) = (base_facts(x_id)?, base_facts(y_id)?);
            let sat = |a: &BitVec, b: &BitVec| {
                let s = BitVec::bin_unchecked(crate::ops::BinOp::Add, a, b);
                if ult(&s, a) { BitVec::ones(w) } else { s }
            };
            let lo = sat(&xf.urange.lo(), &yf.urange.lo());
            let hi = sat(&xf.urange.hi(), &yf.urange.hi());
            return Facts::reduce(KnownBits::unknown(w), URange::new(lo, hi)?, SRange::full(w));
        }
        None
    }

    /// Canonical `(base_node, bit0_flipped)` parity of `x`'s least significant bit, peeling
    /// parity-preserving/flipping unary, constant-offset, odd-mask, odd-multiply, and cast layers.
    fn bit0_parity(&self, mut x: u32) -> (u32, bool) {
        let mut flip = false;
        for _ in 0..8 {
            let n = self.node(x);
            match n.op {
                OpCode::Not => {
                    flip = !flip;
                    x = n.a;
                }
                OpCode::Neg | OpCode::Zext | OpCode::Sext => {
                    x = n.a;
                }
                OpCode::Extract if n.b == 0 && n.width >= 1 => {
                    x = n.a;
                }
                OpCode::Add | OpCode::Sub | OpCode::Xor => {
                    let pair = match (self.const_val(n.a), self.const_val(n.b)) {
                        (None, Some(c)) => Some((n.a, c)),
                        (Some(c), None) => Some((n.b, c)),
                        _ => None,
                    };
                    let Some((inner, c)) = pair else { break };
                    if c.bit(0) == Some(true) {
                        flip = !flip;
                    }
                    x = inner;
                }
                OpCode::And | OpCode::Mul => {
                    let pair = match (self.const_val(n.a), self.const_val(n.b)) {
                        (None, Some(c)) if c.bit(0) == Some(true) => Some(n.a),
                        (Some(c), None) if c.bit(0) == Some(true) => Some(n.b),
                        _ => None,
                    };
                    let Some(inner) = pair else { break };
                    x = inner;
                }
                _ => break,
            }
        }
        (x, flip)
    }

    fn opposite_bit0(&self, a: u32, b: u32) -> bool {
        let (ba, fa) = self.bit0_parity(a);
        let (bb, fb) = self.bit0_parity(b);
        ba == bb && fa != fb
    }

    /// A right shift of a value by its own top bits, `a >>u (a >>u k)` (the count spelled
    /// `b >>u m` with `a = b >>u j`, `j <= m`, or `a = b`), or a nonwrapping constant
    /// offset added to that count, as in xorshift-multiply mixers
    /// (`h ^ ((h >>u 32) >>u (h >>u 60))`). When the count is `t + offset`, `a` lies in
    /// `[t << k, ((t + 1) << k) - 1]`. Intersect that interval with `a`'s range before
    /// shifting it by the actual count; the count's range alone loses this correlation.
    fn self_shift_bound(&self, i: u32, args: &[&Facts]) -> Option<Facts> {
        let n = self.node(i);
        let w = self.width_of(i);
        let wb = u64::from(w.bits());
        // A count mask can hide the shared source even when it changes no value.
        // Use only cached base facts here: assuming the masked result fits does not
        // establish that the unmasked count fits, and overlay facts need reliance.
        let unmask = |mut id| {
            for _ in 0..4 {
                let node = self.node(id);
                if node.op != OpCode::And {
                    return Some(node);
                }
                let (raw, mask) = match (self.const_val(node.a), self.const_val(node.b)) {
                    (Some(mask), _) => (node.b, mask),
                    (_, Some(mask)) => (node.a, mask),
                    _ => return None,
                };
                let facts = self.cached_facts(raw)?;
                let possible = known::bv_not(&facts.known.known_zero());
                if !known::bv_and(&possible, &known::bv_not(&mask)).is_zero() {
                    return None;
                }
                id = raw;
            }
            None
        };
        let count = unmask(n.b)?;
        let (s, offset) = if count.op == OpCode::Add {
            let (raw, offset) = match (self.const_val(count.a), self.const_val(count.b)) {
                (Some(c), _) => (count.b, c),
                (_, Some(c)) => (count.a, c),
                _ => return None,
            };
            (unmask(raw)?, offset.to_u64()?)
        } else {
            (count, 0)
        };
        if s.op != OpCode::LShr {
            return None;
        }
        let m = self.const_val(s.b)?.to_u64()?;
        if offset != 0 {
            // The offset must not wrap for any source value. Otherwise the observed
            // count cannot be inverted by subtracting it (small word widths matter).
            let maximum = known::bv_lshr(&BitVec::ones(w), u32::try_from(m).ok()?);
            let base = BitVec::wrapping_from_u64(w, offset);
            if ult(&known::bv_add(&maximum, &base), &maximum) {
                return None;
            }
        }
        let j = if n.a == s.a {
            0
        } else {
            let a = self.node(n.a);
            if a.op != OpCode::LShr || a.a != s.a {
                return None;
            }
            self.const_val(a.b)?.to_u64()?
        };
        if j > m || m >= wb {
            return None;
        }
        // The count is `a >>u k`.
        let k = u32::try_from(m - j).ok()?;
        let (fa, fs) = (args[0], args[1]);
        let (slo, shi) = (fs.urange.lo().to_u64()?, fs.urange.hi().to_u64()?);
        let shl = |v: &BitVec| known::bv_shl(v, k);
        let mut hull: Option<(BitVec, BitVec)> = None;
        let mut widen = |lo: BitVec, hi: BitVec| {
            hull = Some(match hull {
                None => (lo, hi),
                Some((l, h)) => (
                    if ult(&lo, &l) { lo } else { l },
                    if ult(&h, &hi) { hi } else { h },
                ),
            });
        };
        for t in slo.max(offset)..=shi.min(wb - 1) {
            let tv = BitVec::wrapping_from_u64(w, t - offset);
            let first = shl(&tv);
            if known::bv_lshr(&first, k) != tv {
                // No value of `a` has these top bits.
                break;
            }
            let next = known::bv_add(&tv, &BitVec::one(w));
            let past = shl(&next);
            let last = if next.is_zero() || known::bv_lshr(&past, k) != next {
                BitVec::ones(w)
            } else {
                known::bv_add(&past, &BitVec::ones(w))
            };
            let lo = if ult(&first, &fa.urange.lo()) {
                fa.urange.lo()
            } else {
                first
            };
            let hi = if ult(&fa.urange.hi(), &last) {
                fa.urange.hi()
            } else {
                last
            };
            if ult(&hi, &lo) {
                continue;
            }
            let t = u32::try_from(t).ok()?;
            widen(known::bv_lshr(&lo, t), known::bv_lshr(&hi, t));
        }
        if shi >= wb {
            // A count of at least W shifts everything out.
            widen(BitVec::zero(w), BitVec::zero(w));
        }
        let (lo, hi) = hull?;
        Facts::new(KnownBits::unknown(w), URange::new(lo, hi)?, SRange::full(w))
    }

    /// `concat(umulhi(a, b), a * b)` is the full unsigned product of `a` and `b` (and with
    /// `smulhi`, the signed one): at twice the width it cannot overflow, so its range follows
    /// from the operands' ranges, which the two halves' facts alone lose.
    fn wide_product_bound(&self, i: u32) -> Option<Facts> {
        let n = self.node(i);
        let (hi, lo) = (self.node(n.a), self.node(n.b));
        if lo.op != OpCode::Mul || (hi.a, hi.b) != (lo.a, lo.b) {
            return None;
        }
        let signed = match hi.op {
            OpCode::UMulHi => false,
            OpCode::SMulHi => true,
            _ => return None,
        };
        let w2 = self.width_of(i);
        let fa = self.cached_facts(lo.a)?;
        let fb = self.cached_facts(lo.b)?;
        let mul = |x: &BitVec, y: &BitVec| BitVec::bin_unchecked(crate::BinOp::Mul, x, y);
        if signed {
            let ext = |v: BitVec| v.sext(w2).ok();
            let (a, b) = (fa.srange, fb.srange);
            let corners = [
                mul(&ext(a.lo())?, &ext(b.lo())?),
                mul(&ext(a.lo())?, &ext(b.hi())?),
                mul(&ext(a.hi())?, &ext(b.lo())?),
                mul(&ext(a.hi())?, &ext(b.hi())?),
            ];
            let lo = corners
                .iter()
                .copied()
                .reduce(|x, y| if slt(&y, &x) { y } else { x })?;
            let hi = corners
                .iter()
                .copied()
                .reduce(|x, y| if slt(&x, &y) { y } else { x })?;
            Facts::new(
                KnownBits::unknown(w2),
                URange::full(w2),
                SRange::new(lo, hi)?,
            )
        } else {
            let ext = |v: BitVec| v.zext(w2).ok();
            let (a, b) = (fa.urange, fb.urange);
            let lo = mul(&ext(a.lo())?, &ext(b.lo())?);
            let hi = mul(&ext(a.hi())?, &ext(b.hi())?);
            Facts::new(
                KnownBits::unknown(w2),
                URange::new(lo, hi)?,
                SRange::full(w2),
            )
        }
    }

    /// Computes base facts for `root` within the context's fact work allowance.
    /// Returns `None` if discovery or transfers reach their budget before the root.
    fn compute_facts(&mut self, root: u32) -> Option<Facts> {
        let cap = self.config().fact_work.max(1);
        self.compute_facts_cap(root, cap)
    }

    /// [`Self::compute_facts`] with the smaller of `cap` and the context's allowance.
    fn compute_facts_cap(&mut self, root: u32, cap: u32) -> Option<Facts> {
        if let Some(f) = self.cached_facts(root) {
            return Some(f);
        }
        if self.ensure_facts_cap(root, cap) {
            self.cached_facts(root)
        } else {
            None
        }
    }

    fn fact_limit(&self, cap: u32) -> FactLimit {
        let cap = u64::from(cap.min(self.config().fact_work.max(1)));
        FactLimit {
            work: self.facts.work + cap,
            steps: self.facts.walk_steps + cap * WALK_STEPS_PER_TRANSFER,
        }
    }

    /// Caches the base facts of `root` (as [`Self::compute_facts_cap`]): whether they are.
    fn ensure_facts_cap(&mut self, root: u32, cap: u32) -> bool {
        self.ensure_base_within(root, self.fact_limit(cap))
    }

    fn ensure_base_within(&mut self, root: u32, limit: FactLimit) -> bool {
        if self.facts.base.contains(root) {
            return true;
        }
        let cap = limit.work - self.facts.work;
        let steps_left = (limit.steps - self.facts.walk_steps).min(cap * WALK_STEPS_PER_TRANSFER);
        if steps_left == 0 {
            self.facts.capped += 1;
            return false;
        }
        let mut pending = self.facts.pending.resume(root);
        let (mut steps, mut transfers) = (0, 0);
        while steps < steps_left && transfers < cap {
            let Some(frame) = pending.stack.last_mut() else {
                break;
            };
            let (i, k) = *frame;
            steps += 1;
            // A query for an overlapping root may have finished this frame since suspension.
            if self.facts.base.contains(i) {
                self.facts.pending.finish_frame(&mut pending);
                continue;
            }
            let n = self.node(i);
            if usize::from(k) < n.op.arity() {
                frame.1 += 1;
                let c = [n.a, n.b, n.c][usize::from(k)];
                if !self.facts.base.contains(c) {
                    self.facts.pending.descend(&mut pending, c);
                }
                continue;
            }
            let (f, fp_side) = self.transfer_node_with_fp(
                i,
                |c| {
                    self.cached_facts(c)
                        .expect("operands' facts are computed first")
                },
                |c| self.cached_fp(c),
            );
            let inputs = if matches!(n.op, OpCode::Sym | OpCode::ArrSym) {
                Inputs::symbol(i)
            } else {
                n.children().fold(Inputs::EMPTY, |inputs, c| {
                    inputs.union(self.facts.base.inputs(c, self.wid(c)))
                })
            };
            self.facts.base.insert(i, f, inputs);
            if let Some((fmt, fl)) = fp_side {
                self.facts.base.insert_fp(i, fmt, fl);
            }
            self.facts.pending.finish_frame(&mut pending);
            transfers += 1;
        }
        self.facts.work += transfers.max(steps.div_ceil(WALK_STEPS_PER_TRANSFER));
        self.facts.walk_steps += steps;
        // This walk may have finished the roots of other suspended walks as well.
        self.facts
            .pending
            .full
            .retain(|p| !self.facts.base.contains(p.root));
        if pending.stack.is_empty() {
            return true;
        }
        self.facts.pending.suspend(pending);
        self.facts.capped += 1;
        false
    }

    /// The cached base facts of node `i`.
    fn cached_facts(&self, i: u32) -> Option<Facts> {
        self.facts.base.get(i, self.width_of(i))
    }

    /// The cached non-lossy base FP summary of node `i`, if any.
    pub(crate) fn cached_fp(&self, i: u32) -> Option<(crate::fp::FpFormat, fp::Floats)> {
        self.facts.base.get_fp(i)
    }

    /// Non-lossy `(may_nan, may_inf, may_zero)` for node `i` in format `f` (using the FP sidecar
    /// when cached, else decoding `fx`), together with any assumption reliance used beyond base.
    pub(crate) fn fp_may_be_at(
        &self,
        i: u32,
        f: crate::fp::FpFormat,
        fx: &Facts,
        a: Option<&Assumptions>,
    ) -> ((bool, bool, bool), Reliance) {
        let mut fl = fp::decode(f, fx);
        if let Some((fmt, side)) = self.facts.base.get_fp(i)
            && fmt == f
            && let Some(m) = fp::Floats::meet(f, fl, side)
        {
            fl = m;
        }
        let mut rel = Reliance::NONE;
        if let Some(a) = a {
            if let Some((fmt, side, r)) = a.store.env.fp_assumed.get(&i).copied()
                && fmt == f
                && let Some(m) = fp::Floats::meet(f, fl, side)
                && m != fl
            {
                fl = m;
                rel |= r;
            }
            if let Some(key) = &self.facts.overlay_key
                && Arc::ptr_eq(&key.store, &a.store)
                && let Some((fmt, side, r)) = self.facts.overlay.get_fp(i)
                && fmt == f
                && let Some(m) = fp::Floats::meet(f, fl, side)
                && m != fl
            {
                fl = m;
                rel |= r;
            }
        }
        (fp::may_be_floats(f, &fl), rel)
    }

    /// Facts about `e`. If the per-query work cap (`ContextConfig::fact_work`) is reached,
    /// the answer is [`Facts::top`] (sound, just imprecise); see [`Context::try_facts`].
    pub fn facts(&mut self, e: Expr) -> Result<Facts, Error> {
        let i = self.id(e)?;
        Ok(self
            .compute_facts(i)
            .unwrap_or_else(|| Facts::top(self.width_of(i))))
    }

    /// Facts about `e`, or `None` if the per-query work cap was reached first. The context
    /// resumes suspended walks and shares completed subexpression facts across roots
    /// until their context state changes.
    pub fn try_facts(&mut self, e: Expr) -> Result<Option<Facts>, Error> {
        let i = self.id(e)?;
        Ok(self.compute_facts(i))
    }

    /// The value of `e` if its facts pin exactly one.
    pub fn exact(&mut self, e: Expr) -> Result<Option<BitVec>, Error> {
        if let Some(v) = self.as_const(e)? {
            return Ok(Some(v));
        }
        Ok(self.facts(e)?.as_constant())
    }

    /// A bounded set covering every value `e` can take. Selector arms and their decoders
    /// can tighten the range and known-bit approximation. Some candidates may be impossible.
    pub fn enumerate_values(&mut self, e: Expr, limit: u32) -> Result<Option<Vec<BitVec>>, Error> {
        let f = self.facts(e)?;
        if let Some(set) = finite::candidates(self, self.id(e)?, f, None, limit) {
            return Ok(Some(set));
        }
        // This entry point historically scans sparse known-bit domains up to 2^20
        // candidates even when the requested result limit is small.
        Ok(f.enumerate_bounded(limit.min(1 << 20), Some(1 << 20), || {}))
    }

    /// Facts about `e` under `assumptions`, or `None` if the assumptions are infeasible for
    /// the part of the expression that `e` depends on. Never pollutes the base cache.
    pub fn facts_with(
        &mut self,
        e: Expr,
        assumptions: &Assumptions,
    ) -> Result<Option<Facts>, Error> {
        let cap = self.config().fact_work;
        self.facts_with_cap(e, assumptions, cap)
    }

    /// Base facts with at most `cap` fact work units, or `None` if the cap was reached first.
    pub(crate) fn try_facts_cap(&mut self, e: Expr, cap: u32) -> Result<Option<Facts>, Error> {
        let i = self.id(e)?;
        Ok(self.compute_facts_cap(i, cap))
    }

    /// The known-zero and known-one words of [`Self::try_facts_cap`] for an expression of at
    /// most 64 bits, without building the facts.
    pub(crate) fn try_known_words_cap(
        &mut self,
        e: Expr,
        cap: u32,
    ) -> Result<Option<[u64; 2]>, Error> {
        let i = self.id(e)?;
        debug_assert!(self.width_of(i).bits() <= 64);
        if !self.ensure_facts_cap(i, cap) {
            return Ok(None);
        }
        Ok(self.facts.base.known_words(i))
    }

    /// The known bits of [`Self::try_facts_cap`], without building the other facts.
    pub(crate) fn try_known_cap(&mut self, e: Expr, cap: u32) -> Result<Option<KnownBits>, Error> {
        let i = self.id(e)?;
        if !self.ensure_facts_cap(i, cap) {
            return Ok(None);
        }
        Ok(self.facts.base.known(i, self.width_of(i)))
    }

    /// Facts about `e` under `assumptions`, with the constraints they rely on; `None` if the
    /// assumptions are infeasible. Never pollutes the base cache.
    pub fn facts_under(
        &mut self,
        e: Expr,
        assumptions: &Assumptions,
    ) -> Result<Option<(Facts, Reliance)>, Error> {
        let cap = self.config().fact_work;
        Ok(self.facts_under_cap(e, assumptions, cap)?.ok())
    }

    /// Enumerates a conservative set of values under optional assumptions, sorted unsigned.
    /// An empty set proves infeasibility. Returns `None` if no bounded set was obtained.
    pub fn enumerate_values_under(
        &mut self,
        e: Expr,
        assumptions: Option<&Assumptions>,
        limit: u32,
    ) -> Result<Option<Vec<BitVec>>, Error> {
        let mut budget = self.config().fact_work;
        self.enumerate_values_under_budget(e, assumptions, limit, &mut budget)
    }

    pub(crate) fn enumerate_values_under_budget(
        &mut self,
        e: Expr,
        assumptions: Option<&Assumptions>,
        limit: u32,
        finite_work: &mut u32,
    ) -> Result<Option<Vec<BitVec>>, Error> {
        let facts = match assumptions {
            Some(a) => match self.facts_under(e, a)? {
                Some((f, _)) => f,
                None => return Ok(Some(Vec::new())),
            },
            None => self.facts(e)?,
        };
        Ok(finite::candidates_with_work(
            self,
            self.id(e)?,
            facts,
            assumptions.is_some(),
            limit,
            finite_work,
        )
        .or_else(|| facts.enumerate_values(limit)))
    }

    /// [`Context::facts_with`] with at most `cap` fact work units per query (and at most the
    /// context's cap); a capped query answers `top`, counted in `capped`.
    pub(crate) fn facts_with_cap(
        &mut self,
        e: Expr,
        assumptions: &Assumptions,
        cap: u32,
    ) -> Result<Option<Facts>, Error> {
        Ok(self
            .facts_under_cap(e, assumptions, cap)?
            .ok()
            .map(|(f, _)| f))
    }

    /// Facts about `e` under `assumptions` and the constraints they rely on, with at most `cap`
    /// fact work units; `Err` with the conflicting constraints if the assumptions are infeasible.
    pub(crate) fn facts_under_cap(
        &mut self,
        e: Expr,
        assumptions: &Assumptions,
        cap: u32,
    ) -> Result<Result<(Facts, Reliance), Reliance>, Error> {
        let root = self.id(e)?;
        let current = assumptions.refreshed(self)?;
        let assumptions = current.as_ref();
        self.overlay_for(assumptions)?;
        let mut overlay = core::mem::take(&mut self.facts.overlay);
        let r = self.overlay_facts(&assumptions.store.env, &mut overlay, root, cap);
        self.facts.overlay = overlay;
        Ok(r)
    }

    /// Makes the overlay follow `assumptions` (dropping it if they changed).
    fn overlay_for(&mut self, assumptions: &Assumptions) -> Result<(), Error> {
        if self.facts.overlay_key.as_ref() != Some(assumptions) {
            assumptions.check_context(self)?;
            self.facts.overlay.clear();
            self.facts.overlay_key = Some(assumptions.clone());
        }
        Ok(())
    }

    /// Whether `op(x, y)` follows from (or is refuted by) an assumed ordering of the nodes `x`
    /// and `y`, and what it relies on.
    pub(crate) fn assumed_order(
        &self,
        assumptions: &Assumptions,
        op: CmpOp,
        x: u32,
        y: u32,
    ) -> Option<(bool, Reliance)> {
        if assumptions.store.declaration_revision != self.declaration_revision {
            return None;
        }
        let env = &assumptions.store.env;
        if env.infeasible.is_some() || x == y {
            return None;
        }
        let (m, r) = env.relation(x, y)?;
        constraint::worlds::decide(m, op).map(|v| (v, r))
    }

    /// Facts of node `root` under `env`, cached in `overlay`, with at most `cap` work units (a
    /// capped query answers `top`, counted in `capped`). `Err` with the constraints involved if
    /// the assumptions are infeasible.
    pub(crate) fn overlay_facts(
        &mut self,
        env: &Env,
        overlay: &mut FactMap,
        root: u32,
        cap: u32,
    ) -> Result<(Facts, Reliance), Reliance> {
        if let Some(rel) = env.infeasible {
            return Err(rel);
        }
        if let Some(f) = overlay.get(root, self.width_of(root)) {
            return Ok(f);
        }
        let width = self.width_of(root);
        let top = || (Facts::top(width), Reliance::NONE);
        // Children precede their parents. Nothing below the first assumed index is tainted.
        if env.is_empty() || root < env.min {
            return Ok(self
                .compute_facts_cap(root, cap)
                .map_or_else(top, |f| (f, Reliance::NONE)));
        }
        if cap == 0 {
            self.facts.capped += 1;
            return Ok(top());
        }
        let work0 = self.facts.work;
        let steps0 = self.facts.walk_steps;
        let limit = self.fact_limit(cap);
        let capped0 = self.facts.capped;
        let mut pending = overlay.pending.resume(root);
        let mut outcome = Ok(());
        while self.facts.walk_steps < limit.steps && self.facts.work < limit.work {
            let Some(frame) = pending.stack.last_mut() else {
                break;
            };
            let (i, k) = *frame;
            self.facts.walk_steps += 1;
            if overlay.contains_key(i) {
                // An overlapping query may have completed this frame since suspension.
                overlay.pending.finish_frame(&mut pending);
                continue;
            }
            let n = self.node(i);
            if usize::from(k) < n.op.arity() {
                frame.1 += 1;
                let c = [n.a, n.b, n.c][usize::from(k)];
                if c >= env.min && !overlay.contains_key(c) {
                    #[cfg(test)]
                    {
                        self.facts.walked += 1;
                    }
                    overlay.pending.descend(&mut pending, c);
                }
                continue;
            }
            match self.finish_overlay_node(env, overlay, i, limit) {
                Ok(true) => {
                    overlay.pending.finish_frame(&mut pending);
                }
                Ok(false) => break,
                Err(rel) => {
                    outcome = Err(rel);
                    break;
                }
            }
        }
        self.facts.work = self
            .facts
            .work
            .max(work0 + (self.facts.walk_steps - steps0).div_ceil(WALK_STEPS_PER_TRANSFER));
        outcome?;
        overlay
            .pending
            .full
            .retain(|p| !overlay.bv.contains_key(&p.root));
        if let Some(result) = overlay.get(root, self.width_of(root)) {
            return Ok(result);
        }
        overlay.pending.suspend(pending);
        // A capped base dependency already counted the query.
        if self.facts.capped == capped0 {
            self.facts.capped += 1;
        }
        Ok(top())
    }

    /// Cache one scoped transfer after its scoped children. A capped base dependency or
    /// transfer leaves the frame pending and never installs a partial fact.
    fn finish_overlay_node(
        &mut self,
        env: &Env,
        overlay: &mut FactMap,
        i: u32,
        limit: FactLimit,
    ) -> Result<bool, Reliance> {
        let base = |cx: &mut Context, id| {
            if !cx.ensure_base_within(id, limit) {
                return None;
            }
            cx.cached_facts(id).map(|f| (f, Reliance::NONE))
        };
        let n = self.node(i);
        let ordering = n.op.as_cmp().and_then(|_| env.relation(n.a, n.b));
        let fp_ordering = self.fp_desc(i).and_then(|d| {
            matches!(
                d.op,
                crate::fp::FpOp::Eq | crate::fp::FpOp::Lt | crate::fp::FpOp::Le
            )
            .then(|| env.fp_relation(n.a, n.b, d.format).map(|r| (d.op, r)))
            .flatten()
        });
        let offset_cmp = match n.op.as_cmp() {
            Some(op @ (CmpOp::Eq | CmpOp::Ne)) if !env.offset_rels.is_empty() => {
                let w = self.width_of(n.a);
                let (ba, oa, ra) = env.offset_of(n.a, w);
                let (bb, ob, rb) = env.offset_of(n.b, w);
                let r = ra | rb;
                (ba == bb && !r.is_none())
                    .then_some((if op == CmpOp::Eq { oa == ob } else { oa != ob }, r))
            }
            _ => None,
        };
        let zone_cmp =
            n.op.as_cmp()
                .and_then(|op| env.zones.decide_cmp(self, env, op, n.a, n.b));
        let mut kids = [(Facts::top(Width::W1), Reliance::NONE); 3];
        let mut kids_fp: [Option<(crate::fp::FpFormat, fp::Floats, Reliance)>; 3] = [None; 3];
        for (k, c) in n.children().enumerate() {
            // Operands below `min` depend on no assumption: base facts.
            kids[k] = match overlay.get(c, self.width_of(c)) {
                Some(f) => f,
                None => match base(self, c) {
                    Some(f) => f,
                    None => return Ok(false),
                },
            };
            kids_fp[k] = overlay
                .get_fp(c)
                .or_else(|| env.fp_assumed.get(&c).copied())
                .or_else(|| {
                    self.facts
                        .base
                        .get_fp(c)
                        .map(|(fmt, fl)| (fmt, fl, Reliance::NONE))
                });
        }
        let (rep, rep_rel) = env.find(i);
        let const_eq = env.const_diff(self, i);
        let tainted = env.assumed.contains_key(&i)
            || (rep != i && env.assumed.contains_key(&rep))
            || env.fp_assumed.contains_key(&i)
            || ordering.is_some()
            || fp_ordering.is_some()
            || offset_cmp.is_some()
            || zone_cmp.is_some()
            || const_eq.is_some()
            || kids[..n.op.arity()].iter().any(|(_, r)| !r.is_none())
            || kids_fp[..n.op.arity()]
                .iter()
                .any(|o| o.is_some_and(|(_, _, r)| !r.is_none()));
        if !tainted {
            let Some(f) = base(self, i) else {
                return Ok(false);
            };
            overlay.insert(i, f);
            if let Some((fmt, fl)) = self.facts.base.get_fp(i) {
                overlay.insert_fp(i, fmt, fl, Reliance::NONE);
            }
            return Ok(true);
        }
        if self.facts.work == limit.work {
            return Ok(false);
        }
        self.facts.work += 1;
        let mut rel = Reliance::NONE;
        for (_, r) in &kids[..n.op.arity()] {
            rel |= *r;
        }
        for o in &kids_fp[..n.op.arity()] {
            if let Some((_, _, r)) = *o {
                rel |= r;
            }
        }
        let refs: [&Facts; 3] = [&kids[0].0, &kids[1].0, &kids[2].0];
        let child_ids = [n.a, n.b, n.c];
        let arity = n.op.arity();
        let (mut f, mut fp_side) =
            self.transfer_at_with_fp(i, &self.top_of(i), &refs[..arity], &|c| {
                for idx in 0..arity {
                    if child_ids[idx] == c {
                        return kids_fp[idx].map(|(fmt, fl, _)| (fmt, fl));
                    }
                }
                None
            });
        let mut decided_by_rel = false;
        if let (Some(op), Some((m, r))) = (n.op.as_cmp(), ordering)
            && let Some(v) = constraint::worlds::decide(m, op)
        {
            let v = BitVec::from_bool(v);
            if !f.contains(&v) {
                return Err(rel | r);
            }
            // The ordering alone decides it: what the operands' facts rely on is not needed.
            f = Facts::constant(&v);
            rel = r;
            decided_by_rel = true;
        }
        if let Some((fop, (m, r))) = fp_ordering
            && let Some(v) = constraint::fp_worlds::decide(m, fop)
        {
            let v = BitVec::from_bool(v);
            if !f.contains(&v) {
                return Err(rel | r);
            }
            if !decided_by_rel {
                f = Facts::constant(&v);
                rel = r;
                decided_by_rel = true;
            }
        }
        if let Some((v, r)) = offset_cmp {
            let v = BitVec::from_bool(v);
            if !f.contains(&v) {
                return Err(rel | r);
            }
            if !decided_by_rel {
                f = Facts::constant(&v);
                rel = r;
                decided_by_rel = true;
            }
        }
        if let Some((v, r)) = zone_cmp {
            let v = BitVec::from_bool(v);
            if !f.contains(&v) {
                return Err(rel | r);
            }
            if !decided_by_rel {
                f = Facts::constant(&v);
                rel = r;
            }
        }
        if let Some((kv, krel)) = const_eq {
            rel |= krel;
            f = f.meet(&Facts::constant(&kv)).ok_or(rel)?;
        }
        if let Some((a, r)) = env.assumed.get(&i) {
            rel |= *r;
            f = f.meet(a).ok_or(rel)?;
        }
        if rep != i
            && let Some((a, r)) = env.assumed.get(&rep)
        {
            rel |= rep_rel | *r;
            f = f.meet(a).ok_or(rel)?;
        }
        if let Some(&(fmt, fl_a, r_a)) = env.fp_assumed.get(&i) {
            rel |= r_a;
            let merged = match fp_side {
                Some((fmt2, fl2)) if fmt2 == fmt => fp::Floats::meet(fmt, fl2, fl_a).ok_or(rel)?,
                _ => fl_a,
            };
            fp_side = Some((fmt, merged));
        }
        overlay.insert(i, (f, rel));
        if let Some((fmt, fl)) = fp_side {
            overlay.insert_fp(i, fmt, fl, rel);
        }
        Ok(true)
    }

    /// Answers a question from facts. Every `True`/`False` is proved; `Unknown` otherwise.
    pub fn prove(&mut self, q: Query<'_>) -> Result<Truth, Error> {
        Ok(self.prove_inner(q, None)?.truth)
    }

    /// Answers a question from facts under assumptions. Infeasible assumptions prove
    /// anything: every well-formed question is answered `True`.
    pub fn prove_with(&mut self, q: Query<'_>, assumptions: &Assumptions) -> Result<Truth, Error> {
        Ok(self.prove_under(q, assumptions)?.truth)
    }

    /// [`Context::prove_with`], also reporting the constraints the answer relies on.
    pub fn prove_under(&mut self, q: Query<'_>, assumptions: &Assumptions) -> Result<Proof, Error> {
        self.prove_inner(q, Some(assumptions))
    }

    /// Checks a query's arguments (handles, widths, bit indices) before anything else.
    fn validate_query(&self, q: &Query<'_>) -> Result<Vec<Expr>, Error> {
        let same = |a: Width, b: Width| -> Result<(), Error> {
            if a != b {
                return Err(crate::WidthError::Mismatch {
                    left: a.bits(),
                    right: b.bits(),
                }
                .into());
            }
            Ok(())
        };
        Ok(match *q {
            Query::IsZero(e) | Query::IsNonZero(e) | Query::IsConstant(e) => {
                self.width(e)?;
                vec![e]
            }
            Query::Aligned { e, .. }
            | Query::FitsUnsigned { e, .. }
            | Query::FitsSigned { e, .. } => {
                self.width(e)?;
                vec![e]
            }
            Query::Bit { e, bit, .. } => {
                let w = self.width(e)?;
                if bit >= w.bits() {
                    return Err(crate::WidthError::ExtractRange {
                        width: w.bits(),
                        lo: bit,
                        len: 1,
                    }
                    .into());
                }
                vec![e]
            }
            Query::Eq(x, y) | Query::Cmp(_, x, y) => {
                same(self.width(x)?, self.width(y)?)?;
                vec![x, y]
            }
            Query::InURange { e, lo, hi } | Query::InSRange { e, lo, hi } => {
                let w = self.width(e)?;
                same(w, lo.width())?;
                same(w, hi.width())?;
                vec![e]
            }
            Query::MaskRedundant { e, mask } => {
                same(self.width(e)?, mask.width())?;
                vec![e]
            }
            Query::Injective { e, of } | Query::Bijective { e, of } => {
                self.width(e)?;
                self.width(of)?;
                vec![e, of]
            }
        })
    }

    fn prove_inner(&mut self, q: Query<'_>, a: Option<&Assumptions>) -> Result<Proof, Error> {
        let exprs = self.validate_query(&q)?;
        let current = a
            .map(|assumptions| assumptions.refreshed(self))
            .transpose()?;
        let a = current.as_deref();
        if let Some(conflict) = a.and_then(Assumptions::conflict) {
            return Ok(Proof {
                truth: Truth::True,
                relies_on: conflict,
            });
        }
        if let Query::Injective { e, of } | Query::Bijective { e, of } = q {
            let onto = matches!(q, Query::Bijective { .. });
            return crate::invert::prove(self, e, of, onto, a);
        }
        let proof = |truth: Truth, relies_on: Reliance| Proof {
            truth,
            relies_on: if truth == Truth::Unknown {
                Reliance::NONE
            } else {
                relies_on
            },
        };
        // An assumed ordering decides a comparison of two expressions directly.
        if let Some(a) = a
            && let Query::Eq(x, y) | Query::Cmp(_, x, y) = q
            && x != y
        {
            let (op, swap) = match q {
                Query::Cmp(op, ..) => op.canonical(),
                _ => (CmpOp::Eq, false),
            };
            let (x, y) = if swap { (y, x) } else { (x, y) };
            a.check_context(self)?;
            let (x, y) = (self.id(x)?, self.id(y)?);
            if let Some((v, r)) = self.assumed_order(a, op, x, y) {
                return Ok(proof(Truth::from_opt(Some(v)), r));
            }
            if matches!(op, CmpOp::Eq | CmpOp::Ne) {
                let w = self.width_of(x);
                let (bx, ox, rx) = a.store.env.offset_of(x, w);
                let (by, oy, ry) = a.store.env.offset_of(y, w);
                if bx == by && !(rx | ry).is_none() {
                    let ans = if op == CmpOp::Eq { ox == oy } else { ox != oy };
                    return Ok(proof(Truth::from_opt(Some(ans)), rx | ry));
                }
            }
            if let Some((v, r)) = a.store.env.zones.decide_cmp(self, &a.store.env, op, x, y) {
                return Ok(proof(Truth::from_opt(Some(v)), r));
            }
        }
        // Facts of every involved expression (under the assumptions, if any).
        let mut fs = Vec::with_capacity(2);
        let mut rel = Reliance::NONE;
        for e in exprs {
            let f = match a {
                None => self.facts(e)?,
                Some(a) => {
                    let cap = self.config().fact_work;
                    match self.facts_under_cap(e, a, cap)? {
                        Ok((f, r)) => {
                            rel |= r;
                            f
                        }
                        // Infeasible: anything holds.
                        Err(r) => return Ok(proof(Truth::True, r)),
                    }
                }
            };
            fs.push(f);
        }
        let f = fs[0];
        let w = f.width();
        let truth = match q {
            Query::IsZero(_) => {
                Truth::from_opt(decide(CmpOp::Eq, &f, &Facts::constant(&BitVec::zero(w))))
            }
            Query::IsNonZero(_) => {
                !Truth::from_opt(decide(CmpOp::Eq, &f, &Facts::constant(&BitVec::zero(w))))
            }
            Query::IsConstant(_) => {
                if f.as_constant().is_some() {
                    Truth::True
                } else {
                    Truth::Unknown
                }
            }
            Query::Bit { bit, value, .. } => Truth::from_opt(f.known.bit(bit).map(|b| b == value)),
            Query::Eq(x, y) => {
                if x == y {
                    Truth::True
                } else {
                    Truth::from_opt(decide(CmpOp::Eq, &fs[0], &fs[1]))
                }
            }
            Query::Cmp(op, x, y) => {
                let (op, swap) = op.canonical();
                if x == y {
                    Truth::from_opt(Some(matches!(op, CmpOp::Eq | CmpOp::Ule | CmpOp::Sle)))
                } else {
                    let (fx, fy) = if swap {
                        (&fs[1], &fs[0])
                    } else {
                        (&fs[0], &fs[1])
                    };
                    Truth::from_opt(decide(op, fx, fy))
                }
            }
            Query::InURange { lo, hi, .. } => {
                if ule(lo, &f.urange.lo()) && ule(&f.urange.hi(), hi) {
                    Truth::True
                } else if ult(hi, &f.urange.lo()) || ult(&f.urange.hi(), lo) {
                    Truth::False
                } else {
                    Truth::Unknown
                }
            }
            Query::InSRange { lo, hi, .. } => {
                if sle(lo, &f.srange.lo()) && sle(&f.srange.hi(), hi) {
                    Truth::True
                } else if slt(hi, &f.srange.lo()) || slt(&f.srange.hi(), lo) {
                    Truth::False
                } else {
                    Truth::Unknown
                }
            }
            Query::Aligned { log2, .. } => {
                let low = known::low_mask(w, u32::from(log2));
                if known::bv_and(&f.known.maybe_one(), &low).is_zero() {
                    Truth::True
                } else if !known::bv_and(&f.known.known_one(), &low).is_zero() {
                    Truth::False
                } else {
                    Truth::Unknown
                }
            }
            Query::MaskRedundant { mask, .. } => {
                let outside = known::bv_not(mask);
                if known::bv_and(&f.known.maybe_one(), &outside).is_zero() {
                    Truth::True
                } else if !known::bv_and(&f.known.known_one(), &outside).is_zero() {
                    Truth::False
                } else {
                    Truth::Unknown
                }
            }
            Query::FitsUnsigned { bits, .. } => {
                if u32::from(bits) >= u32::from(w.bits()) {
                    Truth::True
                } else {
                    let limit = known::low_mask(w, u32::from(bits));
                    if ule(&f.urange.hi(), &limit) {
                        Truth::True
                    } else if ult(&limit, &f.urange.lo()) {
                        Truth::False
                    } else {
                        Truth::Unknown
                    }
                }
            }
            // Answered above.
            Query::Injective { .. } | Query::Bijective { .. } => Truth::Unknown,
            Query::FitsSigned { bits, .. } => {
                if bits == 0 {
                    Truth::False
                } else if u32::from(bits) >= u32::from(w.bits()) {
                    Truth::True
                } else {
                    // [-(2^(bits-1)), 2^(bits-1) - 1] at width W.
                    let hi = known::low_mask(w, u32::from(bits) - 1);
                    let lo = known::bv_not(&hi);
                    if sle(&lo, &f.srange.lo()) && sle(&f.srange.hi(), &hi) {
                        Truth::True
                    } else if slt(&f.srange.hi(), &lo) || slt(&hi, &f.srange.lo()) {
                        Truth::False
                    } else {
                        Truth::Unknown
                    }
                }
            }
        };
        if truth == Truth::Unknown
            && let Some(v) = self.finite_comparison(&q, &fs)
        {
            return Ok(proof(Truth::from_opt(Some(v)), rel));
        }
        // What the facts leave open, residues may decide (`x·x != 7·y·y − 1`), relying on
        // nothing.
        if truth == Truth::Unknown
            && let Some(v) = self.residue_truth(&q)?
        {
            return Ok(proof(Truth::from_opt(Some(v)), Reliance::NONE));
        }
        Ok(proof(truth, rel))
    }

    /// Can every enumerated selector value give the same comparison result?
    fn finite_comparison(&self, query: &Query<'_>, fs: &[Facts]) -> Option<bool> {
        let (expr, facts, op, k, flip) = match *query {
            Query::IsZero(e) | Query::IsNonZero(e) => {
                let op = if matches!(query, Query::IsZero(_)) {
                    CmpOp::Eq
                } else {
                    CmpOp::Ne
                };
                (e, fs[0], op, BitVec::zero(fs[0].width()), false)
            }
            Query::Eq(a, b) | Query::Cmp(_, a, b) => {
                let (op, swap) = match *query {
                    Query::Cmp(op, ..) => op.canonical(),
                    _ => (CmpOp::Eq, false),
                };
                if let Some(k) = fs[1].as_constant() {
                    (a, fs[0], op, k, swap)
                } else {
                    (b, fs[1], op, fs[0].as_constant()?, !swap)
                }
            }
            _ => return None,
        };
        // Only the two input facts may contribute assumption dependencies to the proof.
        // Inspect unconditional child facts; a narrower scoped child could rely on
        // an assumption that did not tighten either input's interval or known bits.
        let vals = finite::candidates_with_work(self, expr.index(), facts, false, 16, &mut 256)?;
        let test = |v: &BitVec| {
            if flip {
                BitVec::cmp_unchecked(op, &k, v)
            } else {
                BitVec::cmp_unchecked(op, v, &k)
            }
        };
        let first = test(vals.first()?);
        vals.iter().all(|v| test(v) == first).then_some(first)
    }

    /// A comparison, a test against zero or a bit test decided by residues (see
    /// `engine::pass::predicate`), if they show it constant.
    fn residue_truth(&self, q: &Query<'_>) -> Result<Option<bool>, Error> {
        use crate::engine::pass::predicate::{Pred, constant};
        let (pred, flip) = match *q {
            Query::IsZero(e) => (Pred::NonZero(self.id(e)?), true),
            Query::IsNonZero(e) => (Pred::NonZero(self.id(e)?), false),
            Query::Bit { e, bit, value } => (Pred::Bit(self.id(e)?, bit), !value),
            Query::Eq(x, y) => (Pred::Cmp(CmpOp::Eq, self.id(x)?, self.id(y)?), false),
            Query::Cmp(op, x, y) => {
                let (op, swap) = op.canonical();
                let (x, y) = (self.id(x)?, self.id(y)?);
                let (x, y) = if swap { (y, x) } else { (x, y) };
                (Pred::Cmp(op, x, y), false)
            }
            _ => return Ok(None),
        };
        Ok(constant(self, pred).0.map(|v| v != flip))
    }
}

/// The values of `x·x` from those of `x`, at most 64 bits: with `x` signed between `−a` and `a`
/// (and at least `b` in magnitude), a square below `2^(W−1)` is `[b², a²]` both signed and
/// unsigned, and one below `2^W` unsigned; so is the square of an unsigned `[l, h]` with `h²`
/// below `2^W`. `None` when neither applies.
pub(crate) fn square_range(x: &Facts) -> Option<Facts> {
    let w = x.width();
    let wb = u32::from(w.bits());
    if wb > 64 {
        return None;
    }
    let (sl, sh) = (x.srange.lo().to_i128()?, x.srange.hi().to_i128()?);
    let (ul, uh) = (x.urange.lo().to_u128()?, x.urange.hi().to_u128()?);
    let top = 1u128 << wb;
    let (amin, amax) = if sl <= 0 && sh >= 0 {
        (0, sl.unsigned_abs().max(sh.unsigned_abs()))
    } else {
        let (a, b) = (sl.unsigned_abs(), sh.unsigned_abs());
        (a.min(b), a.max(b))
    };
    let mut u = URange::full(w);
    let mut sr = SRange::full(w);
    let range = |lo: u128, hi: u128| {
        URange::new(
            BitVec::wrapping_from_u128(w, lo),
            BitVec::wrapping_from_u128(w, hi),
        )
    };
    let sq = |v: u128| v.checked_mul(v);
    if let (Some(lo), Some(hi)) = (sq(amin), sq(amax))
        && hi < top
    {
        u = range(lo, hi)?;
        if hi < top >> 1 {
            sr = SRange::new(
                BitVec::wrapping_from_u128(w, lo),
                BitVec::wrapping_from_u128(w, hi),
            )?;
        }
    }
    if let (Some(lo), Some(hi)) = (sq(ul), sq(uh))
        && hi < top
    {
        u = u.meet(&range(lo, hi)?)?;
    }
    if u.is_full() && sr.is_full() {
        return None;
    }
    Facts::new(KnownBits::unknown(w), u, sr)
}

/// The known low bits of `x·x` from those of `x` across all widths `1..=512`:
/// - Bit 1 of a square is always 0 (`x² ≡ 0, 1 (mod 4)`), and when bits `1..=z₁` of `x` are 0
///   (`x = b₀ + 2^{z₁+1}·q` with `b₀ ∈ {0, 1}`), `x² = b₀ + 2^{z₁+2}·b₀·q + 2^{2z₁+2}·q²` has
///   bits `1..=z₁+1` all zero.
/// - When the low `L ≥ 1` bits of `x` are known: if all zero (`x = 2^L·z`), `x² = 4^L·z²` has
///   `2L` low zeros and bit `2L + 1` clear; otherwise `x = 2^t·y` with `y` odd and its low
///   `j = L − t` bits known, so `y²` is known modulo `2^(j + 1)` (or modulo 8 when `j = 1`, since
///   every odd square is `1 (mod 8)`), determining `x² = 4^t·y²` modulo `2^(2t + n)`.
pub(crate) fn square_known(x: &Facts) -> Facts {
    let w = x.width();
    let wb = u32::from(w.bits());
    if wb <= 1 {
        return Facts::top(w);
    }
    let kn = x.known;
    let l = kn.known_low_prefix().min(wb);
    let mut ones = BitVec::zero(w);
    let mut zeros;
    if l == 0 {
        let shifted_z = known::bv_lshr(&kn.known_zero(), 1);
        let z1 = known::trailing_zeros(&known::bv_not(&shifted_z)).min(wb - 1);
        let top_z = (z1 + 2).min(wb);
        zeros = known::bv_and(&known::low_mask(w, top_z), &known::bv_not(&BitVec::one(w)));
    } else {
        let low_l = known::low_mask(w, l);
        let v = known::bv_and(&kn.known_one(), &low_l);
        if v.is_zero() {
            let z_len = l.saturating_mul(2).min(wb);
            zeros = known::low_mask(w, z_len);
            let extra = l.saturating_mul(2).saturating_add(1);
            if extra < wb {
                zeros = known::bv_or(&zeros, &known::bv_shl(&BitVec::one(w), extra));
            }
        } else {
            let t = known::trailing_zeros(&v);
            let j = l - t;
            let n = if j == 1 { 3 } else { j.saturating_add(1) };
            let n_clamped = n.min(wb);
            let y = known::bv_lshr(&v, t);
            let ysq = known::bv_and(
                &BitVec::bin_unchecked(crate::ops::BinOp::Mul, &y, &y),
                &known::low_mask(w, n_clamped),
            );
            let shift = t.saturating_mul(2);
            let bits = shift.saturating_add(n).min(wb);
            let mask_bits = known::low_mask(w, bits);
            let value = if shift >= wb {
                BitVec::zero(w)
            } else {
                known::bv_and(&known::bv_shl(&ysq, shift), &mask_bits)
            };
            ones = value;
            zeros = known::bv_and(&mask_bits, &known::bv_not(&value));
        }
    }
    Facts::from_known(KnownBits::from_masks(zeros, ones))
}
