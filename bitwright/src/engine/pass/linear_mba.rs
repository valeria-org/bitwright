//! The linear-MBA pass: linear combinations of bitwise functions of at most [`MAX_ATOMS`]
//! atoms, `E = c + Σ aᵢ·fᵢ(x₁, …, xₜ)`.
//!
//! Every bitwise function is an integer combination of conjunctions,
//! `f(x) = Σ_S c_S · AND_S(x)` (with `AND_∅ = −1`), bit by bit and therefore exactly in
//! Z/2^W. So a linear MBA is determined by its *signature*: its values at the 2^t corners
//! where every atom is 0 or all-ones (`AND_S = −1` exactly when every atom of `S` is set). The
//! pass recognizes the fragment (linear operators over bitwise functions of atoms, with only 0
//! and all-ones constants inside the bitwise parts), evaluates the signature, and emits the
//! cheaper of:
//!
//! - the affine form `c + Σ kⱼ·xⱼ`, when no conjunction of two or more atoms has a coefficient;
//! - `u₀ + Σₖ (u₀ − uₖ)·gₖ`, where `u₀, u₁, …` are the distinct signature values and `gₖ` is
//!   the minimum form of the bitwise function true exactly at the corners with value `uₖ`
//!   (three atoms or fewer, from the bitwise pass's table);
//! - the conjunction form `c + Σ_S k_S·AND_S` itself, read off the Möbius transform (any number
//!   of atoms), when a conjunction of two or more atoms remains.
//!
//! Both have the input's signature and are linear MBAs, so they are equal to it. The result
//! replaces the node when the DAG gets smaller, or stays the same size and the node becomes a
//! smaller tree (an XOR written as a sum whose parts something else reads).
//!
//! *Extensions.* A fragment reaches through `sext` and `zext` of bitwise functions of narrower
//! values (a lifter's `sext<64>(a & b)` over 32-bit `a`, `b`): the function is read over the
//! narrow atoms lifted to the root's width by the same cast, since `sext(f(a, b))` is
//! `f(sext a, sext b)` for every bitwise `f`, and `zext(f(a, b))` is `f(zext a, zext b)` when
//! `f` is 0 at 0, else that plus `2^W` (see [`interior`]). The emission is over the lifted
//! atoms, which it builds; the commit rule's boundary stays at the narrow atoms, so they count.

use super::{
    Counts, Fin, Marks, PassKind, Runner, Step, Stop, bitwise, finish_with, linear, worth_building,
};
use crate::BitVec;
use crate::engine::budget::{Counter, Exhausted};
use crate::engine::dispatch::bit;
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::ops::{BinOp, UnOp};

mod zero_set;
pub(super) use zero_set::reduce_predicate;
#[cfg(feature = "prove")]
pub(crate) use zero_set::{directed_zero_pair, try_wide_pair};

/// The most atoms (the signature has 2^t entries).
pub(crate) const MAX_ATOMS: usize = 8;

/// The part of a call's pass work one decomposition over the basis of small bitwise
/// functions may read (see [`solve`]): 1,024 units with fuel `1 << 14`, where a sum over
/// five or six atoms reads up to 13,000 and the forty-three sums of one question read more
/// than the call's other passes had left; 262,144 at the default.
const COBRA_SHARE: u64 = 256;

/// The fraction of a call's pass work all deferred links of one declined chain may spend in
/// [`held_back`], and its floor.
const HELD_BACK_SHARE: u64 = 32;
const HELD_BACK_MIN: u64 = 2048;

/// The most fragment nodes examined per candidate.
const MAX_REGION: usize = 2048;

/// The fragment below `root`: its atoms (in the context's canonical order), its interior nodes
/// in post-order, and whether it mixes linear and bitwise operators.
struct Region {
    /// The atoms the signature and the emission are over, in the canonical order: nodes of
    /// the root's width, among them the lifted atoms of the narrow atoms under casts.
    atoms: Vec<u32>,
    /// The interior nodes, operands first: the root's width, and under a cast its operand's.
    order: Vec<u32>,
    mixed: bool,
    /// The region's boundary for the commit rule: the atoms, with each narrow atom in place of
    /// its lifted one (which the emission builds, so it counts as new).
    bounds: Vec<u32>,
    /// Per narrow atom (under a cast): the lifted atom standing for it.
    lifts: Vec<(u32, u32)>,
    /// Atoms proved to be equal (`negate = false`) or the bitwise complement (`negate = true`,
    /// `a + b == -1`) of an earlier atom: `(alias_atom, base_atom, negate)`. Evaluated as
    /// `base_atom` or `!base_atom` in the signature without spending a fresh variable column.
    complements: Vec<(u32, u32, bool)>,
    /// Atoms proved to be the disjoint bitwise union of two other atoms (`rotl(x, k) ==
    /// (x << k) | (x >>u (w - k))`): `(rot_atom, shl_atom, lshr_atom)`. Evaluated as
    /// `shl_atom | lshr_atom` in the signature without spending a fresh variable column.
    rot_unions: Vec<(u32, u32, u32)>,
}

fn is_linear(op: OpCode) -> bool {
    matches!(
        op,
        OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Mul | OpCode::Shl
    )
}

fn is_bitwise(op: OpCode) -> bool {
    matches!(op, OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not)
}

/// How a node is read by its user: as a term of a linear combination, or as an operand of a
/// bitwise function (which must itself be a bitwise function of atoms).
#[derive(Copy, Clone, PartialEq, Eq)]
enum Mode {
    Linear,
    Bitwise,
}

/// Whether node `i` is interior when read in `mode` (otherwise it is an atom).
///
/// A cast is interior too (see the module notes on extensions): its operand is read as a
/// bitwise function at the narrower width, over narrow atoms the emission lifts. A sign
/// extension of a bitwise function is the function of the sign extensions (sign replication
/// commutes with every bitwise operator); a zero extension of one is the function of the zero
/// extensions when the function is 0 at 0 (above the operand's width every lifted atom is 0),
/// and that plus `2^W` when it is all ones there (`zext(~a)` is `~zext(a) + 2^W`, i.e.
/// `lowmask(W) − zext(a)`), which is a term but no operand of a bitwise function.
fn interior(cx: &Context, i: u32, mode: Mode) -> bool {
    interior_ext(cx, i, mode, None, false)
}

fn interior_ext(
    cx: &Context,
    i: u32,
    mode: Mode,
    forced: Option<&Marks>,
    allow_const_atoms: bool,
) -> bool {
    let n = cx.node(i);
    if let Some(v) = cx.const_val(i) {
        // Inside bitwise functions only 0 and all-ones are uniform across bit positions.
        return mode == Mode::Linear || v.is_zero() || v.is_ones();
    }
    let unforced_const =
        |c: u32| cx.const_val(c).is_some() && !forced.is_some_and(|f| f.contains(c));
    match n.op {
        // The zero-extension test needs the actual atom boundary. It runs in
        // post-order once the walk has seen all readings of each node.
        OpCode::Sext | OpCode::Zext => true,
        OpCode::Extract if n.b == 0 => {
            (is_bitwise(cx.node(n.a).op) || is_linear(cx.node(n.a).op))
                && interior_ext(cx, n.a, mode, forced, false)
        }
        // Linear operators are terms, never operands of a bitwise function.
        OpCode::Mul => mode == Mode::Linear && (unforced_const(n.a) || unforced_const(n.b)),
        OpCode::Shl => mode == Mode::Linear && unforced_const(n.b),
        op if is_linear(op) => mode == Mode::Linear,
        // A bitwise operator whose constant operands are all 0 or all-ones (or treated as shared
        // constant atoms in proof-only `difference_is_zero` checks).
        op if is_bitwise(op) => {
            allow_const_atoms
                || n.children()
                    .all(|c| cx.const_val(c).is_none_or(|v| v.is_zero() || v.is_ones()))
        }
        _ => false,
    }
}

/// The mode in which node `i`'s operands are read, when `i` is read in `mode`.
fn operand_mode(cx: &Context, i: u32, mode: Mode) -> Mode {
    match cx.node(i).op {
        OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Zext | OpCode::Sext => Mode::Bitwise,
        // `~x` is `−x − 1` among terms and a bitwise function among bitwise operands;
        // `trunc<w>(x)` (`extract<0, w>`) is a homomorphism in both modes.
        OpCode::Not | OpCode::Extract => mode,
        _ => Mode::Linear,
    }
}

enum Walk {
    /// A node is interior in one reading and an atom in another: it must be an atom.
    Conflict(u32),
    Over,
    Exhausted(Exhausted),
}

/// A walk's stack entry: the node, its mode, whether its operands are listed, and the cast it
/// is under (its kind and the cast node).
type Frame = (u32, Mode, bool, Option<(OpCode, u32)>);

/// The walks' and signatures' buffers, kept by the runner and reused.
#[derive(Default)]
pub(crate) struct Scratch {
    /// In a walk, per node reached: bit 0 whether it is interior, bit 1 + mode the readings
    /// seen, bit 3 the value above a zero-extended word. In a signature, per region node: its row
    /// of corner values in `words`.
    seen: Counts,
    /// Nodes that must be atoms.
    forced: Marks,
    stack: Vec<Frame>,
    words: Vec<u64>,
    /// In a walk, per node under a cast: the kind of cast it was first reached under, and that
    /// cast. A node reached under casts of two kinds would be two functions of the lifted
    /// atoms: the second cast is an atom.
    under: IdMap<u32, (OpCode, u32)>,
    /// In a phase run, per link of an additive chain that left its solve to its user: that
    /// user (see [`step`]).
    deferred: IdMap<u32, u32>,
    /// Nodes whose `solve` declined on cost (`worth_building`) in this call, with their region
    /// boundary and candidate cost ceiling `(bounds, most)`. Re-checking `worth_building` on
    /// subsequent rounds avoids recomputing identical signatures and CoBRA decompositions while
    /// refcounts have not dropped.
    declined: IdMap<u32, (Vec<u32>, u32)>,
    /// Nodes where `solve_bitpos_mba` found no smaller candidate in this call (purely syntactic,
    /// so subsequent rounds need not re-run bit-parallel evaluation on the same node).
    bitpos_none: crate::hash::IdSet<u32>,
    /// `(node, k, exact_prefix)` triples where `simplify_prefix` found no smaller modulo-`2^k` form.
    prefix_none: crate::hash::IdSet<(u32, u16, bool)>,
    /// Set once `solve_lane_linear_mba` collapses a sum in this call so its immediate bitwise
    /// parent can pack into one canonical SWAR adder before `Phase::Mba` runs.
    lane_solved: bool,
    /// Immutable per-node cache for [`defers`]: `None` if `region` overflowed/failed,
    /// `Some(fit)` if `region` succeeded and `fit` says whether the parent owns this mixed region.
    defer_fit: IdMap<u32, Option<bool>>,
    /// Immutable negative caches for additive sub-solvers (after passing `chain_parent`).
    select_coeff_none: crate::hash::IdSet<u32>,
    masked_none: crate::hash::IdSet<u32>,
    lane_none: crate::hash::IdSet<u32>,
    /// Nodes whose unbounded top-level `solve` returned `Fin::FINAL` with no `declined` entry.
    step_none: crate::hash::IdSet<u32>,
    /// Reusable workspace for bit-position arbitrary-mask linear MBA proving & normalization.
    bitpos: super::bitpos_mba::LinearWorkspace,
}

impl Scratch {
    /// A phase run begins: what the chains deferred was of the one before.
    pub(crate) fn begin(&mut self) {
        self.deferred.clear();
    }
}

/// Check zero extensions read inside bitwise functions. A narrow atom is
/// zero above its width, even if its own syntax (e.g. `~x | 7`) would give
/// a different value. Evaluate only the selected interior, once per node.
/// If an extension needs the arithmetic correction, retry with it opaque.
fn check_extensions(
    cx: &Context,
    order: &[u32],
    s: &mut Scratch,
    mut charge: impl FnMut() -> Result<(), Exhausted>,
) -> Result<(), Walk> {
    const ABOVE: u32 = 8;
    for &i in order {
        let n = cx.node(i);
        let above = |j| {
            s.seen
                .get(j)
                .map(|state| state & ABOVE != 0)
                .ok_or(Walk::Over)
        };
        if n.op == OpCode::Zext {
            let state = s.seen.get(i).ok_or(Walk::Over)?;
            if state & (2 << Mode::Bitwise as u32) != 0 && above(n.a)? {
                return Err(Walk::Conflict(i));
            }
        } else if let Some(&(OpCode::Zext, _)) = s.under.get(&i) {
            charge().map_err(Walk::Exhausted)?;
            let bit = match n.op {
                OpCode::Const => cx.const_val(i).is_some_and(|v| v.is_ones()),
                OpCode::Not => !above(n.a)?,
                OpCode::And => above(n.a)? && above(n.b)?,
                OpCode::Or => above(n.a)? || above(n.b)?,
                OpCode::Xor => above(n.a)? ^ above(n.b)?,
                _ => return Err(Walk::Over),
            };
            if bit {
                s.seen.set(i, s.seen.get(i).ok_or(Walk::Over)? | ABOVE);
            }
        }
    }
    Ok(())
}

fn walk<const QUICK: bool>(
    cx: &Context,
    root: u32,
    s: &mut Scratch,
    mut charge: impl FnMut() -> Result<(), Exhausted>,
    allow_slice_rot: bool,
    allow_const_atoms: bool,
) -> Result<Region, Walk> {
    s.seen.begin(cx.len());
    s.under.clear();
    let mut reached = 0usize;
    let mut order = Vec::new();
    let mut atoms = Vec::new();
    // Narrow atoms, each with the kind of cast it is under (lifted after the walk).
    let mut narrow: Vec<(u32, OpCode)> = Vec::new();
    let (mut lin, mut bit) = (false, false);
    s.stack.clear();
    s.stack.push((root, Mode::Linear, false, None));
    while let Some((i, mode, expanded, lift)) = s.stack.pop() {
        if expanded {
            order.push(i);
            continue;
        }
        let op = cx.node(i).op;
        // Under a cast: bitwise operators over uniform constants, nothing else (a cast there
        // is an atom too, lifted by the outer one).
        let inner = (!QUICK || !matches!(op, OpCode::Sext | OpCode::Zext | OpCode::Extract))
            && !s.forced.contains(i)
            && interior_ext(
                cx,
                i,
                mode,
                Some(&s.forced),
                allow_const_atoms && lift.is_none(),
            )
            && match lift {
                None => true,
                Some((OpCode::Extract, cast)) => {
                    is_bitwise(op)
                        || cx.const_val(i).is_some()
                        || matches!(op, OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Mul)
                        || (op == OpCode::Shl
                            && cx
                                .const_val(cx.node(i).b)
                                .and_then(|v| v.to_u64())
                                .is_some_and(|s| s < u64::from(cx.wid(cast))))
                }
                Some(_) => is_bitwise(op) || cx.const_val(i).is_some(),
            };
        if let Some((kind, cast)) = lift {
            match s.under.get(&i) {
                Some(&(k, _)) if k != kind => return Err(Walk::Conflict(cast)),
                Some(_) => {}
                None => {
                    s.under.insert(i, (kind, cast));
                }
            }
        }
        let read = 2 << mode as u32;
        match s.seen.get(i) {
            Some(state) => {
                if (state & 1 == 1) != inner {
                    return Err(Walk::Conflict(i));
                }
                if state & read != 0 {
                    continue;
                }
                s.seen.set(i, state | read);
                if !inner {
                    continue;
                }
            }
            None => {
                s.seen.set(i, u32::from(inner) | read);
                reached += 1;
                if QUICK {
                    charge().map_err(Walk::Exhausted)?;
                }
                if reached > if QUICK { 160 } else { MAX_REGION } {
                    return Err(Walk::Over);
                }
                if !inner {
                    match lift {
                        Some((kind, _)) => narrow.push((i, kind)),
                        None => atoms.push(i),
                    }
                    if atoms.len() + narrow.len() > if QUICK { 5 } else { MAX_ATOMS + 4 } {
                        return Err(Walk::Over);
                    }
                    continue;
                }
                s.stack.push((i, mode, true, lift));
            }
        }
        lin |= is_linear(op);
        // (A complement under a cast counts: `zext(~a)` is a term the linear pass cannot read
        // without the extension of `a`.)
        bit |= matches!(op, OpCode::And | OpCode::Or | OpCode::Xor)
            || (op == OpCode::Not && lift.is_some());
        let m = operand_mode(cx, i, mode);
        let under = match op {
            OpCode::Zext | OpCode::Sext | OpCode::Extract => Some((op, i)),
            _ => lift,
        };
        for c in cx.node(i).children() {
            s.stack.push((c, m, false, under));
        }
    }
    // Only the first visit schedules an expanded frame. Later readings
    // update the mode bits, so a shared cast used in both modes is checked.
    if !s.under.is_empty() {
        check_extensions(cx, &order, s, charge)?;
    }
    // The canonical order of the atoms, independent of node indices.
    atoms.sort_by(|a, b| cx.order(*a, *b));
    let mut reg = Region {
        bounds: atoms
            .iter()
            .copied()
            .chain(narrow.iter().map(|&(a, _)| a))
            .collect(),
        atoms,
        order,
        mixed: lin && bit,
        // The kinds, until the atoms are lifted (see `lift`).
        lifts: narrow.iter().map(|&(a, k)| (a, k as u32)).collect(),
        complements: Vec::new(),
        rot_unions: Vec::new(),
    };
    if !QUICK {
        merge_rot_union_atoms(cx, &mut reg, allow_slice_rot);
        merge_complement_atoms(cx, &mut reg);
    }
    if reg.atoms.len() + reg.lifts.len() > if QUICK { 5 } else { MAX_ATOMS } {
        return Err(Walk::Over);
    }
    Ok(reg)
}

/// Canonical leaf key `(node, low_mask)` for `flatten_affine`, unifying `x & m` with
/// `zext<w>(extract<0, k>(x))` (`m = 2^k - 1`) and unwrapping truncations/low-extracts `>= w`.
fn affine_leaf(cx: &Context, mut i: u32, w: u16, full: u64) -> (u32, u64) {
    for _ in 0..4 {
        let n = cx.node(i);
        match n.op {
            OpCode::Extract if n.b == 0 && n.width >= w && cx.wid(n.a) <= 64 => i = n.a,
            OpCode::Zext if n.width >= w && cx.wid(n.a) >= w && cx.wid(n.a) <= 64 => i = n.a,
            _ => break,
        }
    }
    let n = cx.node(i);
    match n.op {
        OpCode::Zext if n.width == w => {
            let inner = cx.node(n.a);
            if inner.op == OpCode::Extract
                && inner.b == 0
                && cx.wid(inner.a) == w
                && inner.width < w
            {
                let m = (1u64 << inner.width) - 1;
                return (inner.a, m);
            }
        }
        OpCode::And => {
            if let Some(m) = cx.const_val(n.b).and_then(|v| v.to_u64()) {
                return (n.a, m & full);
            }
            if let Some(m) = cx.const_val(n.a).and_then(|v| v.to_u64()) {
                return (n.b, m & full);
            }
        }
        _ => {}
    }
    (i, full)
}

/// Flatten a small additive node (`<= 64` bits) into `(sorted_terms, bias)` mod `2^w`,
/// expanding disjoint `Or` (`a | b == a + b`), subset `Xor` with a constant (`c ^ x == c - x`),
/// and width-reducing ring homomorphisms (`trunc`, low `extract`).
fn flatten_affine(cx: &Context, root: u32, w: u16) -> Option<AffineForm> {
    let mask = u64::MAX >> (64 - w);
    let mut bias = 0u64;
    let mut parts: Vec<((u32, u64), u64)> = Vec::new();
    let mut stack: Vec<(u32, u64, u8)> = vec![(root, 1, 16)];
    let mut steps = 0usize;
    while let Some((i, k, depth)) = stack.pop() {
        steps += 1;
        if steps > 64 || parts.len() > 24 {
            return None;
        }
        if k & mask == 0 {
            continue;
        }
        let n = cx.node(i);
        if depth == 0 {
            parts.push((affine_leaf(cx, i, w, mask), k));
            continue;
        }
        match n.op {
            OpCode::Const => {
                bias = bias.wrapping_add(k.wrapping_mul(cx.const_val(i)?.to_u64()?));
            }
            OpCode::Extract if n.b == 0 && n.width >= w && cx.wid(n.a) <= 64 => {
                stack.push((n.a, k, depth - 1));
            }
            OpCode::Zext if n.width >= w && cx.wid(n.a) >= w && cx.wid(n.a) <= 64 => {
                stack.push((n.a, k, depth - 1));
            }
            OpCode::Add => {
                stack.push((n.a, k, depth - 1));
                stack.push((n.b, k, depth - 1));
            }
            OpCode::Sub => {
                stack.push((n.a, k, depth - 1));
                stack.push((n.b, k.wrapping_neg(), depth - 1));
            }
            OpCode::Neg => {
                stack.push((n.a, k.wrapping_neg(), depth - 1));
            }
            OpCode::Not => {
                bias = bias.wrapping_sub(k);
                stack.push((n.a, k.wrapping_neg(), depth - 1));
            }
            OpCode::Mul if cx.const_val(n.b).and_then(|v| v.to_u64()).is_some() => {
                let c = cx.const_val(n.b)?.to_u64()?;
                stack.push((n.a, k.wrapping_mul(c), depth - 1));
            }
            OpCode::Mul if cx.const_val(n.a).and_then(|v| v.to_u64()).is_some() => {
                let c = cx.const_val(n.a)?.to_u64()?;
                stack.push((n.b, k.wrapping_mul(c), depth - 1));
            }
            OpCode::Shl
                if cx
                    .const_val(n.b)
                    .and_then(|v| v.to_u64())
                    .is_some_and(|s| s < u64::from(cx.wid(i))) =>
            {
                let s = cx.const_val(n.b)?.to_u64()?;
                if s < u64::from(w) {
                    stack.push((n.a, k << s, depth - 1));
                }
            }
            OpCode::Or if (atom_may_one(cx, n.a, 8) & atom_may_one(cx, n.b, 8) & mask) == 0 => {
                stack.push((n.a, k, depth - 1));
                stack.push((n.b, k, depth - 1));
            }
            OpCode::Xor if cx.const_val(n.b).and_then(|v| v.to_u64()).is_some() => {
                let c = cx.const_val(n.b)?.to_u64()? & mask;
                if (atom_may_one(cx, n.a, 8) & !c & mask) == 0 {
                    bias = bias.wrapping_add(k.wrapping_mul(c));
                    stack.push((n.a, k.wrapping_neg(), depth - 1));
                } else {
                    parts.push((affine_leaf(cx, i, w, mask), k));
                }
            }
            OpCode::Xor if cx.const_val(n.a).and_then(|v| v.to_u64()).is_some() => {
                let c = cx.const_val(n.a)?.to_u64()? & mask;
                if (atom_may_one(cx, n.b, 8) & !c & mask) == 0 {
                    bias = bias.wrapping_add(k.wrapping_mul(c));
                    stack.push((n.b, k.wrapping_neg(), depth - 1));
                } else {
                    parts.push((affine_leaf(cx, i, w, mask), k));
                }
            }
            _ => parts.push((affine_leaf(cx, i, w, mask), k)),
        }
    }
    parts.sort_unstable_by_key(|&(key, _)| key);
    parts.dedup_by(|next, prev| {
        if next.0 != prev.0 {
            return false;
        }
        prev.1 = prev.1.wrapping_add(next.1);
        true
    });
    parts.retain(|(_, c)| *c & mask != 0);
    for (_, c) in &mut parts {
        *c &= mask;
    }
    Some((parts, bias & mask))
}

type AffineForm = (Vec<((u32, u64), u64)>, u64);

/// Detect pairs of atoms `a, b` in `reg.atoms` that are equal (`a == b`) or bitwise complements
/// (`a + b == -1 (mod 2^w)`, i.e. `b == ~a`), either via bit-provenance across all widths
/// `1..=512` or via flattened affine forms (`x * (-C) - 1` beside `x * C`).
fn merge_complement_atoms(cx: &Context, reg: &mut Region) {
    if reg.atoms.len() < 2 {
        return;
    }
    let w = cx.wid(reg.atoms[0]);
    if w == 0 {
        return;
    }
    merge_bit_provenance_atoms(cx, reg, w);
    if reg.atoms.len() >= 2 && w <= 64 {
        merge_complement_atoms_at(cx, reg, w);
    }
    // Resolve any 2-step chains (`comp -> mid -> base`) so every `base` in `reg.complements`
    // is guaranteed to remain in `reg.atoms`.
    if reg.complements.len() >= 2 {
        let snap = reg.complements.clone();
        for entry in &mut reg.complements {
            while let Some(&(_, next_base, next_neg)) = snap.iter().find(|&&(c, _, _)| c == entry.1)
            {
                if next_base == entry.1 {
                    break;
                }
                entry.1 = next_base;
                entry.2 ^= next_neg;
            }
        }
    }
}

fn merge_bit_provenance_atoms(cx: &Context, reg: &mut Region, w: u16) {
    if reg.atoms.len() < 2 || w == 0 || w > super::shuffle::MAX_WIDTH {
        return;
    }
    if !reg.atoms.iter().all(|&a| cx.wid(a) == w) {
        return;
    }
    let runs: Vec<Option<Vec<super::shuffle::BitRun>>> = reg
        .atoms
        .iter()
        .map(|&a| super::shuffle::bit_runs_of(cx, a, 24))
        .collect();
    let mut dropped = vec![false; reg.atoms.len()];
    for j in 1..reg.atoms.len() {
        let Some(rj) = &runs[j] else { continue };
        let inv_rj = super::shuffle::runs_invert(rj);
        for i in 0..j {
            if dropped[i] {
                continue;
            }
            let Some(ri) = &runs[i] else { continue };
            if ri == rj {
                reg.complements.push((reg.atoms[j], reg.atoms[i], false));
                dropped[j] = true;
                break;
            }
            if *ri == inv_rj {
                reg.complements.push((reg.atoms[j], reg.atoms[i], true));
                dropped[j] = true;
                break;
            }
        }
    }
    if dropped.iter().any(|&d| d) {
        let mut idx = 0;
        reg.atoms.retain(|_| {
            let keep = !dropped[idx];
            idx += 1;
            keep
        });
    }
}

fn merge_complement_atoms_at(cx: &Context, reg: &mut Region, eff_w: u16) {
    if reg.atoms.len() < 2 || eff_w == 0 || eff_w > 64 {
        return;
    }
    let full_w = cx.wid(reg.atoms[0]);
    if full_w < eff_w || full_w > 64 {
        return;
    }
    if !reg.atoms.iter().any(|&a| {
        matches!(
            cx.node(a).op,
            OpCode::Add
                | OpCode::Sub
                | OpCode::Neg
                | OpCode::Not
                | OpCode::Mul
                | OpCode::Shl
                | OpCode::Extract
                | OpCode::Const
        )
    }) {
        return;
    }
    let mask = u64::MAX >> (64 - eff_w);
    let forms: Vec<Option<AffineForm>> = reg
        .atoms
        .iter()
        .map(|&a| {
            (cx.wid(a) == full_w)
                .then(|| flatten_affine(cx, a, eff_w))
                .flatten()
        })
        .collect();
    let mut dropped = vec![false; reg.atoms.len()];
    for j in 1..reg.atoms.len() {
        let Some((pj, bj)) = &forms[j] else { continue };
        for i in 0..j {
            if dropped[i] {
                continue;
            }
            let Some((pi, bi)) = &forms[i] else { continue };
            if pi.len() != pj.len() {
                continue;
            }
            let same = *bi == *bj && pi == pj;
            let comp = bi.wrapping_add(*bj) & mask == mask
                && pi
                    .iter()
                    .zip(pj)
                    .all(|(&(ta, ca), &(tb, cb))| ta == tb && ca.wrapping_add(cb) & mask == 0);
            if same || comp {
                reg.complements.push((reg.atoms[j], reg.atoms[i], comp));
                dropped[j] = true;
                break;
            }
        }
    }
    if !reg.complements.is_empty() {
        let mut idx = 0;
        reg.atoms.retain(|_| {
            let keep = !dropped[idx];
            idx += 1;
            keep
        });
    }
}

/// Detect any atom `u` proved equal to `a | b` for two other kept atoms `a, b` in `reg.atoms`
/// across widths `2..=512` (including `rotl(x, s) == (x << s) | (x >>u (w - s))`, bit-affine
/// masked/flipped rotations when `allow_slice_rot` is enabled, and limb concatenations
/// `concat(hi, lo) == (zext(hi) << k) | zext(lo)`). Evaluated as `a | b` in the signature
/// without spending an extra variable column.
fn merge_rot_union_atoms(cx: &Context, reg: &mut Region, allow_slice_rot: bool) {
    if reg.atoms.len() < 3 {
        return;
    }
    let w = cx.wid(reg.atoms[0]);
    if !(2..=super::shuffle::MAX_WIDTH).contains(&w) {
        return;
    }
    let has_rot_or_concat = reg.atoms.iter().any(|&a| {
        matches!(
            cx.node(a).op,
            OpCode::RotL | OpCode::RotR | OpCode::Concat | OpCode::Bswap | OpCode::BitRev
        )
    });
    if !allow_slice_rot && !has_rot_or_concat {
        return;
    }
    let runs: Vec<Option<Vec<super::shuffle::BitRun>>> = reg
        .atoms
        .iter()
        .map(|&a| {
            (cx.wid(a) == w)
                .then(|| super::shuffle::bit_runs_of(cx, a, 24))
                .flatten()
        })
        .collect();
    let mut dropped = vec![false; reg.atoms.len()];
    let mut used = vec![false; reg.atoms.len()];
    let n = reg.atoms.len();
    for u in 0..n {
        if dropped[u] || used[u] {
            continue;
        }
        if !allow_slice_rot
            && !matches!(
                cx.node(reg.atoms[u]).op,
                OpCode::RotL | OpCode::RotR | OpCode::Concat | OpCode::Bswap | OpCode::BitRev
            )
        {
            continue;
        }
        let Some(ru) = &runs[u] else { continue };
        'pair: for i in 0..n {
            if i == u || dropped[i] {
                continue;
            }
            let Some(ri) = &runs[i] else { continue };
            for j in (i + 1)..n {
                if j == u || dropped[j] {
                    continue;
                }
                let Some(rj) = &runs[j] else { continue };
                if super::shuffle::runs_is_or(ru, ri, rj) {
                    reg.rot_unions
                        .push((reg.atoms[u], reg.atoms[i], reg.atoms[j]));
                    dropped[u] = true;
                    used[i] = true;
                    used[j] = true;
                    break 'pair;
                }
            }
        }
    }
    if !reg.rot_unions.is_empty() {
        let mut idx = 0;
        reg.atoms.retain(|_| {
            let keep = !dropped[idx];
            idx += 1;
            keep
        });
    }
}

/// Lifts the region's narrow atoms: each becomes the cast of its kind to the root's width
/// (built, so counted as new by the commit rule, the narrow atom staying the boundary), and
/// joins the atoms in the canonical order.
fn lift(r: &mut Runner<'_, '_>, cx: &mut Context, reg: &mut Region, w: u16) -> Result<(), Stop> {
    let kinds = core::mem::take(&mut reg.lifts);
    let had_lifts = !kinds.is_empty();
    for (a, kind) in kinds {
        let sext = kind == OpCode::Sext as u32;
        let trunc = kind == OpCode::Extract as u32;
        let l = r.build(cx, |cx| {
            if trunc {
                cx.c_extract(a, 0, w)
            } else if sext {
                cx.c_sext(a, w)
            } else {
                cx.c_zext(a, w)
            }
        })?;
        reg.lifts.push((a, l));
        if !reg.atoms.contains(&l) {
            reg.atoms.push(l);
        }
    }
    reg.atoms.sort_by(|a, b| cx.order(*a, *b));
    if had_lifts {
        merge_complement_atoms(cx, reg);
    }
    Ok(())
}

fn region(r: &mut Runner<'_, '_>, cx: &Context, root: u32) -> Result<Option<Region>, Stop> {
    region_ext(r, cx, root, false, false)
}

fn region_ext(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    root: u32,
    allow_slice_rot: bool,
    allow_const_atoms: bool,
) -> Result<Option<Region>, Stop> {
    let s = &mut r.linear_mba;
    s.forced.begin(cx.len());
    for _ in 0..32 {
        let charge = || r.meter.charge(Counter::PassWork, 1);
        match walk::<false>(cx, root, s, charge, allow_slice_rot, allow_const_atoms) {
            Ok(reg) => return Ok(Some(reg)),
            Err(Walk::Exhausted(reason)) => return Err(reason.into()),
            Err(Walk::Conflict(i)) if i != root => {
                s.forced.insert(i);
            }
            Err(_) => return Ok(None),
        }
    }
    Ok(None)
}

/// Corner at which all zero-extended atoms are zero. When an atom was
/// merged as the complement of a retained one, its representative must
/// be all ones here. These choices cannot conflict: zero extensions have
/// a zero top bit and cannot be complements of each other.
fn zext_corner(cx: &Context, reg: &Region) -> usize {
    if reg.lifts.is_empty() || reg.complements.is_empty() {
        return 0;
    }
    let mut corner = 0;
    for (j, &atom) in reg.atoms.iter().enumerate() {
        if reg.complements.iter().any(|&(alias, base, inverted)| {
            base == atom && inverted && cx.node(alias).op == OpCode::Zext
        }) {
            corner |= 1 << j;
        }
    }
    corner
}

/// The values of the root at the 2^t corners (corner `p`: atom `j` is all-ones when bit `j` of
/// `p` is set).
fn signature(cx: &Context, reg: &Region, root: u32, s: &mut Scratch) -> Vec<BitVec> {
    let w = cx.width_of(root);
    match signature_words(cx, reg, root, s) {
        Some(row) => row
            .iter()
            .map(|&v| BitVec::wrapping_from_u64(w, v))
            .collect(),
        None => signature_wide(cx, reg, root),
    }
}

fn signature_words<'a>(
    cx: &Context,
    reg: &Region,
    root: u32,
    s: &'a mut Scratch,
) -> Option<&'a [u64]> {
    let bits = u64::from(cx.wid(root));
    if bits > 64 {
        return None;
    }
    let zero = zext_corner(cx, reg);
    // Every region node has the root's width: a row of words per node, masked to it.
    let mask = u64::MAX >> (64 - bits);
    let t = reg.atoms.len();
    let nc = reg.complements.len();
    let nr = reg.rot_unions.len();
    let corners = 1usize << t;
    s.seen.begin(cx.len());
    s.words.clear();
    s.words.resize((t + nc + nr + reg.order.len()) * corners, 0);
    for (j, &a) in reg.atoms.iter().enumerate() {
        s.seen.set(a, j as u32);
        for (p, v) in s.words[j * corners..(j + 1) * corners]
            .iter_mut()
            .enumerate()
        {
            if p >> j & 1 == 1 {
                *v = mask;
            }
        }
    }
    for (ci, &(comp, base, negate)) in reg.complements.iter().enumerate() {
        let base_row = s.seen.get(base)?;
        let row_idx = t + ci;
        s.seen.set(comp, row_idx as u32);
        let (done, rest) = s.words.split_at_mut(row_idx * corners);
        let src = &done[base_row as usize * corners..(base_row as usize + 1) * corners];
        for (o, &x) in rest[..corners].iter_mut().zip(src) {
            *o = if negate { !x & mask } else { x & mask };
        }
    }
    for (ri, &(rot, shl, lshr)) in reg.rot_unions.iter().enumerate() {
        let r_shl = s.seen.get(shl)? as usize;
        let r_lshr = s.seen.get(lshr)? as usize;
        let row_idx = t + nc + ri;
        s.seen.set(rot, row_idx as u32);
        let (done, rest) = s.words.split_at_mut(row_idx * corners);
        let s1 = &done[r_shl * corners..(r_shl + 1) * corners];
        let s2 = &done[r_lshr * corners..(r_lshr + 1) * corners];
        for (o, (&x, &y)) in rest[..corners].iter_mut().zip(s1.iter().zip(s2)) {
            *o = (x | y) & mask;
        }
    }
    // A narrow atom reads as its lifted atom: under its cast, the nodes are evaluated at the
    // root's width over the lifted atoms (bitwise operators act by position).
    for &(a, l) in &reg.lifts {
        s.seen.set(a, s.seen.get(l)?);
    }
    for (k, &i) in reg.order.iter().enumerate() {
        let at = (t + nc + nr + k) * corners;
        s.seen.set(i, (t + nc + nr + k) as u32);
        let (done, rest) = s.words.split_at_mut(at);
        let out = &mut rest[..corners];
        if let Some(c) = cx.const_val(i) {
            // A uniform constant under a cast at the root's width.
            out.fill(if c.is_ones() {
                mask
            } else {
                c.limbs()[0] & mask
            });
            continue;
        }
        let n = cx.node(i);
        let operand = |x: u32| {
            s.seen
                .get(x)
                .map(|r| &done[r as usize * corners..(r as usize + 1) * corners])
        };
        let a = operand(n.a)?;
        match n.op {
            OpCode::Sext | OpCode::Extract => out.copy_from_slice(a),
            // The function of the lifted atoms, plus `2^W` where it is all ones at 0 (above
            // the operand's width, where the lifted atoms are 0).
            OpCode::Zext => {
                let above = if a[zero] == mask {
                    1u64 << cx.width_of(n.a).bits()
                } else {
                    0
                };
                out.iter_mut()
                    .zip(a)
                    .for_each(|(o, &x)| *o = x.wrapping_add(above) & mask);
            }
            OpCode::Not => out.iter_mut().zip(a).for_each(|(o, &x)| *o = !x & mask),
            OpCode::Neg => out
                .iter_mut()
                .zip(a)
                .for_each(|(o, &x)| *o = x.wrapping_neg() & mask),
            op => {
                let b = operand(n.b)?;
                let f: fn(u64, u64, u64) -> u64 = match op {
                    OpCode::Add => |x, y, _| x.wrapping_add(y),
                    OpCode::Sub => |x, y, _| x.wrapping_sub(y),
                    OpCode::Mul => |x, y, _| x.wrapping_mul(y),
                    OpCode::Shl => |x, y, bits| if y < bits { x << y } else { 0 },
                    OpCode::And => |x, y, _| x & y,
                    OpCode::Or => |x, y, _| x | y,
                    OpCode::Xor => |x, y, _| x ^ y,
                    _ => return None,
                };
                for (o, (&x, &y)) in out.iter_mut().zip(a.iter().zip(b)) {
                    *o = f(x, y, bits) & mask;
                }
            }
        }
    }
    let r = (t + nc + nr + reg.order.len() - 1) * corners;
    (s.seen.get(root)? as usize * corners == r).then_some(&s.words[r..r + corners])
}

/// Endpoints of a constant or one-variable signature. In particular, agreement
/// at zero and at each singleton is insufficient: a joint corner can differ.
#[cfg(feature = "mba")]
fn one_axis(sig: &[u64], vars: usize) -> Option<(u64, Option<usize>, u64)> {
    let bias = sig[0];
    let axis = (0..vars).find(|&j| sig[1 << j] != bias);
    let other = axis.map_or(bias, |j| sig[1 << j]);
    sig.iter()
        .enumerate()
        .all(|(p, &v)| {
            v == if axis.is_some_and(|j| p & (1 << j) != 0) {
                other
            } else {
                bias
            }
        })
        .then_some((bias, axis, other))
}

/// Prove a narrow sum of two scaled low projections before demand-specific
/// rewrites can turn their shared wide operand into two different expressions.
/// Only inspect the immediate scales and slices to admit a probe. The existing
/// bounded lane certificate then checks each varying column of the *joint* sum
/// modulo the consumer width; neither projected operand need be constant.
#[cfg(feature = "mba")]
pub(super) fn projected_pair(cx: &Context, i: u32, left: &mut u64) -> Option<BitVec> {
    let n = cx.node(i);
    if !matches!(n.op, OpCode::Add | OpCode::Sub) || n.width > 64 {
        return None;
    }
    let term = |id| {
        let t = cx.node(id);
        let projection = match t.op {
            OpCode::Mul | OpCode::Shl => t.a,
            OpCode::Extract => id,
            _ => return None,
        };
        let p = cx.node(projection);
        if p.op != OpCode::Extract || p.b != 0 || cx.wid(p.a) > 64 {
            return None;
        }
        let k = match t.op {
            OpCode::Mul => cx.const_val(t.b)?,
            OpCode::Shl => {
                let s = cx.const_val(t.b)?.to_u64()?;
                if s >= u64::from(n.width) {
                    return None;
                }
                BitVec::wrapping_from_u64(cx.width_of(i), 1 << s)
            }
            _ => BitVec::one(cx.width_of(i)),
        };
        Some((projection, k))
    };
    let a = term(n.a)?;
    let mut b = term(n.b)?;
    if a.0 == b.0 {
        return None;
    }
    if n.op == OpCode::Sub {
        b.1 = BitVec::un_unchecked(UnOp::Neg, &b.1);
    }
    super::mba::truncated_constant_within(cx, &[a, b], &BitVec::zero(cx.width_of(i)), left)
}

/// A cheap exact reading for the large-expression sweep. A linear MBA that agrees
/// with `k + c*x` on every corner *is* `k + c*x` for arbitrary word inputs. Only
/// that one-word form (or a constant) is interesting here: no basis search, no
/// lifting through casts, and no dynamic enumeration of the word inputs.
#[cfg(feature = "mba")]
pub(super) fn one_word(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
    left: &mut u64,
) -> Result<Option<u32>, Stop> {
    let w = cx.wid(root);
    if w > 64 || !matches!(cx.node(root).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let s = &mut r.linear_mba;
    s.forced.begin(cx.len());
    for _ in 0..3 {
        // walk::<true> stops at the 161st distinct node. A conflict can only
        // add another walk after the node has been fixed as a common cut.
        if *left < 161 {
            break;
        }
        let charge = || {
            *left -= 1;
            Ok(())
        };
        let reg = match walk::<true>(cx, root, s, charge, false, false) {
            Ok(reg) => reg,
            Err(Walk::Conflict(i)) if i != root => {
                s.forced.insert(i);
                continue;
            }
            Err(_) => break,
        };
        if reg.order.len() < 2 {
            break;
        }
        let rows = 1usize << reg.atoms.len();
        let cost = ((reg.order.len() + reg.atoms.len() + 2) * rows) as u64;
        if cost > *left {
            break;
        }
        *left -= cost;
        let Some(sig) = signature_words(cx, &reg, root, s) else {
            break;
        };
        let Some((bias, axis, other)) = one_axis(sig, reg.atoms.len()) else {
            break;
        };
        let mask = u64::MAX >> (64 - w);
        let atom = axis.map(|j| reg.atoms[j]);
        return r.build(cx, |cx| {
            let k = cx.mk_const_u64(w, bias)?;
            let Some(x) = atom else { return Ok(Some(k)) };
            let coeff = bias.wrapping_sub(other) & mask;
            let out = if coeff == mask {
                cx.c_bin(BinOp::Sub, k, x)?
            } else {
                let c = cx.mk_const_u64(w, coeff)?;
                let term = cx.c_bin(BinOp::Mul, x, c)?;
                cx.c_bin(BinOp::Add, term, k)?
            };
            Ok((out != root).then_some(out))
        });
    }
    Ok(None)
}

#[test]
fn a_shared_extension_checks_each_narrow_node_once() {
    use crate::Width;
    let mut cx = Context::new();
    let mut a = cx.symbol("a", Width::W8).unwrap();
    let mut b = cx.symbol("b", Width::W8).unwrap();
    for _ in 0..96 {
        (a, b) = (b, cx.bin(BinOp::Xor, a, b).unwrap());
    }
    let ext = cx.zext(b, Width::W32).unwrap();
    let mask = cx.symbol("mask", Width::W32).unwrap();
    let masked = cx.bin(BinOp::And, ext, mask).unwrap();
    let root = cx.bin(BinOp::Add, ext, masked).unwrap();
    let mut s = Scratch::default();
    s.forced.begin(cx.len());
    let mut visits = 0;
    let charge = || {
        visits += 1;
        Ok(())
    };
    assert!(walk::<false>(&cx, root.index(), &mut s, charge, false, false).is_ok());
    assert_eq!(visits, 96);

    // Both readings of a shared cast count, even when the arithmetic
    // reading was visited first. The complement needs a carry correction.
    let neg = cx.un(UnOp::Not, b).unwrap();
    let ext = cx.zext(neg, Width::W32).unwrap();
    let masked = cx.bin(BinOp::And, ext, mask).unwrap();
    for (x, y) in [(ext, masked), (masked, ext)] {
        let root = cx.bin(BinOp::Sub, x, y).unwrap();
        s.forced.begin(cx.len());
        assert!(matches!(
            walk::<false>(&cx, root.index(), &mut s, || Ok(()), false, false),
            Err(Walk::Conflict(i)) if i == ext.index()
        ));
    }
}

#[cfg(all(test, feature = "mba"))]
#[test]
fn one_word_keeps_mixed_corners_in_its_proof() {
    let mut cx = Context::new();
    let opts = crate::ParseOptions::width(crate::Width::W8);
    let mut s = Scratch::default();
    for (text, fits) in [
        ("3 * (a & b) + 3 * (a & ~b) + 7", true),
        ("3 * (a & b) + 3 * (a & ~b) + (a & b) + 7", false),
    ] {
        let root = cx.parse(text, &opts).unwrap().index();
        s.forced.begin(cx.len());
        let reg = walk::<true>(&cx, root, &mut s, || Ok(()), false, false)
            .ok()
            .unwrap();
        let row = signature_words(&cx, &reg, root, &mut s).unwrap();
        let answer = one_axis(row, reg.atoms.len());
        assert_eq!(answer.is_some(), fits);
        if let Some((bias, Some(axis), other)) = answer {
            assert_eq!(bias, 7);
            assert_eq!(bias.wrapping_sub(other) & 255, 3);
            assert_eq!(reg.atoms[axis], cx.parse("a", &opts).unwrap().index());
        }
    }
}

/// [`signature`] in `BitVec`s, for any width.
fn signature_wide(cx: &Context, reg: &Region, root: u32) -> Vec<BitVec> {
    let zero = zext_corner(cx, reg);
    let w = cx.width_of(root);
    let t = reg.atoms.len();
    let corners = 1usize << t;
    let mut vals: IdMap<u32, Vec<BitVec>> = IdMap::default();
    for (j, &a) in reg.atoms.iter().enumerate() {
        let v = (0..corners)
            .map(|p| {
                if p >> j & 1 == 1 {
                    BitVec::ones(w)
                } else {
                    BitVec::zero(w)
                }
            })
            .collect();
        vals.insert(a, v);
    }
    for &(comp, base, negate) in &reg.complements {
        let v: Vec<BitVec> = vals
            .get(&base)
            .map(|row| {
                row.iter()
                    .map(|x| {
                        if negate {
                            BitVec::un_unchecked(UnOp::Not, x)
                        } else {
                            *x
                        }
                    })
                    .collect()
            })
            .unwrap_or_default();
        vals.insert(comp, v);
    }
    for &(rot, shl, lshr) in &reg.rot_unions {
        if let (Some(r1), Some(r2)) = (vals.get(&shl), vals.get(&lshr)) {
            let v: Vec<BitVec> = r1
                .iter()
                .zip(r2)
                .map(|(x, y)| BitVec::bin_unchecked(BinOp::Or, x, y))
                .collect();
            vals.insert(rot, v);
        }
    }
    for &(a, l) in &reg.lifts {
        let v = vals.get(&l).cloned().unwrap_or_default();
        vals.insert(a, v);
    }
    for &i in &reg.order {
        let n = cx.node(i);
        let v: Vec<BitVec> = if let Some(c) = cx.const_val(i) {
            let c = if c.is_ones() {
                BitVec::ones(w)
            } else if c.width().bits() > w.bits() {
                c.trunc(w).unwrap_or_else(|_| BitVec::zero(w))
            } else {
                c.zext(w).unwrap_or(c)
            };
            vec![c; corners]
        } else {
            let above = (n.op == OpCode::Zext && vals[&n.a][zero].is_ones()).then(|| {
                crate::facts::known::bv_shl(&BitVec::one(w), u32::from(cx.width_of(n.a).bits()))
            });
            (0..corners)
                .map(|p| {
                    let get = |j: u32| vals[&j][p];
                    match n.op {
                        OpCode::Sext | OpCode::Extract => get(n.a),
                        OpCode::Zext => match &above {
                            Some(k) => BitVec::bin_unchecked(BinOp::Add, &get(n.a), k),
                            None => get(n.a),
                        },
                        OpCode::Not => BitVec::un_unchecked(UnOp::Not, &get(n.a)),
                        OpCode::Neg => BitVec::un_unchecked(UnOp::Neg, &get(n.a)),
                        op => {
                            let b = op.as_bin().unwrap_or(BinOp::Add);
                            BitVec::bin_unchecked(b, &get(n.a), &get(n.b))
                        }
                    }
                })
                .collect()
        };
        vals.insert(i, v);
    }
    vals.remove(&root).unwrap_or_default()
}

/// The conjunction coefficients `d_S` from the signature: `−E(p) = Σ_{S ⊆ p} d_S`.
fn mobius(sig: &[BitVec]) -> Vec<BitVec> {
    let mut d: Vec<BitVec> = sig
        .iter()
        .map(|v| BitVec::un_unchecked(UnOp::Neg, v))
        .collect();
    let n = d.len();
    let mut bit = 1;
    while bit < n {
        for p in 0..n {
            if p & bit != 0 {
                d[p] = BitVec::bin_unchecked(BinOp::Sub, &d[p], &d[p ^ bit]);
            }
        }
        bit <<= 1;
    }
    d
}

/// The candidate forms, cheapest first by an estimate of new nodes.
enum Candidate {
    /// `konst + Σ k·atom` (atoms by position).
    Affine(BitVec, Vec<(usize, BitVec)>),
    /// `u0 + Σ (u0 − uk)·gk` over the `1..=3` active atoms in canonical order.
    Indicators(Vec<u32>, BitVec, Vec<(BitVec, u8)>),
    /// CoBRA change-of-basis decomposition `konst + Σ k·B` over compact Boolean basis ops.
    Cobra(BitVec, Vec<(crate::cobra::BasisOp, BitVec)>),
    /// `konst + Σ k·AND_S`: per nonempty atom set (a bit mask over positions), its coefficient.
    Conjunctions(BitVec, Vec<(usize, BitVec)>),
}

/// Reconstructs the corner table of `d` over the `1..=3` active atoms in `atoms` (which is
/// already in canonical order) and appends all [`Candidate::Indicators`] decompositions.
fn push_indicator_candidates(atoms: &[u32], d: &[BitVec], cands: &mut Vec<(u32, Candidate)>) {
    let t = atoms.len();
    let active_idx: Vec<usize> = (0..t)
        .filter(|&j| (1..d.len()).any(|s| (s >> j) & 1 == 1 && !d[s].is_zero()))
        .collect();
    if active_idx.is_empty() || active_idx.len() > 3 {
        return;
    }
    let k = active_idx.len();
    let ind_atoms: Vec<u32> = active_idx.iter().map(|&j| atoms[j]).collect();
    let mut act_sig = Vec::with_capacity(1 << k);
    for corner in 0..(1usize << k) {
        let mut p = 0usize;
        for (bit, &j) in active_idx.iter().enumerate() {
            if (corner >> bit) & 1 == 1 {
                p |= 1 << j;
            }
        }
        let mut sum = d[0];
        let mut sub = p;
        while sub != 0 {
            sum = BitVec::bin_unchecked(BinOp::Add, &sum, &d[sub]);
            sub = (sub - 1) & p;
        }
        act_sig.push(BitVec::un_unchecked(UnOp::Neg, &sum));
    }
    let mut distinct: Vec<BitVec> = Vec::new();
    for v in &act_sig {
        if !distinct.contains(v) {
            distinct.push(*v);
        }
    }
    for &u0 in &distinct {
        let mut ind: Vec<(BitVec, u8)> = Vec::new();
        let mut funcs = 0u32;
        let mut placeholder: Vec<(u32, BitVec)> = Vec::new();
        for &uk in distinct.iter().filter(|&&u| u != u0) {
            let mut tt = 0u8;
            for i in 0..8usize {
                if act_sig[i & ((1 << k) - 1)] == uk {
                    tt |= 1 << i;
                }
            }
            funcs += bitwise::min_forms().forms[tt as usize]
                .0
                .iter()
                .filter(|tok| !matches!(tok, bitwise::T::Var(_)))
                .count() as u32;
            let coeff = BitVec::bin_unchecked(BinOp::Sub, &u0, &uk);
            placeholder.push((u32::MAX - placeholder.len() as u32, coeff));
            ind.push((coeff, tt));
        }
        let est = funcs + linear::estimate(&linear::Form::of(u0, &placeholder));
        cands.push((est, Candidate::Indicators(ind_atoms.clone(), u0, ind)));
    }
}

/// A basis function over the region's atoms, as the pass's nodes (see `BasisOp::lower`).
fn emit_basis_op(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    op: &crate::cobra::BasisOp,
    atoms: &[u32],
) -> Result<u32, Stop> {
    op.lower(&mut Gates { r, cx, atoms })
}

/// The engine's nodes as the gates of a basis function.
struct Gates<'g, 'r, 'i> {
    r: &'g mut Runner<'r, 'i>,
    cx: &'g mut Context,
    atoms: &'g [u32],
}

impl crate::cobra::Gates for Gates<'_, '_, '_> {
    type Err = Stop;
    fn input(&mut self, i: usize) -> Result<u32, Stop> {
        Ok(self.atoms[i])
    }
    fn table(&mut self, tt8: u8, args: [u32; 3]) -> Result<u32, Stop> {
        bitwise::emit(self.r, self.cx, tt8, &args)
    }
    fn and(&mut self, a: u32, b: u32) -> Result<u32, Stop> {
        self.r.build(self.cx, |cx| cx.c_bin(BinOp::And, a, b))
    }
    fn or(&mut self, a: u32, b: u32) -> Result<u32, Stop> {
        self.r.build(self.cx, |cx| cx.c_bin(BinOp::Or, a, b))
    }
    fn not(&mut self, a: u32) -> Result<u32, Stop> {
        self.r.build(self.cx, |cx| cx.c_un(UnOp::Not, a))
    }
    fn ones(&mut self) -> Result<u32, Stop> {
        let ones = BitVec::ones(self.cx.width_of(self.atoms[0]));
        self.r.build(self.cx, |cx| cx.mk_const(&ones))
    }
}

fn count<'x>(r: &'x mut Runner<'_, '_>) -> &'x mut crate::engine::PassCounts {
    r.stats.passes.entry("linear_mba").or_default()
}

/// The linear-MBA pass at `n`.
///
/// An interior link of an additive chain whose user is itself a fitting linear-MBA region is
/// left to that user: the whole sum is solved once instead of at every partial prefix. The
/// user's solve can still decline (the lifted atoms are too many, the form is no smaller),
/// and the walk does not come back to the link: the user then solves the links it held back
/// (see [`held_back`]).
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    if let Some(p) = defers(r, cx, n)? {
        r.linear_mba.deferred.insert(n, p);
        return Ok(Step::Normal(Fin::PROVISIONAL));
    }
    r.linear_mba.deferred.remove(&n);
    match solve(r, cx, n, true, None)?.0 {
        Step::Normal(fin) => held_back(r, cx, n, fin),
        step => Ok(step),
    }
}

/// The user in the chain that the link `n` leaves its solve to, if any (see [`step`]).
fn defers(r: &mut Runner<'_, '_>, cx: &Context, n: u32) -> Result<Option<u32>, Stop> {
    let node = cx.node(n);
    if !matches!(node.op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let Some(&p) = r.chain_parent.get(&n) else {
        return Ok(None);
    };
    if !matches!(cx.node(p).op, OpCode::Add | OpCode::Sub | OpCode::Neg)
        || !interior(cx, p, Mode::Linear)
    {
        return Ok(None);
    }
    let cached = match r.linear_mba.defer_fit.get(&p) {
        Some(&c) => c,
        None => {
            let computed = region(r, cx, p)?
                .map(|pr| pr.mixed && !pr.bounds.is_empty() && pr.bounds.len() <= MAX_ATOMS);
            r.linear_mba.defer_fit.insert(p, computed);
            computed
        }
    };
    Ok(match cached {
        Some(fit) => fit.then_some(p),
        // When the parent overflows `MAX_ATOMS`, still defer mixed chain links up to the top of
        // the chain so `solve_split_orthogonal` can solve the whole sum once instead of every
        // 7/8-atom interior prefix paying `2^t` signature work (if the top declines, `held_back`
        // solves deferred links under the bounded `HELD_BACK_SHARE` budget).
        None => (r.linear_mba.deferred.contains_key(&node.a)
            || r.linear_mba.deferred.contains_key(&node.b)
            || is_bitwise(cx.node(node.a).op)
            || is_bitwise(cx.node(node.b).op))
        .then_some(p),
    })
}

/// Once `n`'s own solve declined (with `fin`): the links of its chain that left their solve to
/// it, each solved alone, down the chain (a link that declines in turn hands on to those that
/// left theirs to it). The first that is rewritten is rebuilt into `n`, as the walk would have
/// rebuilt `n` over it, and `n` is rewritten to that where it makes the DAG smaller (a link on
/// the way that something else reads stays for that reader).
fn held_back(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32, mut fin: Fin) -> Result<Step, Stop> {
    let before = cx.len() as u32;
    // Bound the total signature/decomposition work one declined chain's deferred links may spend,
    // so an irreducible wide sum does not spend O(L^2 * 2^t) pass work on every prefix link.
    // Expensive links are skipped while still descending into smaller sub-chains below them.
    let mut hb_left = (r.meter.limit.pass_work / HELD_BACK_SHARE).max(HELD_BACK_MIN);
    // The links solved, each with the index of its user here (`n` has none).
    let mut links: Vec<(u32, usize)> = vec![(n, usize::MAX)];
    let mut at = 0;
    while at < links.len() {
        let u = links[at].0;
        let node = cx.node(u);
        let kids = [node.a, node.b, node.c];
        for &c in &kids[..node.op.arity()] {
            // (Removed once solved: an operand read twice is solved once.)
            if r.linear_mba.deferred.get(&c) != Some(&u) {
                continue;
            }
            r.linear_mba.deferred.remove(&c);
            let spent_before = r.meter.spent.pass_work;
            let step = solve(r, cx, c, true, Some(hb_left))?.0;
            hb_left = hb_left.saturating_sub(r.meter.spent.pass_work - spent_before);
            match step {
                Step::Normal(f) => {
                    fin = fin.and(f);
                    links.push((c, at));
                }
                Step::To(e, _) => {
                    // `c` is `e`: so is every user up the chain, rebuilt over it.
                    let (mut old, mut new, mut i) = (c, e, at);
                    loop {
                        let (v, up) = links[i];
                        let node = cx.node(v);
                        let mut kids = [node.a, node.b, node.c];
                        for k in kids.iter_mut().take(node.op.arity()) {
                            if *k == old {
                                *k = new;
                            }
                        }
                        new = r.build(cx, |cx| cx.rebuild(v, kids))?;
                        if up == usize::MAX {
                            break;
                        }
                        (old, i) = (v, up);
                    }
                    if new == n {
                        super::discard(r, cx, before);
                        return Ok(Step::Normal(fin));
                    }
                    // What `new` reads that was there before: where the count of its nodes
                    // stops.
                    let mut stops = Vec::new();
                    let mut seen: IdMap<u32, ()> = IdMap::default();
                    let mut todo = vec![new];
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
                    let tree = |i: u32| cx.meta[i as usize].tree;
                    let tie = tree(n) != u32::MAX && tree(new) < tree(n);
                    let kind = PassKind::LinearMba;
                    return Ok(
                        match finish_with(r, cx, kind, n, new, before, &stops, Fin::FINAL, tie)? {
                            Step::Normal(f) => Step::Normal(fin.and(f)),
                            step => step,
                        },
                    );
                }
            }
        }
        at += 1;
    }
    Ok(Step::Normal(fin))
}

/// The cheapest form of the linear MBA at `n`, built whatever it costs and committed nowhere:
/// for a caller that measures the result itself. `None` when `n` is no mixed fragment.
#[cfg(feature = "prove")]
pub(super) fn normal(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<u32>, Stop> {
    Ok(solve(r, cx, n, false, None)?.1)
}

/// Whether `a` and `b` are equal for every value of the symbols because their difference is a
/// linear MBA whose signature is zero: at every corner of its atoms it is 0, so every
/// coefficient of its form is, whatever the atoms are. `false` decides nothing (the
/// difference is no mixed fragment, has too many atoms, or is not zero at some corner, which
/// atoms that depend on each other may never reach).
///
/// The two sides of such an equality are often each as small as they get (`s + t` and
/// `s | t` for disjoint `s` and `t`), so that neither is rewritten into the other and only
/// their difference shows that they are the same function.
pub(super) fn equal(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
) -> Result<bool, Stop> {
    equal_within(r, cx, a, b, MAX_ATOMS)
}

/// Like [`equal`], but only evaluates signatures up to `max_atoms` atoms (e.g., for cheap
/// speculative equivalence checks during the opaque-constant sweep).
#[cfg(feature = "mba")]
pub(super) fn equal_bounded(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    max_atoms: usize,
) -> Result<bool, Stop> {
    equal_within(r, cx, a, b, max_atoms)
}

fn equal_within(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    max_atoms: usize,
) -> Result<bool, Stop> {
    // What this builds (the difference, the atoms lifted to its width) is of this test
    // only: retired whatever the answer, so that it never counts as a use of the operands.
    let before = cx.len() as u32;
    let zero = difference_is_zero(r, cx, a, b, max_atoms);
    super::discard(r, cx, before);
    zero
}

/// Exact upper bound on which bits of `i` (`w <= 64`) can ever be 1 (0 bits are known zero).
fn atom_may_one(cx: &Context, i: u32, depth: u8) -> u64 {
    let n = cx.node(i);
    let w = n.width;
    if w == 0 || w > 64 {
        return u64::MAX;
    }
    let mask = u64::MAX >> (64 - w);
    if depth == 0 {
        return mask;
    }
    match n.op {
        OpCode::Const => cx.const_val(i).and_then(|v| v.to_u64()).unwrap_or(mask) & mask,
        OpCode::Shl => match cx.const_val(n.b).and_then(|v| v.to_u64()) {
            Some(s) if s >= u64::from(w) => 0,
            Some(s) => (atom_may_one(cx, n.a, depth - 1) << s) & mask,
            None => mask,
        },
        OpCode::LShr => match cx.const_val(n.b).and_then(|v| v.to_u64()) {
            Some(s) if s >= u64::from(w) => 0,
            Some(s) => atom_may_one(cx, n.a, depth - 1) >> s,
            None => mask,
        },
        OpCode::And => atom_may_one(cx, n.a, depth - 1) & atom_may_one(cx, n.b, depth - 1) & mask,
        OpCode::Or | OpCode::Xor => {
            (atom_may_one(cx, n.a, depth - 1) | atom_may_one(cx, n.b, depth - 1)) & mask
        }
        OpCode::Zext => atom_may_one(cx, n.a, depth - 1) & mask,
        OpCode::Extract if cx.wid(n.a) <= 64 => (atom_may_one(cx, n.a, depth - 1) >> n.b) & mask,
        OpCode::Select => {
            (atom_may_one(cx, n.b, depth - 1) | atom_may_one(cx, n.c, depth - 1)) & mask
        }
        OpCode::Add => {
            let ma = atom_may_one(cx, n.a, depth - 1);
            let mb = atom_may_one(cx, n.b, depth - 1);
            if (ma & mb & mask) == 0 {
                (ma | mb) & mask
            } else if let Some(c) = cx.const_val(n.a).and_then(|v| v.to_u64())
                && mb.is_power_of_two()
            {
                (c | c.wrapping_add(mb)) & mask
            } else if let Some(c) = cx.const_val(n.b).and_then(|v| v.to_u64())
                && ma.is_power_of_two()
            {
                (c | c.wrapping_add(ma)) & mask
            } else {
                mask
            }
        }
        OpCode::Sub => {
            if let Some(c) = cx.const_val(n.a).and_then(|v| v.to_u64()) {
                let mb = atom_may_one(cx, n.b, depth - 1);
                if (mb & !c & mask) == 0 {
                    c & mask
                } else if mb.is_power_of_two() {
                    (c | c.wrapping_sub(mb)) & mask
                } else {
                    mask
                }
            } else if let Some(c) = cx.const_val(n.b).and_then(|v| v.to_u64()) {
                let ma = atom_may_one(cx, n.a, depth - 1);
                if ma.is_power_of_two() {
                    (c.wrapping_neg() | ma.wrapping_sub(c)) & mask
                } else {
                    mask
                }
            } else {
                mask
            }
        }
        OpCode::Mul => {
            let (x, k) = match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => (n.a, k.to_u64()),
                (Some(k), None) => (n.b, k.to_u64()),
                _ => return mask,
            };
            let Some(k) = k else { return mask };
            if k == 0 {
                return 0;
            }
            let mx = atom_may_one(cx, x, depth - 1);
            if mx == 0 {
                return 0;
            }
            let tz = k.trailing_zeros() + mx.trailing_zeros();
            if tz >= u32::from(w) {
                0
            } else {
                (mask << tz) & mask
            }
        }
        _ => mask,
    }
}

/// Drop conjunction terms `d[S] * AND_S` that vanish identically because the atoms in `S` have
/// disjoint `may_one` masks (`AND_S == 0`) or trailing zeros annihilating `d[S]` (`d[S] << tz == 0`),
/// and transfer a purely linear atom `x` scaled by `k` into an existing shifted atom `y = x << s`
/// whenever `k` has at least `s` trailing zeros (`k * x == (k >> s) * (x << s)` mod `2^w`).
/// Returns whether any coefficient changed.
fn transfer_shifted_linear_atoms(cx: &Context, atoms: &[u32], d: &mut [BitVec]) -> bool {
    let t = atoms.len();
    if t == 0 {
        return false;
    }
    let w = cx.width_of(atoms[0]);
    let wb = u64::from(w.bits());
    let mut moved = false;

    // 1. Precompute sound `may_one` bitmasks (for `w <= 64`) and zero out any conjunction
    //    `AND_S` that is identically 0 or whose trailing zeros annihilate `d[S]`.
    let mut may_one = [u64::MAX; MAX_ATOMS];
    let use_masks = w.bits() <= 64;
    if use_masks {
        let full = u64::MAX >> (64 - w.bits());
        let mut any_restricted = false;
        for (j, &a) in atoms.iter().enumerate().take(MAX_ATOMS) {
            let m = atom_may_one(cx, a, 6);
            may_one[j] = m;
            any_restricted |= m != full;
        }
        if any_restricted {
            for (s, coeff) in d.iter_mut().enumerate().skip(1) {
                if coeff.is_zero() {
                    continue;
                }
                let mut cm = full;
                for (j, &mj) in may_one.iter().enumerate().take(t) {
                    if (s >> j) & 1 != 0 {
                        cm &= mj;
                    }
                }
                if cm == 0 {
                    *coeff = BitVec::zero(w);
                    moved = true;
                    continue;
                }
                let tz = cm.trailing_zeros();
                if tz > 0
                    && (u64::from(tz) >= wb
                        || BitVec::bin_unchecked(
                            BinOp::Shl,
                            coeff,
                            &BitVec::wrapping_from_u64(w, u64::from(tz)),
                        )
                        .is_zero())
                {
                    *coeff = BitVec::zero(w);
                    moved = true;
                }
            }
        }
    }

    // 2. Transfer purely linear `k * x` into an existing `y = x << s` atom when `2^s | k`.
    for i in 0..t {
        let bit_i = 1usize << i;
        if d[bit_i].is_zero() {
            continue;
        }
        // Only transfer when atom `i` has zero coefficients on all conjunctions of size >= 2.
        if (0..d.len()).any(|s| s != bit_i && (s & bit_i) != 0 && !d[s].is_zero()) {
            continue;
        }
        let x = atoms[i];
        let k = d[bit_i];
        for (j, &y) in atoms.iter().enumerate() {
            if j == i {
                continue;
            }
            let ny = cx.node(y);
            if ny.op != OpCode::Shl || ny.a != x {
                continue;
            }
            let Some(shift) = cx.const_val(ny.b).and_then(|v| v.to_u64()) else {
                continue;
            };
            if shift == 0 || shift >= wb {
                continue;
            }
            let sh = BitVec::wrapping_from_u64(w, shift);
            let q = BitVec::bin_unchecked(BinOp::LShr, &k, &sh);
            let back = BitVec::bin_unchecked(BinOp::Shl, &q, &sh);
            if back == k {
                let bit_j = 1usize << j;
                d[bit_j] = BitVec::bin_unchecked(BinOp::Add, &d[bit_j], &q);
                d[bit_i] = BitVec::zero(w);
                if BitVec::bin_unchecked(BinOp::Shl, &d[bit_j], &sh).is_zero() {
                    d[bit_j] = BitVec::zero(w);
                }
                moved = true;
                break;
            }
        }
    }

    // 3. Exploit exact modulo-`2^w` affine dependencies among `atoms` (`w <= 64`):
    //    (a) eliminate purely linear atoms whose scaled affine form is proportional to an
    //        already-active atom (`Q * atom_i == q * atom_j + c0`), and
    //    (b) shift degree-0/degree-1 coefficients along pairwise affine syzygies
    //        (`atom_{j1} ± atom_{j2} + b == 0`, e.g. `2*(A & B) + 208` with `A + B == -209` ->
    //        `~(A ^ B)`, or `(A & B) - 2*A + (c1 - c2 - 1)` with `A - B == c1 - c2` -> `~(A | B)`).
    if use_masks && t >= 2 {
        moved |= reduce_affine_atom_relations(cx, atoms, d, w);
    }
    moved
}

fn score_mobius_words(dw: &[u64], t: usize, mask: u64) -> (u8, usize, usize, u8, usize) {
    let mut active_idx = [0usize; MAX_ATOMS];
    let mut k = 0usize;
    for j in 0..t {
        if (1..dw.len()).any(|s| (s >> j) & 1 == 1 && (dw[s] & mask) != 0) {
            active_idx[k] = j;
            k += 1;
        }
    }
    let corners = 1usize << k;
    let mut sig = [0u64; 1 << MAX_ATOMS];
    let mut pure_bool = true;
    let mut has_zero_or_ones = false;
    let mut distinct = [0u64; 1 << MAX_ATOMS];
    let mut n_distinct = 0usize;
    for (corner, slot) in sig.iter_mut().enumerate().take(corners) {
        let mut p = 0usize;
        for (bit, &j) in active_idx.iter().enumerate().take(k) {
            if (corner >> bit) & 1 == 1 {
                p |= 1 << j;
            }
        }
        let mut sum = dw[0];
        let mut sub = p;
        while sub != 0 {
            sum = sum.wrapping_add(dw[sub]);
            sub = (sub - 1) & p;
        }
        let v = sum.wrapping_neg() & mask;
        *slot = v;
        if v != 0 && v != mask {
            pure_bool = false;
        } else {
            has_zero_or_ones = true;
        }
        if !distinct[..n_distinct].contains(&v) {
            distinct[n_distinct] = v;
            n_distinct += 1;
        }
    }
    let nonzero_d = dw.iter().filter(|&&v| (v & mask) != 0).count();
    (
        u8::from(!pure_bool),
        k,
        n_distinct,
        u8::from(!has_zero_or_ones),
        nonzero_d,
    )
}

fn reduce_affine_atom_relations(
    cx: &Context,
    atoms: &[u32],
    d: &mut [BitVec],
    w: crate::Width,
) -> bool {
    let t = atoms.len();
    let wb = w.bits();
    let mask = u64::MAX >> (64 - wb);
    let forms: Vec<Option<AffineForm>> = atoms.iter().map(|&a| flatten_affine(cx, a, wb)).collect();
    if forms.iter().filter(|f| f.is_some()).count() < 2 {
        return false;
    }
    let mut dw: Vec<u64> = d.iter().map(|v| v.to_u64().unwrap_or(0) & mask).collect();
    let mut changed = false;

    // 3(a): Eliminate linear-only atoms whose scaled homogeneous part is a multiple of another
    //       active atom's homogeneous part (`Q * atom_i == q * atom_j + c0`).
    for i in 0..t {
        let bit_i = 1usize << i;
        let qi = dw[bit_i] & mask;
        if qi == 0 || (0..dw.len()).any(|s| s != bit_i && (s & bit_i) != 0 && dw[s] != 0) {
            continue;
        }
        let Some((pi, bi)) = &forms[i] else { continue };
        if pi.is_empty() {
            continue;
        }
        let mut target: Vec<((u32, u64), u64)> = pi
            .iter()
            .filter_map(|&(key, c)| {
                let tc = qi.wrapping_mul(c) & mask;
                (tc != 0).then_some((key, tc))
            })
            .collect();
        target.sort_unstable_by_key(|&(key, _)| key);
        if target.is_empty() {
            let c0 = qi.wrapping_mul(*bi) & mask;
            dw[0] = dw[0].wrapping_sub(c0) & mask;
            dw[bit_i] = 0;
            changed = true;
            continue;
        }
        for j in 0..t {
            if j == i || !(1..dw.len()).any(|s| (s >> j) & 1 == 1 && dw[s] != 0) {
                continue;
            }
            let Some((pj, bj)) = &forms[j] else { continue };
            if pj.len() != target.len() {
                continue;
            }
            let Some((&(_, c_piv), &(_, t_piv))) = pj
                .iter()
                .zip(&target)
                .min_by_key(|&(&(_, ca), _)| ca.trailing_zeros())
            else {
                continue;
            };
            let Some(q) = crate::value::narrow::solve_mul_mod_u64(c_piv, t_piv, wb) else {
                continue;
            };
            if pj
                .iter()
                .zip(&target)
                .all(|(&(ka, ca), &(kb, tb))| ka == kb && (q.wrapping_mul(ca) & mask) == tb)
            {
                let c0 = qi.wrapping_mul(*bi).wrapping_sub(q.wrapping_mul(*bj)) & mask;
                dw[0] = dw[0].wrapping_sub(c0) & mask;
                dw[1 << j] = dw[1 << j].wrapping_add(q) & mask;
                dw[bit_i] = 0;
                changed = true;
                break;
            }
        }
    }

    // 3(a'): Also try the combined sum of all remaining linear-only atoms `Σ_{i ∈ S} Q_i * atom_i`,
    //        handling split sums such as `-32 * a + (-32) * b` beside `((a + b) << 4) + c`.
    let lin_only: Vec<usize> = (0..t)
        .filter(|&i| {
            let bit_i = 1usize << i;
            dw[bit_i] != 0
                && forms[i].as_ref().is_some_and(|(p, _)| !p.is_empty())
                && !(0..dw.len()).any(|s| s != bit_i && (s & bit_i) != 0 && dw[s] != 0)
        })
        .collect();
    if lin_only.len() >= 2 {
        let mut combined: Vec<((u32, u64), u64)> = Vec::new();
        let mut bias_all = 0u64;
        for &i in &lin_only {
            let qi = dw[1 << i] & mask;
            let (pi, bi) = forms[i].as_ref().unwrap();
            bias_all = bias_all.wrapping_add(qi.wrapping_mul(*bi)) & mask;
            for &(key, c) in pi {
                let tc = qi.wrapping_mul(c) & mask;
                if tc != 0 {
                    combined.push((key, tc));
                }
            }
        }
        combined.sort_unstable_by_key(|&(key, _)| key);
        combined.dedup_by(|next, prev| {
            if next.0 != prev.0 {
                return false;
            }
            prev.1 = prev.1.wrapping_add(next.1) & mask;
            true
        });
        combined.retain(|(_, c)| *c & mask != 0);
        if combined.is_empty() {
            dw[0] = dw[0].wrapping_sub(bias_all) & mask;
            for &i in &lin_only {
                dw[1 << i] = 0;
            }
            changed = true;
        } else {
            for j in 0..t {
                if lin_only.contains(&j) || !(1..dw.len()).any(|s| (s >> j) & 1 == 1 && dw[s] != 0)
                {
                    continue;
                }
                let Some((pj, bj)) = &forms[j] else { continue };
                if pj.len() != combined.len() {
                    continue;
                }
                let Some((&(_, c_piv), &(_, t_piv))) = pj
                    .iter()
                    .zip(&combined)
                    .min_by_key(|&(&(_, ca), _)| ca.trailing_zeros())
                else {
                    continue;
                };
                let Some(q) = crate::value::narrow::solve_mul_mod_u64(c_piv, t_piv, wb) else {
                    continue;
                };
                if pj
                    .iter()
                    .zip(&combined)
                    .all(|(&(ka, ca), &(kb, tb))| ka == kb && (q.wrapping_mul(ca) & mask) == tb)
                {
                    let c0 = bias_all.wrapping_sub(q.wrapping_mul(*bj)) & mask;
                    dw[0] = dw[0].wrapping_sub(c0) & mask;
                    dw[1 << j] = dw[1 << j].wrapping_add(q) & mask;
                    for &i in &lin_only {
                        dw[1 << i] = 0;
                    }
                    changed = true;
                    break;
                }
            }
        }
    }

    // 3(b): Shift along pairwise affine syzygies (`atom_{j1} ± atom_{j2} + b == 0` or constant
    //       atom `atom_{j1} - M == 0`) when doing so strictly simplifies the active signature.
    if (0..dw.len()).any(|s| (s as u32).count_ones() >= 2 && dw[s] != 0) {
        type AtomSyzygy = (usize, Option<(usize, bool)>, u64);
        let mut syzygies: Vec<AtomSyzygy> = Vec::new();
        for j1 in 0..t {
            if !(1..dw.len()).any(|s| (s >> j1) & 1 == 1 && dw[s] != 0) {
                continue;
            }
            if let Some(cv) = cx.const_val(atoms[j1]).and_then(|v| v.to_u64()) {
                syzygies.push((j1, None, cv.wrapping_neg() & mask));
                continue;
            }
            let Some((p1, b1)) = &forms[j1] else { continue };
            if p1.is_empty() {
                continue;
            }
            for (j2, form2) in forms.iter().enumerate().take(t).skip(j1 + 1) {
                if !(1..dw.len()).any(|s| (s >> j2) & 1 == 1 && dw[s] != 0) {
                    continue;
                }
                let Some((p2, b2)) = form2 else { continue };
                if p1.len() != p2.len() {
                    continue;
                }
                if p1 == p2 {
                    // `atom_{j1} - atom_{j2} + (b2 - b1) == 0` (`plus = false`).
                    syzygies.push((j1, Some((j2, false)), b2.wrapping_sub(*b1) & mask));
                } else if p1
                    .iter()
                    .zip(p2)
                    .all(|(&(ka, ca), &(kb, cb))| ka == kb && (ca.wrapping_add(cb) & mask) == 0)
                {
                    // `atom_{j1} + atom_{j2} - (b1 + b2) == 0` (`plus = true`).
                    syzygies.push((
                        j1,
                        Some((j2, true)),
                        b1.wrapping_add(*b2).wrapping_neg() & mask,
                    ));
                }
            }
        }
        for (j1, j2_opt, b) in syzygies {
            let d1 = dw[1 << j1];
            let konst = dw[0].wrapping_neg() & mask;
            let mut lambdas = Vec::with_capacity(8);
            let mut push_lam = |lam: u64| {
                let l = lam & mask;
                if l != 0 && !lambdas.contains(&l) {
                    lambdas.push(l);
                }
            };
            push_lam(d1.wrapping_neg());
            if let Some((j2, plus)) = j2_opt {
                let d2 = dw[1 << j2];
                push_lam(if plus { d2.wrapping_neg() } else { d2 });
                let dp = dw[(1 << j1) | (1 << j2)];
                if dp != 0 {
                    push_lam(dp.wrapping_neg().wrapping_sub(d1));
                    if dp & 1 == 0 {
                        let h0 = dp >> 1;
                        let h1 = h0 | (1u64 << (wb - 1));
                        push_lam(h0.wrapping_neg().wrapping_sub(d1));
                        push_lam(h1.wrapping_neg().wrapping_sub(d1));
                    }
                }
            }
            if let Some(l0) = crate::value::narrow::solve_mul_mod_u64(b, konst.wrapping_neg(), wb) {
                push_lam(l0);
            }
            if let Some(l1) =
                crate::value::narrow::solve_mul_mod_u64(b, mask.wrapping_sub(konst), wb)
            {
                push_lam(l1);
            }
            let mut best_score = score_mobius_words(&dw, t, mask);
            let mut best_lam = None;
            let mut trial = dw.clone();
            for lam in lambdas {
                trial.copy_from_slice(&dw);
                trial[0] = trial[0].wrapping_sub(lam.wrapping_mul(b)) & mask;
                trial[1 << j1] = trial[1 << j1].wrapping_add(lam) & mask;
                if let Some((j2, plus)) = j2_opt {
                    trial[1 << j2] = if plus {
                        trial[1 << j2].wrapping_add(lam) & mask
                    } else {
                        trial[1 << j2].wrapping_sub(lam) & mask
                    };
                }
                let sc = score_mobius_words(&trial, t, mask);
                if sc < best_score {
                    best_score = sc;
                    best_lam = Some(lam);
                }
            }
            if let Some(lam) = best_lam {
                dw[0] = dw[0].wrapping_sub(lam.wrapping_mul(b)) & mask;
                dw[1 << j1] = dw[1 << j1].wrapping_add(lam) & mask;
                if let Some((j2, plus)) = j2_opt {
                    dw[1 << j2] = if plus {
                        dw[1 << j2].wrapping_add(lam) & mask
                    } else {
                        dw[1 << j2].wrapping_sub(lam) & mask
                    };
                }
                changed = true;
            }
        }
    }

    if changed {
        for (slot, &val) in d.iter_mut().zip(&dw) {
            *slot = BitVec::wrapping_from_u64(w, val);
        }
    }
    changed
}

/// When `n = a - b` exceeds `max_atoms` because orthogonal linear terms are mixed with a
/// smaller bitwise-mixed sub-sum (`M + P`), check whether `M` collapses to an affine form
/// `c0 + Σ c_j * atom_j` over `<= max_atoms` atoms such that `c0 + Σ c_j * atom_j + P == 0`.
fn difference_is_zero_split(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    max_atoms: usize,
) -> Result<bool, Stop> {
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(false);
    }
    let Some((bias, terms)) = flatten_top_linear(cx, n) else {
        return Ok(false);
    };
    let mut mixed: Vec<(u32, BitVec)> = Vec::new();
    let mut plain: Vec<(u32, BitVec)> = Vec::new();
    for (t, k) in terms {
        let tn = cx.node(t);
        let is_bw_term = match tn.op {
            OpCode::And | OpCode::Or | OpCode::Xor => interior(cx, t, Mode::Bitwise),
            OpCode::Not => is_bitwise(cx.node(tn.a).op) && interior(cx, tn.a, Mode::Bitwise),
            OpCode::Zext | OpCode::Sext => interior(cx, tn.a, Mode::Bitwise),
            _ => false,
        };
        if is_bw_term {
            mixed.push((t, k));
        } else {
            plain.push((t, k));
        }
    }
    if mixed.is_empty() || plain.is_empty() {
        return Ok(false);
    }
    let w = cx.width_of(n);
    let m_only = linear::emit(r, cx, &linear::Form::of(BitVec::zero(w), &mixed))?;
    let Some(reg) = region_ext(r, cx, m_only, true, false)? else {
        return Ok(false);
    };
    if !reg.mixed
        || reg.bounds.is_empty()
        || !reg.lifts.is_empty()
        || reg.atoms.len() > max_atoms.min(MAX_ATOMS)
    {
        return Ok(false);
    }
    let atom_affines: Vec<Option<AffineForm>> = if w.bits() <= 64 {
        reg.atoms
            .iter()
            .map(|&a| flatten_affine(cx, a, w.bits()))
            .collect()
    } else {
        Vec::new()
    };
    let mask = if w.bits() <= 64 {
        u64::MAX >> (64 - w.bits())
    } else {
        0
    };
    let is_coupled = |a: u32| -> bool {
        if reg.atoms.contains(&a)
            || reg.bounds.contains(&a)
            || reg.complements.iter().any(|&(c, _, _)| c == a)
            || reg.rot_unions.iter().any(|&(rot, _, _)| rot == a)
        {
            return true;
        }
        if w.bits() <= 64
            && let Some((pa, ba)) = flatten_affine(cx, a, w.bits())
            && !pa.is_empty()
        {
            for af in atom_affines.iter().flatten() {
                if af.0.len() != pa.len() {
                    continue;
                }
                let same = af.1 == ba && af.0 == pa;
                let comp =
                    af.1.wrapping_add(ba) & mask == mask
                        && af.0.iter().zip(&pa).all(|(&(ta, ca), &(tb, cb))| {
                            ta == tb && ca.wrapping_add(cb) & mask == 0
                        });
                if same || comp {
                    return true;
                }
            }
        }
        false
    };
    let mut coupled: Vec<(u32, BitVec)> = Vec::new();
    let mut ortho: Vec<(u32, BitVec)> = Vec::new();
    for (a, k) in plain {
        if is_coupled(a) {
            coupled.push((a, k));
        } else {
            ortho.push((a, k));
        }
    }
    if ortho.is_empty() {
        return Ok(false);
    }
    mixed.extend(coupled);
    let m_full = linear::emit(r, cx, &linear::Form::of(bias, &mixed))?;
    let Some(reg) = region_ext(r, cx, m_full, true, false)? else {
        return Ok(false);
    };
    let t = reg.atoms.len();
    if !reg.mixed || reg.bounds.is_empty() || !reg.lifts.is_empty() || t > max_atoms.min(MAX_ATOMS)
    {
        return Ok(false);
    }
    let sig_work = (reg.order.len() << t) as u64;
    if max_atoms < MAX_ATOMS && sig_work > 16384 {
        return Ok(false);
    }
    r.meter.charge(Counter::PassWork, sig_work)?;
    let sig = signature(cx, &reg, m_full, &mut r.linear_mba);
    let mut d = mobius(&sig);
    transfer_shifted_linear_atoms(cx, &reg.atoms, &mut d);
    if (0..d.len()).any(|s| (s as u32).count_ones() >= 2 && !d[s].is_zero()) {
        return Ok(false);
    }
    let konst = BitVec::un_unchecked(UnOp::Neg, &d[0]);
    let mut rem_terms = ortho;
    for j in 0..t {
        if !d[1 << j].is_zero() {
            rem_terms.push((reg.atoms[j], d[1 << j]));
        }
    }
    let rem = linear::emit(r, cx, &linear::Form::of(konst, &rem_terms))?;
    if cx.const_val(rem).is_some_and(|v| v.is_zero()) {
        return Ok(true);
    }
    let zero = r.build(cx, |cx| cx.mk_const(&BitVec::zero(w)))?;
    #[cfg_attr(not(feature = "mba"), allow(unused_mut))]
    let mut eq = super::poly::equal(r, cx, rem, zero)?;
    #[cfg(feature = "mba")]
    if !eq && w.bits() <= 64 {
        eq = super::mba::equal_lanes(r, cx, rem, zero, w.bits())?;
    }
    Ok(eq)
}

#[cfg(feature = "mba")]
fn difference_is_zero_const_atoms(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<bool, Stop> {
    let w = cx.width_of(n);
    if w.bits() > 64 {
        return Ok(false);
    }
    let Some(reg) = region_ext(r, cx, n, true, true)? else {
        return Ok(false);
    };
    let t = reg.atoms.len();
    if !reg.mixed || reg.bounds.is_empty() || !reg.lifts.is_empty() || t > 5 {
        return Ok(false);
    }
    let sig_work = (reg.order.len() << t) as u64;
    if sig_work > 2048 {
        return Ok(false);
    }
    r.meter.charge(Counter::PassWork, sig_work)?;
    let sig = signature(cx, &reg, n, &mut r.linear_mba);
    if sig.iter().all(BitVec::is_zero) {
        return Ok(true);
    }
    let mut d = mobius(&sig);
    transfer_shifted_linear_atoms(cx, &reg.atoms, &mut d);
    if d.iter().all(BitVec::is_zero) {
        return Ok(true);
    }
    if (0..d.len()).all(|s| (s as u32).count_ones() < 2 || d[s].is_zero()) {
        let konst = BitVec::un_unchecked(UnOp::Neg, &d[0]);
        let terms: Vec<(u32, BitVec)> = (0..t)
            .filter(|&j| !d[1 << j].is_zero())
            .map(|j| (reg.atoms[j], d[1 << j]))
            .collect();
        let rem = linear::emit(r, cx, &linear::Form::of(konst, &terms))?;
        if cx.const_val(rem).is_some_and(|v| v.is_zero()) {
            return Ok(true);
        }
        let zero = r.build(cx, |cx| cx.mk_const(&BitVec::zero(w)))?;
        if super::poly::equal(r, cx, rem, zero)? {
            return Ok(true);
        }
        #[cfg(feature = "mba")]
        if super::mba::equal_lanes(r, cx, rem, zero, w.bits())? {
            return Ok(true);
        }
    }
    Ok(false)
}

#[cfg(feature = "mba")]
pub(super) fn equal_const_atoms(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
) -> Result<bool, Stop> {
    let before = cx.len() as u32;
    let n = r.build(cx, |cx| cx.c_bin(crate::BinOp::Sub, a, b));
    let zero = match n {
        Ok(diff) => difference_is_zero_const_atoms(r, cx, diff),
        Err(e) => Err(e),
    };
    super::discard(r, cx, before);
    zero
}

fn difference_is_zero(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    max_atoms: usize,
) -> Result<bool, Stop> {
    let n = r.build(cx, |cx| cx.c_bin(crate::BinOp::Sub, a, b))?;
    let op = cx.node(n).op;
    if !(is_linear(op) || is_bitwise(op)) || !interior(cx, n, Mode::Linear) {
        return Ok(false);
    }
    let Some(mut reg) = region_ext(r, cx, n, true, false)? else {
        if difference_is_zero_split(r, cx, n, max_atoms)? {
            return Ok(true);
        }
        if cx.wid(n) <= 64 {
            let cap = r.meter.left_in(|b| b.pass_work).min(1 << 12);
            if cap > 0 {
                let bcfg = super::bitpos_mba::LinearConfig::default().with_max_work(cap);
                let mut work = 0u64;
                let ans = bitpos_constant(r, cx, n, &bcfg, &mut work, &mut 0)?;
                if ans == Some(0) {
                    return Ok(true);
                }
            }
        }
        return Ok(false);
    };
    if !reg.mixed || reg.bounds.is_empty() {
        return Ok(false);
    }
    lift(r, cx, &mut reg, cx.width_of(n).bits())?;
    let t = reg.atoms.len();
    if t > max_atoms.min(MAX_ATOMS) {
        return Ok(false);
    }
    r.meter
        .charge(Counter::PassWork, (reg.order.len() << t) as u64)?;
    let sig = signature(cx, &reg, n, &mut r.linear_mba);
    if sig.iter().all(BitVec::is_zero) {
        return Ok(true);
    }
    let mut d = mobius(&sig);
    transfer_shifted_linear_atoms(cx, &reg.atoms, &mut d);
    if d.iter().all(BitVec::is_zero) {
        return Ok(true);
    }
    // If all degree >= 2 conjunctions cancelled, the difference is purely affine over `reg.atoms`:
    // check whether that affine combination vanishes through underlying linear/polynomial relations
    // among the atoms (e.g. `-(a * C1) - (a * C2) + a * (C1 + C2) == 0`).
    if (0..d.len()).all(|s| (s as u32).count_ones() < 2 || d[s].is_zero()) {
        let w = cx.width_of(n);
        let konst = BitVec::un_unchecked(UnOp::Neg, &d[0]);
        let terms: Vec<(u32, BitVec)> = (0..t)
            .filter(|&j| !d[1 << j].is_zero())
            .map(|j| (reg.atoms[j], d[1 << j]))
            .collect();
        let rem = linear::emit(r, cx, &linear::Form::of(konst, &terms))?;
        if cx.const_val(rem).is_some_and(|v| v.is_zero()) {
            return Ok(true);
        }
        let zero = r.build(cx, |cx| cx.mk_const(&BitVec::zero(w)))?;
        if super::poly::equal(r, cx, rem, zero)? {
            return Ok(true);
        }
        #[cfg(feature = "mba")]
        if w.bits() <= 64 && super::mba::equal_lanes(r, cx, rem, zero, w.bits())? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Flatten top-level linear terms (`Add`, `Sub`, `Neg`, `Mul(_, const)`, `Shl(_, const)`) of
/// `root` into `(bias, sorted_combined_terms)`, stopping at all other operators.
fn flatten_top_linear(cx: &Context, root: u32) -> Option<(BitVec, Vec<(u32, BitVec)>)> {
    let w = cx.width_of(root);
    let wb = u64::from(w.bits());
    let mut bias = BitVec::zero(w);
    let mut terms: Vec<(u32, BitVec)> = Vec::new();
    let mut stack: Vec<(u32, BitVec, u8)> = vec![(root, BitVec::one(w), 64)];
    let mut steps = 0usize;
    while let Some((i, k, depth)) = stack.pop() {
        steps += 1;
        if steps > 256 || terms.len() > 96 {
            return None;
        }
        if k.is_zero() {
            continue;
        }
        let n = cx.node(i);
        if depth == 0 {
            terms.push((i, k));
            continue;
        }
        if let Some(c) = cx.const_val(i) {
            let prod = BitVec::bin_unchecked(BinOp::Mul, &k, &c);
            bias = BitVec::bin_unchecked(BinOp::Add, &bias, &prod);
            continue;
        }
        match n.op {
            OpCode::Add => {
                stack.push((n.a, k, depth - 1));
                stack.push((n.b, k, depth - 1));
            }
            OpCode::Sub => {
                let nk = BitVec::un_unchecked(UnOp::Neg, &k);
                stack.push((n.a, k, depth - 1));
                stack.push((n.b, nk, depth - 1));
            }
            OpCode::Neg => {
                let nk = BitVec::un_unchecked(UnOp::Neg, &k);
                stack.push((n.a, nk, depth - 1));
            }
            OpCode::Mul if cx.const_val(n.b).is_some() => {
                let c = cx.const_val(n.b)?;
                let nk = BitVec::bin_unchecked(BinOp::Mul, &k, &c);
                stack.push((n.a, nk, depth - 1));
            }
            OpCode::Mul if cx.const_val(n.a).is_some() => {
                let c = cx.const_val(n.a)?;
                let nk = BitVec::bin_unchecked(BinOp::Mul, &k, &c);
                stack.push((n.b, nk, depth - 1));
            }
            OpCode::Shl if cx.const_val(n.b).and_then(|v| v.to_u64()).is_some() => {
                let s = cx.const_val(n.b)?.to_u64()?;
                if s < wb {
                    let sh = BitVec::wrapping_from_u64(w, s);
                    let nk = BitVec::bin_unchecked(BinOp::Shl, &k, &sh);
                    stack.push((n.a, nk, depth - 1));
                }
            }
            _ => terms.push((i, k)),
        }
    }
    terms.sort_unstable_by_key(|&(id, _)| id);
    terms.dedup_by(|next, prev| {
        if next.0 != prev.0 {
            return false;
        }
        prev.1 = BitVec::bin_unchecked(BinOp::Add, &prev.1, &next.1);
        true
    });
    terms.retain(|(_, c)| !c.is_zero());
    Some((bias, terms))
}

/// Emit a chosen [`Candidate`] over `atoms` (in canonical order) as a node in `cx`.
fn emit_candidate(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    atoms: &[u32],
    cand: Candidate,
) -> Result<u32, Stop> {
    let form = match cand {
        Candidate::Affine(konst, terms) => {
            let terms: Vec<(u32, BitVec)> = terms.iter().map(|(j, k)| (atoms[*j], *k)).collect();
            linear::Form::of(konst, &terms)
        }
        Candidate::Indicators(ind_atoms, u0, ind) => {
            let mut terms = Vec::new();
            for (k, tt) in ind {
                let g = bitwise::emit(r, cx, tt, &ind_atoms)?;
                terms.push((g, k));
            }
            linear::Form::of(u0, &terms)
        }
        Candidate::Cobra(konst, ops) => {
            let mut terms = Vec::with_capacity(ops.len());
            for (op, k) in ops {
                let g = emit_basis_op(r, cx, &op, atoms)?;
                terms.push((g, k));
            }
            linear::Form::of(konst, &terms)
        }
        Candidate::Conjunctions(konst, sets) => {
            let mut terms = Vec::new();
            for (set, k) in sets {
                let mut acc: Option<u32> = None;
                for (j, &a) in atoms.iter().enumerate() {
                    if set & (1 << j) != 0 {
                        acc = Some(match acc {
                            None => a,
                            Some(x) => r.build(cx, |cx| cx.c_bin(BinOp::And, x, a))?,
                        });
                    }
                }
                if let Some(g) = acc {
                    terms.push((g, k));
                }
            }
            linear::Form::of(konst, &terms)
        }
    };
    linear::emit(r, cx, &form)
}

/// Evaluate `n`'s linear-MBA signature (assuming no narrow casts to lift) and pick the cheapest
/// [`Candidate`] purely as data without committing or leaving nodes alive.
/// Returns `(est, orig_ops, atoms, bounds, candidate)` where `orig_ops` is the count of non-constant
/// interior operations in `n`'s region above `atoms`.
type PlainCandidate = (u32, u32, Vec<u32>, Vec<u32>, Candidate);

fn best_candidate_plain(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    n: u32,
    max_sig_work: Option<u64>,
) -> Result<Option<PlainCandidate>, Stop> {
    let op = cx.node(n).op;
    if !(is_linear(op) || is_bitwise(op)) || !interior(cx, n, Mode::Linear) {
        return Ok(None);
    }
    let Some(reg) = region(r, cx, n)? else {
        return Ok(None);
    };
    if !reg.mixed || reg.bounds.is_empty() || !reg.lifts.is_empty() || reg.atoms.len() > MAX_ATOMS {
        return Ok(None);
    }
    let t = reg.atoms.len();
    let sig_work = (reg.order.len() << t) as u64;
    if max_sig_work.is_some_and(|cap| sig_work > cap) {
        return Ok(None);
    }
    let w = cx.width_of(n);
    r.meter.charge(Counter::PassWork, sig_work)?;
    let sig = signature(cx, &reg, n, &mut r.linear_mba);
    let mut d = mobius(&sig);
    let shifted_atoms = transfer_shifted_linear_atoms(cx, &reg.atoms, &mut d);
    let mut cands: Vec<(u32, Candidate)> = Vec::new();
    if (0..d.len()).all(|s| (s as u32).count_ones() < 2 || d[s].is_zero()) {
        let konst = BitVec::un_unchecked(UnOp::Neg, &d[0]);
        let terms: Vec<(usize, BitVec)> = (0..t)
            .filter(|&j| !d[1 << j].is_zero())
            .map(|j| (j, d[1 << j]))
            .collect();
        let placeholder: Vec<(u32, BitVec)> =
            terms.iter().map(|(j, k)| (reg.atoms[*j], *k)).collect();
        let est = linear::estimate(&linear::Form::of(konst, &placeholder));
        cands.push((est, Candidate::Affine(konst, terms)));
    }
    if (0..d.len()).any(|s| (s as u32).count_ones() >= 2 && !d[s].is_zero()) {
        let konst = BitVec::un_unchecked(UnOp::Neg, &d[0]);
        let terms: Vec<(usize, BitVec)> = (1..d.len())
            .filter(|&s| !d[s].is_zero())
            .map(|s| (s, d[s]))
            .collect();
        let ands: u32 = terms
            .iter()
            .map(|&(s, _)| (s as u32).count_ones() - 1)
            .sum();
        let placeholder: Vec<(u32, BitVec)> = terms
            .iter()
            .enumerate()
            .map(|(k, &(_, c))| (u32::MAX - k as u32, c))
            .collect();
        let est = ands + linear::estimate(&linear::Form::of(konst, &placeholder));
        cands.push((est, Candidate::Conjunctions(konst, terms)));
        if r.inner.strategy.basis_sums && t >= 3 {
            let share = (r.meter.limit.pass_work / COBRA_SHARE).max(1);
            let allow = r.meter.left_in(|b| b.pass_work).min(share);
            let mut left = allow;
            let cobra = crate::cobra::decompose(t, w, u32::from(w.bits()), &d, &mut left);
            let spent = if cobra.is_err() { allow } else { allow - left };
            r.meter.charge(Counter::PassWork, spent)?;
            if let Ok(Some(cobra_terms)) = cobra {
                let gates: u32 = cobra_terms.iter().map(|(op, _)| op.gate_cost()).sum();
                let ph: Vec<(u32, BitVec)> = cobra_terms
                    .iter()
                    .enumerate()
                    .map(|(idx, (_, c))| (u32::MAX - idx as u32, *c))
                    .collect();
                let est = gates + linear::estimate(&linear::Form::of(konst, &ph));
                cands.push((est, Candidate::Cobra(konst, cobra_terms)));
            }
        }
    }
    let _ = shifted_atoms;
    push_indicator_candidates(&reg.atoms, &d, &mut cands);
    cands.sort_by_key(|c| c.0);
    let Some((est, cand)) = cands.into_iter().next() else {
        return Ok(None);
    };
    let orig_ops = reg
        .order
        .iter()
        .filter(|&&id| cx.const_val(id).is_none())
        .count() as u32;
    Ok(Some((est, orig_ops, reg.atoms, reg.bounds, cand)))
}

/// When an additive sum exceeds [`MAX_ATOMS`] because purely linear terms are added alongside a
/// bitwise-mixed MBA sub-sum (`M + P`), solve `M` (together with any linear terms coupled to
/// `M`'s atoms) over `M`'s smaller atom set and add the orthogonal linear terms `P` back.
fn solve_split_orthogonal(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    max_sig_work: Option<u64>,
    max_atoms_cap: usize,
) -> Result<Option<Step>, Stop> {
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    // Only split at the top of an additive chain so intermediate prefix links of a wide sum
    // do not repeat the same partial-region work O(L) times.
    if r.chain_parent
        .get(&n)
        .is_some_and(|&p| matches!(cx.node(p).op, OpCode::Add | OpCode::Sub | OpCode::Neg))
    {
        return Ok(None);
    }
    let Some((bias, terms)) = flatten_top_linear(cx, n) else {
        return Ok(None);
    };
    let mut mixed: Vec<(u32, BitVec)> = Vec::new();
    let mut plain: Vec<(u32, BitVec)> = Vec::new();
    for (t, k) in terms {
        let tn = cx.node(t);
        let is_bw_term = match tn.op {
            OpCode::And | OpCode::Or | OpCode::Xor => interior(cx, t, Mode::Bitwise),
            OpCode::Not => is_bitwise(cx.node(tn.a).op) && interior(cx, tn.a, Mode::Bitwise),
            OpCode::Zext | OpCode::Sext => interior(cx, tn.a, Mode::Bitwise),
            _ => false,
        };
        if is_bw_term {
            mixed.push((t, k));
        } else {
            plain.push((t, k));
        }
    }
    if mixed.len() < 3 || plain.is_empty() {
        return Ok(None);
    }
    // Probe the mixed sub-sum's region, then immediately retire the temporary sum so live
    // reference counts on `n`'s children stay untouched for `finish_with`.
    let w = cx.width_of(n);
    let before_probe = cx.len() as u32;
    let m_only = linear::emit(r, cx, &linear::Form::of(BitVec::zero(w), &mixed))?;
    let probe = region(r, cx, m_only);
    super::discard(r, cx, before_probe);
    let Some(reg) = probe? else {
        return Ok(None);
    };
    if !reg.mixed
        || reg.bounds.is_empty()
        || !reg.lifts.is_empty()
        || reg.atoms.len() > max_atoms_cap.min(MAX_ATOMS)
    {
        return Ok(None);
    }
    // Check which `plain` terms share an atom (or complement) with `m_only`.
    let atom_affines: Vec<Option<AffineForm>> = if w.bits() <= 64 {
        reg.atoms
            .iter()
            .map(|&a| flatten_affine(cx, a, w.bits()))
            .collect()
    } else {
        Vec::new()
    };
    let mask = if w.bits() <= 64 {
        u64::MAX >> (64 - w.bits())
    } else {
        0
    };
    let is_coupled = |a: u32| -> bool {
        if reg.atoms.contains(&a)
            || reg.bounds.contains(&a)
            || reg.complements.iter().any(|&(c, _, _)| c == a)
            || reg.rot_unions.iter().any(|&(rot, _, _)| rot == a)
        {
            return true;
        }
        if w.bits() <= 64
            && let Some((pa, ba)) = flatten_affine(cx, a, w.bits())
            && !pa.is_empty()
        {
            for af in atom_affines.iter().flatten() {
                if af.0.len() != pa.len() {
                    continue;
                }
                let same = af.1 == ba && af.0 == pa;
                let comp =
                    af.1.wrapping_add(ba) & mask == mask
                        && af.0.iter().zip(&pa).all(|(&(ta, ca), &(tb, cb))| {
                            ta == tb && ca.wrapping_add(cb) & mask == 0
                        });
                if same || comp {
                    return true;
                }
            }
        }
        false
    };
    let mut coupled: Vec<(u32, BitVec)> = Vec::new();
    let mut ortho: Vec<(u32, BitVec)> = Vec::new();
    for (a, k) in plain {
        if is_coupled(a) {
            coupled.push((a, k));
        } else {
            ortho.push((a, k));
        }
    }
    if ortho.is_empty() {
        return Ok(None);
    }
    mixed.extend(coupled);
    // Compute the simplified candidate over `m_full`, then immediately retire `m_full` before
    // emitting the final rewritten node so `dying_in(n)` sees true refcounts on `n`'s children.
    let before_m = cx.len() as u32;
    let m_full = linear::emit(r, cx, &linear::Form::of(bias, &mixed))?;
    let solved = best_candidate_plain(r, cx, m_full, max_sig_work);
    super::discard(r, cx, before_m);
    let Some((_, _, atoms, mut stops, cand)) = solved? else {
        return Ok(None);
    };
    if !atoms.iter().all(|&v| v < before_m) || !stops.iter().all(|&v| v < before_m) {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let m_simp = emit_candidate(r, cx, &atoms, cand)?;
    let mut combined = Vec::with_capacity(ortho.len() + 1);
    combined.push((m_simp, BitVec::one(w)));
    combined.extend(ortho.iter().copied());
    let e = linear::emit(r, cx, &linear::Form::of(BitVec::zero(w), &combined))?;
    for &(a, _) in &ortho {
        if !stops.contains(&a) {
            stops.push(a);
        }
    }
    let step = finish_with(
        r,
        cx,
        PassKind::LinearMba,
        n,
        e,
        before,
        &stops,
        Fin::FINAL,
        false,
    )?;
    Ok(Some(step))
}

fn collect_term_leaves(cx: &Context, root: u32) -> Option<Vec<u32>> {
    let mut leaves = Vec::new();
    let mut stack = vec![root];
    let mut steps = 0usize;
    while let Some(i) = stack.pop() {
        steps += 1;
        if steps > 64 {
            return None;
        }
        let n = cx.node(i);
        match n.op {
            OpCode::Const => {}
            OpCode::Add
            | OpCode::Sub
            | OpCode::Neg
            | OpCode::Mul
            | OpCode::Shl
            | OpCode::LShr
            | OpCode::AShr
            | OpCode::RotL
            | OpCode::RotR
            | OpCode::And
            | OpCode::Or
            | OpCode::Xor
            | OpCode::Not
            | OpCode::Zext
            | OpCode::Sext
            | OpCode::Extract
            | OpCode::Concat => {
                stack.extend(n.children());
            }
            _ => leaves.push(i),
        }
    }
    leaves.sort_unstable();
    leaves.dedup();
    (!leaves.is_empty()).then_some(leaves)
}

/// Partition a wide additive MBA sum (`> MAX_ATOMS` total atoms) either into disjoint leaf-variable
/// connected components (e.g. `F(y) + Z(x)` where `Z(x)` is an independent MBA over disjoint
/// variables) or into equal-multiplier sub-groups `±C * (M_1 ± M_2 ± ...)`, solving each smaller
/// sub-sum with [`best_candidate_plain`].
fn solve_split_components(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    max_sig_work: Option<u64>,
) -> Result<Option<Step>, Stop> {
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    if r.chain_parent
        .get(&n)
        .is_some_and(|&p| matches!(cx.node(p).op, OpCode::Add | OpCode::Sub | OpCode::Neg))
    {
        return Ok(None);
    }
    let Some((bias, terms)) = flatten_top_linear(cx, n) else {
        return Ok(None);
    };
    if terms.len() < 4 {
        return Ok(None);
    }
    let w = cx.width_of(n);

    // 1. Disjoint leaf-variable connected components.
    let term_leaves: Option<Vec<Vec<u32>>> = terms
        .iter()
        .map(|&(t, _)| collect_term_leaves(cx, t))
        .collect();
    if let Some(leaves) = term_leaves {
        let len = terms.len();
        let mut parent: Vec<usize> = (0..len).collect();
        let find = |parent: &mut [usize], mut x: usize| -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        };
        for i in 0..len {
            for j in (i + 1)..len {
                if leaves[i].iter().any(|v| leaves[j].binary_search(v).is_ok()) {
                    let ri = find(&mut parent, i);
                    let rj = find(&mut parent, j);
                    if ri != rj {
                        parent[rj] = ri;
                    }
                }
            }
        }
        let mut groups: Vec<(usize, Vec<(u32, BitVec)>)> = Vec::new();
        for (idx, &(t, k)) in terms.iter().enumerate() {
            let root = find(&mut parent, idx);
            if let Some((_, g)) = groups.iter_mut().find(|(r0, _)| *r0 == root) {
                g.push((t, k));
            } else {
                groups.push((root, vec![(t, k)]));
            }
        }
        if groups.len() >= 2 {
            enum CompPlan {
                Keep(Vec<(u32, BitVec)>),
                Solved(Vec<u32>, Vec<u32>, Box<Candidate>),
            }
            let mut plans = Vec::with_capacity(groups.len());
            let mut any_solved = false;
            for (_, grp) in groups {
                if grp.len() >= 2 {
                    let cur_est = linear::estimate(&linear::Form::of(BitVec::zero(w), &grp))
                        + grp
                            .iter()
                            .filter(|&&(t, _)| is_bitwise(cx.node(t).op))
                            .count() as u32;
                    let before_m = cx.len() as u32;
                    let sub = linear::emit(r, cx, &linear::Form::of(BitVec::zero(w), &grp))?;
                    let solved = best_candidate_plain(r, cx, sub, max_sig_work);
                    super::discard(r, cx, before_m);
                    if let Some((est, orig_ops, atoms, stops_c, cand)) = solved?
                        && est < orig_ops
                        && est < cur_est
                        && atoms.iter().all(|&v| v < before_m)
                        && stops_c.iter().all(|&v| v < before_m)
                    {
                        any_solved = true;
                        plans.push(CompPlan::Solved(atoms, stops_c, Box::new(cand)));
                        continue;
                    }
                }
                plans.push(CompPlan::Keep(grp));
            }
            if any_solved {
                let before = cx.len() as u32;
                let mut combined: Vec<(u32, BitVec)> = Vec::new();
                let mut stops: Vec<u32> = Vec::new();
                for plan in plans {
                    match plan {
                        CompPlan::Keep(grp) => {
                            for (a, k) in grp {
                                combined.push((a, k));
                                if !stops.contains(&a) {
                                    stops.push(a);
                                }
                            }
                        }
                        CompPlan::Solved(atoms, stops_c, cand) => {
                            let simp = emit_candidate(r, cx, &atoms, *cand)?;
                            combined.push((simp, BitVec::one(w)));
                            for s in stops_c {
                                if !stops.contains(&s) {
                                    stops.push(s);
                                }
                            }
                        }
                    }
                }
                let e = linear::emit(r, cx, &linear::Form::of(bias, &combined))?;
                let step = finish_with(
                    r,
                    cx,
                    PassKind::LinearMba,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    false,
                )?;
                if matches!(step, Step::To(..)) {
                    return Ok(Some(step));
                }
            }
        }
    }

    // 2. Equal non-unit multiplier sub-groups `±C * (t_1 ± t_2 ± ...)`.
    type CoeffBucket = (BitVec, Vec<(u32, BitVec, bool)>);
    let one = BitVec::one(w);
    let neg_one = BitVec::ones(w);
    let mut buckets: Vec<CoeffBucket> = Vec::new();
    let mut unbucketed: Vec<(u32, BitVec)> = Vec::new();
    for &(t, k) in &terms {
        if k == one || k == neg_one {
            unbucketed.push((t, k));
            continue;
        }
        let nk = BitVec::un_unchecked(UnOp::Neg, &k);
        let (canon_k, neg) = if nk < k { (nk, true) } else { (k, false) };
        if let Some((_, b)) = buckets.iter_mut().find(|(ck, _)| *ck == canon_k) {
            b.push((t, k, neg));
        } else {
            buckets.push((canon_k, vec![(t, k, neg)]));
        }
    }
    if buckets.iter().any(|(_, b)| b.len() >= 2) {
        enum BucketPlan {
            Keep(Vec<(u32, BitVec)>),
            Factored(BitVec, Vec<u32>, Vec<u32>, Box<Candidate>),
        }
        let mut plans = Vec::new();
        let mut any_factored = false;
        for (ck, b) in buckets {
            if b.len() >= 2 {
                let orig: Vec<(u32, BitVec)> = b.iter().map(|&(t, k, _)| (t, k)).collect();
                let inner: Vec<(u32, BitVec)> = b
                    .iter()
                    .map(|&(t, _, neg)| (t, if neg { neg_one } else { one }))
                    .collect();
                let cur_est = linear::estimate(&linear::Form::of(BitVec::zero(w), &orig))
                    + orig
                        .iter()
                        .filter(|&&(t, _)| is_bitwise(cx.node(t).op))
                        .count() as u32;
                let inner_est = linear::estimate(&linear::Form::of(BitVec::zero(w), &inner))
                    + inner
                        .iter()
                        .filter(|&&(t, _)| is_bitwise(cx.node(t).op))
                        .count() as u32;
                let before_m = cx.len() as u32;
                let sub = linear::emit(r, cx, &linear::Form::of(BitVec::zero(w), &inner))?;
                let solved = best_candidate_plain(r, cx, sub, max_sig_work);
                super::discard(r, cx, before_m);
                if let Some((est, orig_ops, atoms, stops_c, cand)) = solved?
                    && est < orig_ops
                    && est < inner_est
                    && est.saturating_add(2) < cur_est
                    && atoms.iter().all(|&v| v < before_m)
                    && stops_c.iter().all(|&v| v < before_m)
                {
                    any_factored = true;
                    plans.push(BucketPlan::Factored(ck, atoms, stops_c, Box::new(cand)));
                    continue;
                }
                plans.push(BucketPlan::Keep(orig));
            } else {
                unbucketed.extend(b.into_iter().map(|(t, k, _)| (t, k)));
            }
        }
        if any_factored {
            let before = cx.len() as u32;
            let mut combined = unbucketed;
            let mut stops: Vec<u32> = combined.iter().map(|&(a, _)| a).collect();
            for plan in plans {
                match plan {
                    BucketPlan::Keep(orig) => {
                        for (a, k) in orig {
                            combined.push((a, k));
                            if !stops.contains(&a) {
                                stops.push(a);
                            }
                        }
                    }
                    BucketPlan::Factored(ck, atoms, stops_c, cand) => {
                        let simp = emit_candidate(r, cx, &atoms, *cand)?;
                        combined.push((simp, ck));
                        for s in stops_c {
                            if !stops.contains(&s) {
                                stops.push(s);
                            }
                        }
                    }
                }
            }
            let e = linear::emit(r, cx, &linear::Form::of(bias, &combined))?;
            let step = finish_with(
                r,
                cx,
                PassKind::LinearMba,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                false,
            )?;
            if matches!(step, Step::To(..)) {
                return Ok(Some(step));
            }
        }
    }
    Ok(None)
}

enum SelectArmPlan {
    Masked(BitVec, Vec<(u32, BitVec)>, Vec<MaskedResidual>, Vec<u32>),
    Plain(Vec<u32>, Vec<u32>, Candidate),
    Linear(linear::Form),
}

/// Solve an additive sum of products where `>= 2` constant-armed `select(c, K_t, K_f)` factors
/// share the same 1-bit condition `c` (up to complement) by solving each arm's pure-constant MBA
/// and emitting `select(c, arm_true, arm_false)` when strictly smaller.
fn solve_select_coeff_mba(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    max_sig_work: Option<u64>,
) -> Result<Option<Step>, Stop> {
    const SELECT_MUL_MASK: u128 =
        (1u128 << (OpCode::Select as u8)) | (1u128 << (OpCode::Mul as u8));
    if (cx.meta[n as usize].ops & SELECT_MUL_MASK) != SELECT_MUL_MASK {
        return Ok(None);
    }
    if r.chain_parent
        .get(&n)
        .is_some_and(|&p| matches!(cx.node(p).op, OpCode::Add | OpCode::Sub | OpCode::Neg))
    {
        return Ok(None);
    }
    if max_sig_work.is_none() && r.linear_mba.select_coeff_none.contains(&n) {
        return Ok(None);
    }
    let out = solve_select_coeff_mba_inner(r, cx, n, max_sig_work)?;
    if out.is_none() && max_sig_work.is_none() {
        r.linear_mba.select_coeff_none.insert(n);
    }
    Ok(out)
}

fn solve_select_coeff_mba_inner(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    max_sig_work: Option<u64>,
) -> Result<Option<Step>, Stop> {
    let mut spine: Vec<u32> = Vec::new();
    let mut selects: Vec<u32> = Vec::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![n];
    while let Some(id) = stack.pop() {
        if seen.insert(id, ()).is_some() {
            continue;
        }
        if seen.len() > 64 {
            return Ok(None);
        }
        let nd = cx.node(id);
        match nd.op {
            OpCode::Select if cx.is_const(nd.b) && cx.is_const(nd.c) => {
                selects.push(id);
            }
            OpCode::Add
            | OpCode::Sub
            | OpCode::Neg
            | OpCode::Mul
            | OpCode::And
            | OpCode::Or
            | OpCode::Xor
            | OpCode::Not => {
                spine.push(id);
                stack.extend(nd.children());
            }
            _ => {}
        }
    }
    if selects.len() < 2 {
        return Ok(None);
    }
    let mut target_cond = None;
    'find: for (i, &s1) in selects.iter().enumerate() {
        let c1 = cx.node(s1).a;
        for &s2 in &selects[i + 1..] {
            let c2 = cx.node(s2).a;
            if c1 == c2 || super::bitwise::complementary_conds(cx, c1, c2) {
                target_cond = Some(c1);
                break 'find;
            }
        }
    }
    let Some(cond) = target_cond else {
        return Ok(None);
    };
    spine.sort_unstable();

    let w = cx.wid(n);
    let before_probe = cx.len() as u32;
    let plan_arm = |r: &mut Runner<'_, '_>,
                    cx: &mut Context,
                    want_true: bool|
     -> Result<Option<SelectArmPlan>, Stop> {
        let mut repl: IdMap<u32, u32> = IdMap::default();
        for &s in &selects {
            let sn = cx.node(s);
            let flip = if sn.a == cond {
                false
            } else if super::bitwise::complementary_conds(cx, sn.a, cond) {
                true
            } else {
                continue;
            };
            repl.insert(s, if want_true ^ flip { sn.b } else { sn.c });
        }
        let mut mapped: IdMap<u32, u32> = IdMap::default();
        for &u in &spine {
            let nd = cx.node(u);
            let mut kids = [nd.a, nd.b, nd.c];
            let mut changed = false;
            for (idx, ch) in nd.children().enumerate() {
                let nc = repl
                    .get(&ch)
                    .copied()
                    .or_else(|| mapped.get(&ch).copied())
                    .unwrap_or(ch);
                changed |= nc != ch;
                kids[idx] = nc;
            }
            let rebuilt = if changed {
                r.build(cx, |cx| cx.rebuild(u, kids))?
            } else {
                u
            };
            mapped.insert(u, rebuilt);
        }
        let mut arm_root = mapped.get(&n).copied().unwrap_or(n);
        let lf = linear::form_of(r, cx, arm_root)?;
        if lf.fin.rel.is_none() && !lf.is_atom_of(arm_root) {
            arm_root = linear::emit(r, cx, &lf)?;
        }
        if let Some(cv) = cx.const_val(arm_root) {
            return Ok(Some(SelectArmPlan::Linear(linear::Form::of(cv, &[]))));
        }
        if matches!(cx.node(arm_root).op, OpCode::Add | OpCode::Sub) {
            if let Some((konst, aff, msk, st, orig, form_fin)) =
                masked_linear_form(r, cx, arm_root, w)?
                && form_fin.rel.is_none()
                && (aff.len() + msk.len() < orig || aff.is_empty())
            {
                let safe = aff.iter().all(|&(v, _)| v < before_probe)
                    && msk.iter().all(|&(v, _, _, _, _)| v < before_probe)
                    && st.iter().all(|&v| v < before_probe);
                if safe {
                    return Ok(Some(SelectArmPlan::Masked(konst, aff, msk, st)));
                }
            }
            if let Some((_, _, atoms, bounds, cand)) =
                best_candidate_plain(r, cx, arm_root, max_sig_work)?
                && atoms.iter().all(|&v| v < before_probe)
                && bounds.iter().all(|&v| v < before_probe)
            {
                return Ok(Some(SelectArmPlan::Plain(atoms, bounds, cand)));
            }
        }
        let lf = linear::form_of(r, cx, arm_root)?;
        if lf.fin.rel.is_none()
            && !lf.is_atom_of(arm_root)
            && lf.konst_terms().1.iter().all(|&(v, _)| v < before_probe)
        {
            return Ok(Some(SelectArmPlan::Linear(lf)));
        }
        Ok(None)
    };

    let t_plan = plan_arm(r, cx, true);
    let f_plan = match &t_plan {
        Ok(Some(_)) => plan_arm(r, cx, false),
        _ => Ok(None),
    };
    super::discard(r, cx, before_probe);
    let (Some(tp), Some(fp)) = (t_plan?, f_plan?) else {
        return Ok(None);
    };

    let before = cx.len() as u32;
    let mut stops: Vec<u32> = Vec::new();
    if cond < before && !cx.is_const(cond) {
        stops.push(cond);
    }
    let mut emit_plan =
        |r: &mut Runner<'_, '_>, cx: &mut Context, plan: SelectArmPlan| -> Result<u32, Stop> {
            match plan {
                SelectArmPlan::Masked(konst, mut aff, msk, st) => {
                    for v in st {
                        if v < before && !cx.is_const(v) && !stops.contains(&v) {
                            stops.push(v);
                        }
                    }
                    emit_masked_residuals(r, cx, msk, &mut aff)?;
                    linear::emit(r, cx, &linear::Form::of(konst, &aff))
                }
                SelectArmPlan::Plain(atoms, bounds, cand) => {
                    for v in bounds {
                        if v < before && !cx.is_const(v) && !stops.contains(&v) {
                            stops.push(v);
                        }
                    }
                    emit_candidate(r, cx, &atoms, cand)
                }
                SelectArmPlan::Linear(lf) => {
                    for &(v, _) in lf.konst_terms().1 {
                        if v < before && !cx.is_const(v) && !stops.contains(&v) {
                            stops.push(v);
                        }
                    }
                    linear::emit(r, cx, &lf)
                }
            }
        };
    let et = emit_plan(r, cx, tp)?;
    let ef = emit_plan(r, cx, fp)?;
    let e = r.build(cx, |cx| cx.c_select(cond, et, ef))?;
    if e == n {
        super::discard(r, cx, before);
        return Ok(None);
    }
    finish_with(
        r,
        cx,
        PassKind::LinearMba,
        n,
        e,
        before,
        &stops,
        Fin::FINAL,
        false,
    )
    .map(Some)
}

/// Exact partition-masked linear MBA solver over `1..=512`-bit words.
///
/// For a top-level linear combination `bias + Σ a_j · f_j(x_1, …, x_t; m_1, …, m_r)` where
/// `1 <= t <= 4` non-constant atoms (unifying equal or bitwise-complementary affine atoms) and
/// arbitrary constant masks `m_k` appear inside bitwise terms `f_j`, refine the bit positions
/// into pairwise disjoint partition masks `P_1, …, P_q` (`q <= 64`) on which every `m_k` is
/// uniform. On each `P_p`, every `f_j & P_p` has an exact Möbius expansion
/// `Σ_S β_{j,p,S} · (AND_S(x) & P_p)`. When all degree `>= 2` coefficients vanish modulo
/// `2^(W - tz(P_p))`, the sum collapses to a constant, affine, or compact masked-linear / XOR
/// form without calling `Phase::Mba`.
fn solve_masked_linear_mba(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    if r.chain_parent
        .get(&n)
        .is_some_and(|&p| matches!(cx.node(p).op, OpCode::Add | OpCode::Sub | OpCode::Neg))
    {
        return Ok(None);
    }
    if r.linear_mba.masked_none.contains(&n) {
        return Ok(None);
    }
    let out = solve_masked_linear_mba_inner(r, cx, n)?;
    if out.is_none() {
        r.linear_mba.masked_none.insert(n);
    }
    Ok(out)
}

fn solve_masked_linear_mba_inner(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    let Some((const_part, mut affine_terms, masked_terms, stops, original, form_fin)) =
        masked_linear_form(r, cx, n, cx.wid(n))?
    else {
        return Ok(None);
    };
    if affine_terms.len() + masked_terms.len() >= original && !affine_terms.is_empty() {
        return Ok(None);
    }
    let before = cx.len() as u32;
    emit_masked_residuals(r, cx, masked_terms, &mut affine_terms)?;
    let e = linear::emit(r, cx, &linear::Form::of(const_part, &affine_terms))?;
    if e == n {
        super::discard(r, cx, before);
        return Ok(None);
    }
    let step = finish_with(
        r,
        cx,
        PassKind::LinearMba,
        n,
        e,
        before,
        &stops,
        form_fin,
        false,
    )?;
    Ok(Some(step))
}

/// Collapses a linear combination `bias + Σ coeff_r * t_r` (width `8..=64`) whose terms are
/// bitwise/masked/concatenated/shifted-byte/SWAR per-lane modular additions over a single
/// `(base, cond)` word into `const + k * ((S & live) ^ xor_mask)` where `S` is either an
/// existing node in the sum or one synthesized canonical SWAR word.
fn solve_lane_linear_mba(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    if r.chain_parent
        .get(&n)
        .is_some_and(|&p| matches!(cx.node(p).op, OpCode::Add | OpCode::Sub | OpCode::Neg))
    {
        return Ok(None);
    }
    let w = cx.wid(n);
    if !(8..=64).contains(&w) {
        return Ok(None);
    }
    if r.linear_mba.lane_none.contains(&n) {
        return Ok(None);
    }
    let out = solve_lane_linear_mba_inner(r, cx, n, w)?;
    if out.is_none() {
        r.linear_mba.lane_none.insert(n);
    }
    Ok(out)
}

fn solve_lane_linear_mba_inner(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    w: u16,
) -> Result<Option<Step>, Stop> {
    use super::bitwise::{
        BitLane, LaneSig, complementary_conds, emit_swar_from_anchor, extract_mod_add_lane,
        lane_sig_of,
    };
    let Some((bias_bv, mut terms)) = flatten_top_linear(cx, n) else {
        return Ok(None);
    };
    if terms.len() < 2 {
        return Ok(None);
    }
    let wmask = u64::MAX >> (64 - w);
    let mut bias = bias_bv.to_u64().unwrap_or(0) & wmask;

    // Align unmasked linear terms `v` with a shifted sibling `other = v + K` (or `v - K`)
    // appearing inside bitwise masks of the same sum (e.g. `-%1 * W + (%2 & M) * W'` where
    // `%2 = %1 + 0x3100000000000000`).
    let mut shifted_of: IdMap<u32, (u32, u64)> = IdMap::default();
    let mut scan_seen: IdMap<u32, ()> = IdMap::default();
    let mut scan_stack: Vec<u32> = terms.iter().map(|&(id, _)| id).collect();
    while let Some(id) = scan_stack.pop() {
        if scan_seen.insert(id, ()).is_some() || scan_seen.len() > 64 {
            continue;
        }
        let nd = cx.node(id);
        match nd.op {
            OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not => {
                scan_stack.extend(nd.children());
            }
            OpCode::Add if cx.wid(id) == w => {
                if let Some((a, c)) = match (
                    cx.const_val(nd.a).and_then(|v| v.to_u64()),
                    cx.const_val(nd.b).and_then(|v| v.to_u64()),
                ) {
                    (None, Some(c)) => Some((nd.a, c & wmask)),
                    (Some(c), None) => Some((nd.b, c & wmask)),
                    _ => None,
                } {
                    shifted_of.entry(a).or_insert((id, c));
                }
            }
            OpCode::Sub if cx.wid(id) == w => {
                if let Some(c) = cx.const_val(nd.b).and_then(|v| v.to_u64()) {
                    shifted_of
                        .entry(nd.a)
                        .or_insert((id, (c & wmask).wrapping_neg() & wmask));
                }
            }
            _ => {}
        }
    }
    for (t_id, coeff_bv) in &mut terms {
        if let Some(&(other, delta)) = shifted_of.get(t_id)
            && other != *t_id
        {
            let c = coeff_bv.to_u64().unwrap_or(0) & wmask;
            bias = bias.wrapping_sub(c.wrapping_mul(delta)) & wmask;
            *t_id = other;
        }
    }

    let mut memo: IdMap<u32, LaneSig> = IdMap::default();
    let mut budget = 1024usize;
    let mut sigs: Vec<(LaneSig, u64)> = Vec::with_capacity(terms.len());
    let mut any_add = false;
    for &(t_id, coeff_bv) in &terms {
        let Some(mut sig) = lane_sig_of(cx, t_id, &mut memo, &mut budget) else {
            return Ok(None);
        };
        let mut coeff = coeff_bv.to_u64().unwrap_or(0) & wmask;
        let tz = if coeff == 0 {
            u32::from(w)
        } else {
            coeff.trailing_zeros().min(u32::from(w))
        };
        let live_hi = usize::from(w).saturating_sub(tz as usize);
        // Align right-shifted terms whose multiplier has enough trailing zeros:
        // `(t >>u d) * (k << d) == ((t >>u d) << d) * k (mod 2^w)`.
        if tz > 0 && live_hi > 0 {
            let mut shift_opt: Option<Option<u16>> = None;
            for (i, &bi) in sig.bits.iter().enumerate().take(live_hi) {
                let sb = match bi {
                    BitLane::Const(_) => continue,
                    BitLane::Pass { src_bit, .. } | BitLane::AddBit { src_bit, .. } => {
                        u16::from(src_bit)
                    }
                    BitLane::Opaque => {
                        shift_opt = Some(None);
                        break;
                    }
                };
                if sb <= i as u16 {
                    shift_opt = Some(None);
                    break;
                }
                let d = sb - i as u16;
                match shift_opt {
                    None => shift_opt = Some(Some(d)),
                    Some(Some(prev)) if prev == d => {}
                    _ => {
                        shift_opt = Some(None);
                        break;
                    }
                }
            }
            if let Some(Some(d)) = shift_opt
                && u32::from(d) <= tz
                && d < w
            {
                let d_us = usize::from(d);
                let wu = usize::from(w);
                let mut shifted = [BitLane::Const(false); 64];
                shifted[d_us..wu].copy_from_slice(&sig.bits[..(wu - d_us)]);
                sig.bits = shifted;
                coeff >>= u32::from(d);
            }
        }
        let tz2 = if coeff == 0 {
            u32::from(w)
        } else {
            coeff.trailing_zeros().min(u32::from(w))
        };
        let live_hi2 = usize::from(w).saturating_sub(tz2 as usize);
        sig.bits[live_hi2..usize::from(w)].fill(BitLane::Const(false));
        if sig.has_opaque() {
            return Ok(None);
        }
        any_add |= sig.has_add();
        sigs.push((sig, coeff));
    }
    r.meter
        .charge(Counter::PassWork, (1024 - budget) as u64 + 1)?;
    if !any_add {
        return Ok(None);
    }

    // Align every term onto one `(base, cond)` pair.
    let mut common_base: Option<u32> = None;
    let mut common_cond: Option<u32> = None;
    for (sig, _) in &mut sigs {
        match (common_base, sig.base) {
            (None, b) => common_base = b,
            (Some(_), None) => {}
            (Some(b1), Some(b2)) if b1 == b2 => {}
            _ => return Ok(None),
        }
        match (common_cond, sig.cond) {
            (None, c) => common_cond = c,
            (Some(_), None) => {}
            (Some(c1), Some(c2)) if c1 == c2 => {}
            (Some(c1), Some(c2)) if complementary_conds(cx, c1, c2) => {
                sig.cond = Some(c1);
                for slot in sig.bits.iter_mut().take(usize::from(w)) {
                    *slot = slot.swap_cond();
                }
            }
            _ => return Ok(None),
        }
    }
    let Some(base) = common_base else {
        return Ok(None);
    };

    // Accumulate exact per-bit coefficients over the single lane anchor. If a bit sees both a
    // `Pass` and an `AddBit` (e.g. a high partial lane `y_p` with an even multiplier alongside
    // `u_p = (y_p + c) mod 2^p`), park the `Pass` terms in `pass_anchor`/`pass_coeff` and resolve
    // them via `k * y_p == k * u_p - k * c (mod 2^w)` below.
    let mut anchor: [Option<BitLane>; 64] = [None; 64];
    let mut bit_coeff = [0u64; 64];
    let mut pass_anchor: [Option<BitLane>; 64] = [None; 64];
    let mut pass_coeff = [0u64; 64];
    let mut has_parked_pass = false;
    let mut const_total = bias;
    for (sig, coeff) in &sigs {
        for i in 0..usize::from(w) {
            match sig.bits[i] {
                BitLane::Const(false) => {}
                BitLane::Const(true) => {
                    const_total = const_total.wrapping_add(coeff.wrapping_shl(i as u32)) & wmask;
                }
                b @ (BitLane::Pass { .. } | BitLane::AddBit { has_top: true, .. }) => {
                    match anchor[i] {
                        None => {
                            anchor[i] = Some(b);
                            bit_coeff[i] = bit_coeff[i].wrapping_add(*coeff) & wmask;
                        }
                        Some(anc) => match b.rel_to(anc) {
                            Some(false) => {
                                bit_coeff[i] = bit_coeff[i].wrapping_add(*coeff) & wmask;
                            }
                            Some(true) => {
                                const_total =
                                    const_total.wrapping_add(coeff.wrapping_shl(i as u32)) & wmask;
                                bit_coeff[i] = bit_coeff[i].wrapping_sub(*coeff) & wmask;
                            }
                            None => {
                                // Park `Pass` alongside an `AddBit` anchor for high-lane resolution.
                                let (add_b, add_c, p_b, p_c) = match (anc, b) {
                                    (BitLane::AddBit { .. }, BitLane::Pass { .. }) => {
                                        (anc, bit_coeff[i], b, *coeff)
                                    }
                                    (BitLane::Pass { .. }, BitLane::AddBit { .. }) => {
                                        (b, *coeff, anc, bit_coeff[i])
                                    }
                                    _ => return Ok(None),
                                };
                                anchor[i] = Some(add_b);
                                bit_coeff[i] = add_c;
                                has_parked_pass = true;
                                match pass_anchor[i] {
                                    None => {
                                        pass_anchor[i] = Some(p_b);
                                        pass_coeff[i] = pass_coeff[i].wrapping_add(p_c) & wmask;
                                    }
                                    Some(pa) => match p_b.rel_to(pa) {
                                        Some(false) => {
                                            pass_coeff[i] = pass_coeff[i].wrapping_add(p_c) & wmask;
                                        }
                                        Some(true) => {
                                            const_total = const_total
                                                .wrapping_add(p_c.wrapping_shl(i as u32))
                                                & wmask;
                                            pass_coeff[i] = pass_coeff[i].wrapping_sub(p_c) & wmask;
                                        }
                                        None => return Ok(None),
                                    },
                                }
                            }
                        },
                    }
                }
                BitLane::AddBit { has_top: false, .. } | BitLane::Opaque => return Ok(None),
            }
        }
    }

    // Resolve parked `Pass` terms on high partial lanes `[s..s+p)` (`s + p < w`) when their
    // combined lane coefficient `k_pass` is divisible by `2^(w - (s + p))`:
    // `k_pass * y_p == k_pass * u_p - k_pass * (c_eff << s) (mod 2^w)`.
    if has_parked_pass {
        let wu = usize::from(w);
        let mut anchor_bits = [BitLane::Opaque; 64];
        for i in 0..wu {
            if let Some(b) = anchor[i] {
                anchor_bits[i] = b;
            }
        }
        let mut s = 0usize;
        while s < wu {
            if pass_anchor[s].is_none() {
                s += 1;
                continue;
            }
            // Find the highest parked `Pass` bit within the same `<= 7`-bit partial lane.
            let mut hi_parked = s;
            for (idx, slot) in pass_anchor
                .iter()
                .enumerate()
                .take(wu.min(s + 8))
                .skip(s + 1)
            {
                if slot.is_some() {
                    hi_parked = idx;
                }
            }
            // Look back up to 7 bits for the start of the `AddBit` lane ending at `hi_parked`.
            let lane_start = (s.saturating_sub(7)..=s).find_map(|st| {
                let want_len = hi_parked - st + 1;
                if want_len < 2 || st + want_len >= wu {
                    return None;
                }
                let (p, pre_eff, c_eff, flip_mask) =
                    extract_mod_add_lane(&anchor_bits, st, w, want_len, true)?;
                (p == want_len).then_some((st, p, pre_eff, c_eff, flip_mask))
            });
            let Some((st, p, pre_eff, c_eff, flip_mask)) = lane_start else {
                return Ok(None);
            };
            let rem = wu - (st + p);
            if rem == 0 || rem > 8 {
                return Ok(None);
            }
            // Re-align every `Pass` bit in `st..st+p` onto `y_p = (base ^ pre_eff)[st..st+p]`.
            let even_mask = (1u64 << rem) - 1;
            let mut lane_pc = [0u64; 8];
            let mut k_cand: Option<u64> = None;
            // First find `k_cand` from the lowest parked bit in `st..st+p` (widest modulus).
            for (j, slot) in lane_pc.iter_mut().enumerate().take(p) {
                let idx = st + j;
                let Some(BitLane::Pass {
                    src_bit,
                    flip0,
                    flip1,
                }) = pass_anchor[idx]
                else {
                    continue;
                };
                if usize::from(src_bit) != idx || flip0 != flip1 {
                    return Ok(None);
                }
                let want = ((pre_eff >> j) & 1) != 0;
                let mut pc = pass_coeff[idx] & wmask;
                if flip0 != want {
                    const_total = const_total.wrapping_add(pc.wrapping_shl(idx as u32)) & wmask;
                    pc = pc.wrapping_neg() & wmask;
                }
                *slot = pc;
                if k_cand.is_none() {
                    k_cand = Some(pc);
                }
            }
            let Some(k_pass) = k_cand else {
                return Ok(None);
            };
            if (k_pass & even_mask) != 0 {
                return Ok(None);
            }
            // Add `0 == k_pass * (u_p - c_eff - y_p) (mod 2^w)`:
            // - on parked bits, `-k_pass * y_p[j]` cancels `lane_pc[j] * y_p[j]`;
            // - on unparked bits (`anchor[idx]` is `Pass`), `-k_pass * y_p[j]` folds into `bit_coeff`;
            // - `+k_pass * u_p[j]` adds `+k_pass` to `bit_coeff[idx]` when `flip_mask[j] == 0`,
            //   or `+k_pass * (1 - anchor[idx])` when `flip_mask[j] == 1`.
            let mut extra_from_anchor = [0u64; 8];
            let mut extra_const = 0u64;
            for j in 0..p {
                let idx = st + j;
                if pass_anchor[idx].is_some() {
                    if ((lane_pc[j].wrapping_sub(k_pass)).wrapping_shl(idx as u32) & wmask) != 0 {
                        return Ok(None);
                    }
                } else {
                    let BitLane::Pass {
                        src_bit,
                        flip0,
                        flip1,
                    } = anchor_bits[idx]
                    else {
                        return Ok(None);
                    };
                    if usize::from(src_bit) != idx || flip0 != flip1 {
                        return Ok(None);
                    }
                    let want = ((pre_eff >> j) & 1) != 0;
                    if flip0 == want {
                        extra_from_anchor[j] = k_pass.wrapping_neg() & wmask;
                    } else {
                        extra_from_anchor[j] = k_pass;
                        extra_const =
                            extra_const.wrapping_sub(k_pass.wrapping_shl(idx as u32)) & wmask;
                    }
                }
            }
            for (j, &extra_c) in extra_from_anchor.iter().enumerate().take(p) {
                let idx = st + j;
                let (add_c, add_k) = if ((flip_mask >> j) & 1) == 0 {
                    (k_pass, 0u64)
                } else {
                    (
                        k_pass.wrapping_neg() & wmask,
                        k_pass.wrapping_shl(idx as u32),
                    )
                };
                bit_coeff[idx] = bit_coeff[idx].wrapping_add(extra_c).wrapping_add(add_c) & wmask;
                extra_const = extra_const.wrapping_add(add_k) & wmask;
                pass_anchor[idx] = None;
                pass_coeff[idx] = 0;
            }
            const_total = const_total
                .wrapping_add(extra_const)
                .wrapping_sub(k_pass.wrapping_mul(c_eff.wrapping_shl(st as u32)))
                & wmask;
            s = st + p;
        }
        if pass_anchor.iter().any(Option::is_some) {
            return Ok(None);
        }
    }

    let vanishes_i = |c: u64, i: usize| -> bool { (c.wrapping_shl(i as u32) & wmask) == 0 };
    let first_live = (0..usize::from(w)).find(|&i| !vanishes_i(bit_coeff[i], i));
    let Some(first_i) = first_live else {
        // Pure constant!
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| cx.mk_const_u64(w, const_total & wmask))?;
        return super::finish(r, cx, PassKind::LinearMba, n, e, before, &[], Fin::FINAL).map(Some);
    };

    type LaneCand = ((u8, u8, u8), u64, u64, u64);
    let c0 = bit_coeff[first_i] & wmask;
    let cands = [1u64, wmask, c0, c0.wrapping_neg() & wmask];
    let mut best: Option<LaneCand> = None;
    for k_cand in cands {
        if k_cand == 0 {
            continue;
        }
        let mut live_mask = 0u64;
        let mut neg_mask = 0u64;
        let mut ok = true;
        for (i, &bc) in bit_coeff.iter().enumerate().take(usize::from(w)) {
            if vanishes_i(bc, i) {
                continue;
            }
            if vanishes_i(bc.wrapping_sub(k_cand), i) {
                live_mask |= 1u64 << i;
            } else if vanishes_i(bc.wrapping_add(k_cand), i) {
                live_mask |= 1u64 << i;
                neg_mask |= 1u64 << i;
            } else {
                ok = false;
                break;
            }
        }
        if !ok || live_mask == 0 {
            continue;
        }
        let non_unit = u8::from(k_cand != 1 && k_cand != wmask);
        let is_neg = u8::from(k_cand == wmask);
        let has_xor = u8::from(neg_mask != 0);
        let score = (non_unit, is_neg, has_xor);
        if best.is_none_or(|b| score < b.0) {
            best = Some((score, k_cand, live_mask, neg_mask));
        }
    }
    let Some((_, k_cand, live_mask, neg_mask)) = best else {
        return Ok(None);
    };
    let const_out = const_total.wrapping_sub(k_cand.wrapping_mul(neg_mask)) & wmask;

    // Mask `anchor` down to `live_mask` bits only.
    let mut live_anchor: [Option<BitLane>; 64] = [None; 64];
    for i in 0..usize::from(w) {
        if ((live_mask >> i) & 1) != 0 {
            live_anchor[i] = anchor[i];
        }
    }

    // Prefer reusing an existing node in `memo` (e.g. `%2` in `7ca`/`77c`) that already matches
    // `live_anchor` bit-for-bit up to a constant XOR mask `flip_e`.
    let mut existing_match: Option<(u32, u64, u32)> = None;
    for (&cand_id, cand_sig) in &memo {
        if cx.wid(cand_id) != w || cand_sig.base != Some(base) {
            continue;
        }
        let swap = match (common_cond, cand_sig.cond) {
            (None, None) | (Some(_), None) => false,
            (Some(c1), Some(c2)) if c1 == c2 => false,
            (Some(c1), Some(c2)) if complementary_conds(cx, c1, c2) => true,
            _ => continue,
        };
        let mut flip_e = 0u64;
        let mut matched = true;
        for (i, slot) in live_anchor.iter().enumerate().take(usize::from(w)) {
            let Some(want) = *slot else { continue };
            let got = if swap {
                cand_sig.bits[i].swap_cond()
            } else {
                cand_sig.bits[i]
            };
            match got.rel_to(want) {
                Some(false) => {}
                Some(true) => flip_e |= 1u64 << i,
                None => {
                    matched = false;
                    break;
                }
            }
        }
        if matched {
            let tree = cx.meta[cand_id as usize].tree;
            if existing_match.is_none_or(|(_, _, best_tree)| tree < best_tree) {
                existing_match = Some((cand_id, flip_e, tree));
            }
        }
    }

    let before = cx.len() as u32;
    let mut stops: Vec<u32> = Vec::new();
    let (anchor_node, flip_anchor) = if let Some((eid, flip_e, _)) = existing_match {
        if !cx.is_const(eid) {
            stops.push(eid);
        }
        (eid, flip_e)
    } else {
        let Some((swar_id, flip_out, reused_u)) =
            emit_swar_from_anchor(r, cx, w, base, common_cond, &live_anchor, Some(&memo))?
        else {
            super::discard(r, cx, before);
            return Ok(None);
        };
        if let Some(u) = reused_u {
            if u < before && !cx.is_const(u) {
                stops.push(u);
            }
        } else {
            if base < before && !cx.is_const(base) {
                stops.push(base);
            }
            if let Some(c) = common_cond
                && c < before
                && !cx.is_const(c)
            {
                stops.push(c);
            }
        }
        (swar_id, flip_out)
    };

    let disjoint_const = k_cand == 1 && (const_out & live_mask) == 0;
    let final_xor = ((neg_mask ^ (flip_anchor & live_mask)) & live_mask)
        | if disjoint_const { const_out } else { 0 };
    let emit_const = if disjoint_const { 0 } else { const_out };
    let core = r.build(cx, |cx| {
        let masked = if live_mask == wmask {
            anchor_node
        } else {
            let mk = cx.mk_const_u64(w, live_mask)?;
            cx.c_bin(BinOp::And, anchor_node, mk)?
        };
        if final_xor == 0 {
            Ok(masked)
        } else if final_xor == wmask {
            cx.c_un(UnOp::Not, masked)
        } else {
            let xk = cx.mk_const_u64(w, final_xor)?;
            cx.c_bin(BinOp::Xor, masked, xk)
        }
    })?;
    let width = cx.width_of(n);
    let e = linear::emit(
        r,
        cx,
        &linear::Form::of(
            BitVec::wrapping_from_u64(width, emit_const),
            &[(core, BitVec::wrapping_from_u64(width, k_cand))],
        ),
    )?;
    if e == n {
        super::discard(r, cx, before);
        return Ok(None);
    }
    super::finish(r, cx, PassKind::LinearMba, n, e, before, &stops, Fin::FINAL).map(Some)
}

/// `(var, and_mask, xor_mask, coeff, var_kz)` residual term from [`masked_linear_form`].
/// Represents `coeff * ((var & and_mask) ^ xor_mask)` where `var & var_kz == 0`.
type MaskedResidual = (u32, BitVec, BitVec, BitVec, BitVec);

/// [`masked_linear_form`]'s answer: `(constant, affine_terms, masked_terms, stop_atoms, orig_terms, fin)`.
type MaskedForm = (
    BitVec,
    Vec<(u32, BitVec)>,
    Vec<MaskedResidual>,
    Vec<u32>,
    usize,
    Fin,
);

/// Materializes `masked` residuals into `affine_terms`, coalescing same-coefficient groups whose
/// effective supports `((and_mask & !var_kz) | xor_mask)` are pairwise bit-disjoint via
/// `((v1 & am1) ^ xm1) + ((v2 & am2) ^ xm2) == ((v1 & am1) | (v2 & am2)) ^ (xm1 | xm2)`.
fn emit_masked_residuals(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    masked: Vec<MaskedResidual>,
    affine_terms: &mut Vec<(u32, BitVec)>,
) -> Result<(), Stop> {
    let mut used = vec![false; masked.len()];
    for i in 0..masked.len() {
        if used[i] {
            continue;
        }
        used[i] = true;
        let (v0, am0, xm0, coeff, kz0) = masked[i];
        let supp = |am: &BitVec, xm: &BitVec, kz: &BitVec| -> BitVec {
            let nkz = BitVec::un_unchecked(UnOp::Not, kz);
            BitVec::bin_unchecked(BinOp::Or, &BitVec::bin_unchecked(BinOp::And, am, &nkz), xm)
        };
        let mut acc_supp = supp(&am0, &xm0, &kz0);
        let mut group: Vec<(u32, BitVec, BitVec)> = vec![(v0, am0, xm0)];
        for j in (i + 1)..masked.len() {
            if used[j] || masked[j].3 != coeff {
                continue;
            }
            let (vj, amj, xmj, _, kzj) = masked[j];
            let sj = supp(&amj, &xmj, &kzj);
            if BitVec::bin_unchecked(BinOp::And, &acc_supp, &sj).is_zero() {
                used[j] = true;
                acc_supp = BitVec::bin_unchecked(BinOp::Or, &acc_supp, &sj);
                group.push((vj, amj, xmj));
            }
        }
        let term = r.build(cx, |cx| {
            let mut or_acc: Option<u32> = None;
            let mut xm_acc = BitVec::zero(coeff.width());
            for (v, am, xm) in group {
                let part = if am.is_ones() {
                    v
                } else {
                    let mk = cx.mk_const(&am)?;
                    cx.c_bin(BinOp::And, v, mk)?
                };
                or_acc = Some(match or_acc {
                    None => part,
                    Some(prev) => cx.c_bin(BinOp::Or, prev, part)?,
                });
                xm_acc = BitVec::bin_unchecked(BinOp::Or, &xm_acc, &xm);
            }
            let base = or_acc.unwrap();
            if xm_acc.is_zero() {
                Ok(base)
            } else if xm_acc.is_ones() {
                cx.c_un(UnOp::Not, base)
            } else {
                let xk = cx.mk_const(&xm_acc)?;
                cx.c_bin(BinOp::Xor, base, xk)
            }
        })?;
        affine_terms.push((term, coeff));
    }
    Ok(())
}

fn narrow_to_wide(cx: &Context, id: u32, wb: u16) -> Option<u32> {
    let n = cx.node(id);
    if n.op == OpCode::Extract && n.b == 0 && cx.wid(n.a) == wb {
        return Some(n.a);
    }
    cx.find(&crate::expr::Node::new(OpCode::Zext, wb, id, 0, 0))
}

fn can_widen_zext_bitwise(cx: &Context, id: u32, wb: u16, depth: u8) -> bool {
    if cx.const_val(id).is_some() {
        return true;
    }
    let n = cx.node(id);
    if is_bitwise(n.op) && depth > 0 {
        return n
            .children()
            .all(|c| can_widen_zext_bitwise(cx, c, wb, depth - 1));
    }
    narrow_to_wide(cx, id, wb).is_some()
}

/// The constant, affine, or masked-linear form [`solve_masked_linear_mba`] reads off the sum `n`,
/// valid on its low `k` bits (`k == width` for exact equality).
/// Constant masks are read on their low `k` bits only, so a sum whose constants the demanded
/// pass narrowed to a prefix still partitions into a few uniform classes there.
fn masked_linear_form(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    k: u16,
) -> Result<Option<MaskedForm>, Stop> {
    const MAX_MASKED_VARS: usize = 4;
    const MAX_MASKED_PARTS: usize = 64;
    const MAX_MASKED_RESIDUALS: usize = 4;

    if !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) || k == 0 || k > cx.wid(n) {
        return Ok(None);
    }
    let max_masked_nodes: usize = if k < cx.wid(n) { 256 } else { 1024 };
    let Some((mut bias, mut terms)) = flatten_top_linear(cx, n) else {
        return Ok(None);
    };
    let mut form_fin = Fin::FINAL;
    // Peel carry-free (`a ^ b == a + b`) and borrow-free (`a ^ b == a - b` / `b - a`) `Xor`
    // wrappers around an inner `Add`/`Sub` so obfuscated expressions such as
    // `((C - (~p & (w & 0xc0 ^ K))) ^ (w & 0x20)) - (p & ~K)` flatten into one additive spine.
    for _ in 0..4 {
        let mut expanded = false;
        let mut next_terms: Vec<(u32, BitVec)> = Vec::with_capacity(terms.len() + 2);
        for (t_id, coeff) in terms {
            let tn = cx.node(t_id);
            if !expanded && tn.op == OpCode::Xor {
                let a_add = matches!(cx.node(tn.a).op, OpCode::Add | OpCode::Sub);
                let b_add = matches!(cx.node(tn.b).op, OpCode::Add | OpCode::Sub);
                let pair = if a_add && !b_add {
                    Some((tn.a, tn.b))
                } else if b_add && !a_add {
                    Some((tn.b, tn.a))
                } else {
                    None
                };
                if let Some((add_side, other)) = pair {
                    let (ka_opt, kfin_a) = super::known(r, cx, add_side)?;
                    let (kb_opt, kfin_b) = super::known(r, cx, other)?;
                    if let (Some(ka), Some(kb)) = (ka_opt, kb_opt) {
                        let mode =
                            if BitVec::bin_unchecked(BinOp::Or, &ka.known_zero(), &kb.known_zero())
                                .is_ones()
                            {
                                Some(0u8)
                            } else if BitVec::bin_unchecked(
                                BinOp::Or,
                                &kb.known_zero(),
                                &ka.known_one(),
                            )
                            .is_ones()
                            {
                                Some(1u8)
                            } else if BitVec::bin_unchecked(
                                BinOp::Or,
                                &ka.known_zero(),
                                &kb.known_one(),
                            )
                            .is_ones()
                            {
                                Some(2u8)
                            } else {
                                None
                            };
                        if let Some(m) = mode
                            && let Some((sub_bias, sub_terms)) = flatten_top_linear(cx, add_side)
                        {
                            let neg_coeff = BitVec::un_unchecked(UnOp::Neg, &coeff);
                            let (add_c, oth_c) = match m {
                                0 => (coeff, coeff),
                                1 => (coeff, neg_coeff),
                                _ => (neg_coeff, coeff),
                            };
                            let db = BitVec::bin_unchecked(BinOp::Mul, &add_c, &sub_bias);
                            bias = BitVec::bin_unchecked(BinOp::Add, &bias, &db);
                            for (st_id, st_c) in sub_terms {
                                let sc = BitVec::bin_unchecked(BinOp::Mul, &add_c, &st_c);
                                next_terms.push((st_id, sc));
                            }
                            if let Some(ov) = cx.const_val(other) {
                                let db2 = BitVec::bin_unchecked(BinOp::Mul, &oth_c, &ov);
                                bias = BitVec::bin_unchecked(BinOp::Add, &bias, &db2);
                            } else {
                                next_terms.push((other, oth_c));
                            }
                            form_fin = form_fin.and(kfin_a).and(kfin_b);
                            expanded = true;
                            continue;
                        }
                    }
                }
            }
            next_terms.push((t_id, coeff));
        }
        terms = next_terms;
        if !expanded {
            break;
        }
    }
    if terms.len() < 2 {
        return Ok(None);
    }

    let w = cx.width_of(n);
    let wb = w.bits();
    let low = if k >= wb {
        BitVec::ones(w)
    } else {
        let sh = BitVec::wrapping_from_u64(w, u64::from(wb - k));
        BitVec::bin_unchecked(BinOp::LShr, &BitVec::ones(w), &sh)
    };
    let mut order: Vec<u32> = Vec::new();
    let mut slot_of: IdMap<u32, usize> = IdMap::default();
    let mut vars: Vec<u32> = Vec::new();
    let mut var_forms: Vec<Option<AffineForm>> = Vec::new();
    let mut var_runs: Vec<Option<Vec<super::shuffle::BitRun>>> = Vec::new();
    let mut stops: Vec<u32> = Vec::new();
    let mut var_map: IdMap<u32, (usize, bool)> = IdMap::default();
    let mut zext_masks: IdMap<u32, BitVec> = IdMap::default();
    let mut add_or_masks: IdMap<u32, BitVec> = IdMap::default();
    let mut var_kz: Vec<BitVec> = Vec::new();
    let mut var_ko: Vec<BitVec> = Vec::new();
    let mut var_hi_add: Vec<Option<(u32, u64)>> = Vec::new();
    let eff_mask = if k <= 64 { u64::MAX >> (64 - k) } else { 0 };
    let mut masks: Vec<BitVec> = Vec::new();
    fn syntactic_low_zeros(cx: &Context, id: u32, depth: u8) -> u16 {
        let w = cx.wid(id);
        if depth == 0 || w == 0 || w > 64 {
            return 0;
        }
        if let Some(v) = cx.const_val(id).and_then(|c| c.to_u64()) {
            return if v == 0 {
                w
            } else {
                (v.trailing_zeros() as u16).min(w)
            };
        }
        let nd = cx.node(id);
        match nd.op {
            OpCode::And => syntactic_low_zeros(cx, nd.a, depth - 1).max(syntactic_low_zeros(
                cx,
                nd.b,
                depth - 1,
            )),
            OpCode::Or | OpCode::Xor | OpCode::Add | OpCode::Sub => syntactic_low_zeros(
                cx,
                nd.a,
                depth - 1,
            )
            .min(syntactic_low_zeros(cx, nd.b, depth - 1)),
            OpCode::Neg => syntactic_low_zeros(cx, nd.a, depth - 1),
            OpCode::Shl => {
                let s = cx
                    .const_val(nd.b)
                    .and_then(|c| c.to_u64())
                    .map_or(0, |v| (v as u16).min(w));
                syntactic_low_zeros(cx, nd.a, depth - 1)
                    .saturating_add(s)
                    .min(w)
            }
            OpCode::Mul => syntactic_low_zeros(cx, nd.a, depth - 1)
                .saturating_add(syntactic_low_zeros(cx, nd.b, depth - 1))
                .min(w),
            OpCode::Zext => syntactic_low_zeros(cx, nd.a, depth - 1).min(w),
            _ => 0,
        }
    }
    // Unpack `(zext<wb>(extract<lo, len>(x)), coeff)` where `2^lo | coeff` into
    // `(x, Some(mask(lo, len)), coeff >>u lo)`, since `(zext(extract<lo, len>(x)) << lo)` is
    // `x & (((1 << len) - 1) << lo)`.
    let mut norm_terms: Vec<(u32, Option<BitVec>, BitVec)> = Vec::with_capacity(terms.len());
    for &(t_id, coeff) in &terms {
        let tn = cx.node(t_id);
        if tn.op == OpCode::Zext && cx.wid(t_id) == wb {
            let en = cx.node(tn.a);
            let lo_bit = en.b as u16;
            let len = en.width;
            if en.op == OpCode::Extract
                && lo_bit > 0
                && lo_bit.saturating_add(len) <= wb
                && cx.wid(en.a) == wb
            {
                let rem_sh = BitVec::wrapping_from_u64(w, u64::from(wb - lo_bit));
                if BitVec::bin_unchecked(BinOp::Shl, &coeff, &rem_sh).is_zero() {
                    let lo_sh = BitVec::wrapping_from_u64(w, u64::from(lo_bit));
                    let shifted_coeff = BitVec::bin_unchecked(BinOp::LShr, &coeff, &lo_sh);
                    let hi_sh = BitVec::wrapping_from_u64(w, u64::from(wb - len));
                    let base_m = BitVec::bin_unchecked(BinOp::LShr, &BitVec::ones(w), &hi_sh);
                    let slice_m = BitVec::bin_unchecked(BinOp::Shl, &base_m, &lo_sh);
                    let vm = BitVec::bin_unchecked(BinOp::And, &slice_m, &low);
                    if !vm.is_zero() && vm != low && !masks.contains(&vm) {
                        if masks.len() >= MAX_MASKED_PARTS {
                            return Ok(None);
                        }
                        masks.push(vm);
                    }
                    norm_terms.push((en.a, Some(slice_m), shifted_coeff));
                    continue;
                }
            }
        }
        norm_terms.push((t_id, None, coeff));
    }
    let mut stack: Vec<(u32, bool)> = Vec::new();
    for &(t_id, _, _) in &norm_terms {
        stack.push((t_id, false));
    }
    while let Some((id, expanded)) = stack.pop() {
        if expanded {
            let idx = order.len();
            if let std::collections::hash_map::Entry::Vacant(slot) = slot_of.entry(id) {
                slot.insert(idx);
                order.push(id);
            }
            continue;
        }
        if slot_of.contains_key(&id) {
            continue;
        }
        if order.len() + stack.len() > max_masked_nodes {
            return Ok(None);
        }
        if let Some(v) = cx.const_val(id) {
            let vw = if v.width() == w {
                v
            } else {
                v.zext(w).unwrap_or_else(|_| BitVec::zero(w))
            };
            let vm = BitVec::bin_unchecked(BinOp::And, &vw, &low);
            if !vm.is_zero() && vm != low && !masks.contains(&vm) {
                if masks.len() >= MAX_MASKED_PARTS {
                    return Ok(None);
                }
                masks.push(vm);
            }
            let idx = order.len();
            slot_of.insert(id, idx);
            order.push(id);
            continue;
        }
        let node = cx.node(id);
        if cx.wid(id) == wb
            && node.op == OpCode::Zext
            && cx.wid(node.a) < wb
            && is_bitwise(cx.node(node.a).op)
            && can_widen_zext_bitwise(cx, node.a, wb, 8)
        {
            let iw = cx.wid(node.a);
            let sh = BitVec::wrapping_from_u64(w, u64::from(wb - iw));
            let m_iw = BitVec::bin_unchecked(BinOp::LShr, &BitVec::ones(w), &sh);
            let vm = BitVec::bin_unchecked(BinOp::And, &m_iw, &low);
            if !vm.is_zero() && vm != low && !masks.contains(&vm) {
                if masks.len() >= MAX_MASKED_PARTS {
                    return Ok(None);
                }
                masks.push(vm);
            }
            zext_masks.insert(id, m_iw);
            stack.push((id, true));
            stack.push((node.a, false));
        } else if is_bitwise(node.op) {
            stack.push((id, true));
            for c in node.children() {
                stack.push((c, false));
            }
        } else {
            let wide_id = if cx.wid(id) == wb {
                id
            } else {
                let Some(wid) = narrow_to_wide(cx, id, wb) else {
                    return Ok(None);
                };
                wid
            };
            let mapped = if let Some(&existing) = var_map.get(&wide_id) {
                existing
            } else {
                // Split `x + K` where `x` has `tz` syntactic low zeros and `K` has both low
                // bits below `tz` and high bits at/above `tz`:
                // `x + K == (x + (K & !lowmask(tz))) | (K & lowmask(tz))`, where the high-bit
                // atom `x + hi_k` also has `tz` low zeros (and complements `(!hi_k) - x`).
                let mut split_hi: Option<(u32, u64, u64, u16)> = None;
                if wb <= 64 && k <= 64 && cx.node(wide_id).op == OpCode::Add {
                    let wn = cx.node(wide_id);
                    if let Some((x, kv)) = match (
                        cx.const_val(wn.a).and_then(|v| v.to_u64()),
                        cx.const_val(wn.b).and_then(|v| v.to_u64()),
                    ) {
                        (None, Some(kv)) => Some((wn.a, kv)),
                        (Some(kv), None) => Some((wn.b, kv)),
                        _ => None,
                    } {
                        let tz = syntactic_low_zeros(cx, x, 4);
                        if tz > 0 && tz < wb {
                            let lom = (1u64 << tz) - 1;
                            let lo_k = kv & lom;
                            let hi_k = (kv & !lom) & eff_mask;
                            if lo_k != 0 && hi_k != 0 {
                                split_hi = Some((x, hi_k, lo_k, tz));
                            }
                        }
                    }
                }
                let form = if let Some((x, hi_k, _, _)) = split_hi {
                    flatten_affine(cx, x, k).map(|(p, b)| (p, b.wrapping_add(hi_k) & eff_mask))
                } else {
                    (wb <= 64 && k <= 64)
                        .then(|| flatten_affine(cx, wide_id, k))
                        .flatten()
                };
                if let Some((_, _, lo_k, _)) = split_hi {
                    let lom_bv = BitVec::wrapping_from_u64(w, lo_k);
                    let vm = BitVec::bin_unchecked(BinOp::And, &lom_bv, &low);
                    if !vm.is_zero() && vm != low && !masks.contains(&vm) {
                        if masks.len() >= MAX_MASKED_PARTS {
                            return Ok(None);
                        }
                        masks.push(vm);
                    }
                    add_or_masks.insert(id, lom_bv);
                }
                let runs = if split_hi.is_some() {
                    None
                } else {
                    (wb <= super::shuffle::MAX_WIDTH)
                        .then(|| super::shuffle::bit_runs_of(cx, wide_id, 24))
                        .flatten()
                };
                let mut matched = None;
                if let Some((pi, bi)) = &form {
                    for (vi, existing) in var_forms.iter().enumerate() {
                        let Some((pv, bv)) = existing else { continue };
                        if pi.len() != pv.len() {
                            continue;
                        }
                        if *bi == *bv && pi == pv {
                            matched = Some((vi, false));
                            break;
                        }
                        let comp = bi.wrapping_add(*bv) & eff_mask == eff_mask
                            && pi.iter().zip(pv).all(|(&(ta, ca), &(tb, cb))| {
                                ta == tb && ca.wrapping_add(cb) & eff_mask == 0
                            });
                        if comp {
                            matched = Some((vi, true));
                            break;
                        }
                    }
                }
                if matched.is_none()
                    && let Some(ri) = &runs
                {
                    let inv_ri = super::shuffle::runs_invert(ri);
                    for (vi, existing) in var_runs.iter().enumerate() {
                        let Some(rv) = existing else { continue };
                        if ri == rv {
                            matched = Some((vi, false));
                            break;
                        }
                        if *rv == inv_ri {
                            matched = Some((vi, true));
                            break;
                        }
                    }
                }
                let m = match matched {
                    Some(m) => m,
                    None => {
                        if vars.len() >= MAX_MASKED_VARS {
                            return Ok(None);
                        }
                        let vi = vars.len();
                        vars.push(wide_id);
                        var_forms.push(form);
                        var_runs.push(runs);
                        let kz_bv = if let Some((_, _, _, tz)) = split_hi {
                            let km = BitVec::wrapping_from_u64(w, (1u64 << tz) - 1);
                            let vm = BitVec::bin_unchecked(BinOp::And, &km, &low);
                            if !vm.is_zero() && vm != low && !masks.contains(&vm) {
                                if masks.len() >= MAX_MASKED_PARTS {
                                    return Ok(None);
                                }
                                masks.push(vm);
                            }
                            km
                        } else {
                            let tz = syntactic_low_zeros(cx, wide_id, 6);
                            if tz > 0 && tz < wb && wb <= 64 {
                                let km = BitVec::wrapping_from_u64(w, (1u64 << tz) - 1);
                                let vm = BitVec::bin_unchecked(BinOp::And, &km, &low);
                                if !vm.is_zero() && vm != low && !masks.contains(&vm) {
                                    if masks.len() >= MAX_MASKED_PARTS {
                                        return Ok(None);
                                    }
                                    masks.push(vm);
                                }
                                km
                            } else {
                                BitVec::zero(w)
                            }
                        };
                        var_kz.push(kz_bv);
                        var_ko.push(BitVec::zero(w));
                        var_hi_add.push(split_hi.map(|(x, hi_k, _, _)| (x, hi_k)));
                        (vi, false)
                    }
                };
                // Propagate syntactic low-zero/low-one mask from a split `x + (hi_k | lo_k)` atom
                // onto its matched variable `vars[vi]` (known-0 if `!comp`, known-1 if `comp`).
                if let Some((_, _, _, tz)) = split_hi {
                    let (vi, comp) = m;
                    let km = BitVec::wrapping_from_u64(w, (1u64 << tz) - 1);
                    let vm = BitVec::bin_unchecked(BinOp::And, &km, &low);
                    let target = if comp {
                        &mut var_ko[vi]
                    } else {
                        &mut var_kz[vi]
                    };
                    if target.is_zero() {
                        if !vm.is_zero() && vm != low && !masks.contains(&vm) {
                            if masks.len() >= MAX_MASKED_PARTS {
                                return Ok(None);
                            }
                            masks.push(vm);
                        }
                        *target = km;
                    }
                }
                if split_hi.is_none() {
                    var_map.insert(wide_id, m);
                }
                if !stops.contains(&wide_id) {
                    stops.push(wide_id);
                }
                m
            };
            var_map.insert(id, mapped);
            let idx = order.len();
            slot_of.insert(id, idx);
            order.push(id);
        }
    }
    if vars.is_empty() || masks.is_empty() {
        return Ok(None);
    }

    let mut parts: Vec<BitVec> = vec![BitVec::ones(w)];
    for m in &masks {
        let nm = BitVec::un_unchecked(UnOp::Not, m);
        let mut next = Vec::with_capacity(parts.len() * 2);
        for p in &parts {
            let lo = BitVec::bin_unchecked(BinOp::And, p, m);
            if !lo.is_zero() {
                next.push(lo);
            }
            let hi = BitVec::bin_unchecked(BinOp::And, p, &nm);
            if !hi.is_zero() {
                next.push(hi);
            }
            if next.len() > MAX_MASKED_PARTS {
                return Ok(None);
            }
        }
        parts = next;
    }
    let rep_bits: Vec<u16> = parts
        .iter()
        .map(|p| (0..wb).find(|&b| p.bit(b) == Some(true)).unwrap_or(0))
        .collect();

    let t = vars.len();
    let corners = 1usize << t;
    let work = ((order.len() + terms.len() + parts.len()) << t) as u64;
    r.meter.charge(Counter::PassWork, work)?;

    let zero = BitVec::zero(w);
    let ones = BitVec::ones(w);
    let mut vals: Vec<BitVec> = vec![zero; order.len() * corners];
    for (idx, &id) in order.iter().enumerate() {
        let base = idx * corners;
        if let Some(v) = cx.const_val(id) {
            let vw = if v.width() == w {
                v
            } else {
                v.zext(w).unwrap_or_else(|_| BitVec::zero(w))
            };
            vals[base..base + corners].fill(vw);
            continue;
        }
        let node = cx.node(id);
        if let Some(m_iw) = zext_masks.get(&id) {
            let a_base = slot_of[&node.a] * corners;
            for c in 0..corners {
                vals[base + c] = BitVec::bin_unchecked(BinOp::And, &vals[a_base + c], m_iw);
            }
        } else if is_bitwise(node.op) {
            let a_base = slot_of[&node.a] * corners;
            match node.op {
                OpCode::Not => {
                    for c in 0..corners {
                        vals[base + c] = BitVec::un_unchecked(UnOp::Not, &vals[a_base + c]);
                    }
                }
                OpCode::And | OpCode::Or | OpCode::Xor => {
                    let bin = match node.op {
                        OpCode::And => BinOp::And,
                        OpCode::Or => BinOp::Or,
                        _ => BinOp::Xor,
                    };
                    let b_base = slot_of[&node.b] * corners;
                    for c in 0..corners {
                        vals[base + c] =
                            BitVec::bin_unchecked(bin, &vals[a_base + c], &vals[b_base + c]);
                    }
                }
                _ => unreachable!(),
            }
        } else {
            let (j, comp) = var_map[&id];
            let kz = &var_kz[j];
            let ko = &var_ko[j];
            let nkz = BitVec::un_unchecked(UnOp::Not, kz);
            let om = add_or_masks.get(&id);
            for c in 0..corners {
                let mut v = if ((c >> j) & 1) == 1 { ones } else { zero };
                if !kz.is_zero() {
                    v = BitVec::bin_unchecked(BinOp::And, &v, &nkz);
                }
                if !ko.is_zero() {
                    v = BitVec::bin_unchecked(BinOp::Or, &v, ko);
                }
                if comp {
                    v = BitVec::un_unchecked(UnOp::Not, &v);
                }
                if let Some(m) = om {
                    v = BitVec::bin_unchecked(BinOp::Or, &v, m);
                }
                vals[base + c] = v;
            }
        }
    }

    let mut acc: Vec<BitVec> = vec![zero; parts.len() * corners];
    for &(t_id, ref opt_mask, coeff) in &norm_terms {
        let t_base = slot_of[&t_id] * corners;
        for (p, &rep_bit) in rep_bits.iter().enumerate() {
            if opt_mask
                .as_ref()
                .is_some_and(|m| m.bit(rep_bit) != Some(true))
            {
                continue;
            }
            let mut mu = [0i32; 1 << MAX_MASKED_VARS];
            for c in 0..corners {
                mu[c] = i32::from(vals[t_base + c].bit(rep_bit) == Some(true));
            }
            for bit in 0..t {
                let step = 1usize << bit;
                for s in 0..corners {
                    if s & step != 0 {
                        mu[s] -= mu[s ^ step];
                    }
                }
            }
            let p_base = p * corners;
            for (s, &m_i) in mu.iter().enumerate().take(corners) {
                if m_i == 0 {
                    continue;
                }
                let m_bv = if m_i > 0 {
                    BitVec::wrapping_from_u64(w, m_i as u64)
                } else {
                    let pos = BitVec::wrapping_from_u64(w, (-m_i) as u64);
                    BitVec::un_unchecked(UnOp::Neg, &pos)
                };
                let delta = BitVec::bin_unchecked(BinOp::Mul, &coeff, &m_bv);
                acc[p_base + s] = BitVec::bin_unchecked(BinOp::Add, &acc[p_base + s], &delta);
            }
        }
    }

    // `c · 2^tz ≡ 0 (mod 2^k)`.
    let vanishes = |c: &BitVec, tz: u16| -> bool {
        let shift = u32::from(tz) + u32::from(wb - k);
        if shift >= u32::from(wb) {
            true
        } else if shift == 0 {
            c.is_zero()
        } else {
            let sh = BitVec::wrapping_from_u64(w, u64::from(shift));
            BitVec::bin_unchecked(BinOp::Shl, c, &sh).is_zero()
        }
    };
    for (p, &tz) in rep_bits.iter().enumerate() {
        let p_base = p * corners;
        for s in 1..corners {
            if (s as u32).count_ones() >= 2 && !vanishes(&acc[p_base + s], tz) {
                return Ok(None);
            }
        }
    }

    // Partition covering bit 0 has `rep_bits[p0] == 0` (exact mod 2^W).
    let p0 = rep_bits.iter().position(|&b| b == 0).unwrap_or(0);
    let one = BitVec::one(w);
    let mut const_part = bias;
    let mut affine_terms: Vec<(u32, BitVec)> = Vec::new();
    let mut masked_terms: Vec<MaskedResidual> = Vec::new();
    for (j, &var) in vars.iter().enumerate() {
        let s = 1usize << j;
        let k_p0 = acc[p0 * corners + s];
        let mut all_match = true;
        for (p, &tz) in rep_bits.iter().enumerate() {
            let diff = BitVec::bin_unchecked(BinOp::Sub, &acc[p * corners + s], &k_p0);
            if !vanishes(&diff, tz) {
                all_match = false;
                break;
            }
        }
        if all_match {
            if !k_p0.is_zero() {
                affine_terms.push((var, k_p0));
            }
            continue;
        }
        // Try folding single-variable fixed bits into `const_part` first.
        let mut folded_by_known = false;
        if vars.len() == 1
            && var_hi_add[j].is_none()
            && let (Some(bits), fin) = super::known(r, cx, var)?
            && fin.rel.is_none()
        {
            let unknown = bits.unknown_mask();
            let known_one = bits.known_one();
            let mut extra = zero;
            let mut ok = true;
            for (p, &tz) in rep_bits.iter().enumerate() {
                let diff = &acc[p * corners + s];
                if !vanishes(diff, tz) {
                    let free = BitVec::bin_unchecked(BinOp::And, &unknown, &parts[p]);
                    if !vanishes(diff, crate::facts::known::trailing_zeros(&free) as u16) {
                        ok = false;
                        break;
                    }
                    let on = BitVec::bin_unchecked(BinOp::And, &known_one, &parts[p]);
                    let term = BitVec::bin_unchecked(BinOp::Mul, diff, &on);
                    extra = BitVec::bin_unchecked(BinOp::Add, &extra, &term);
                }
            }
            if ok {
                const_part = BitVec::bin_unchecked(BinOp::Add, &const_part, &extra);
                folded_by_known = true;
            }
        }
        if folded_by_known {
            continue;
        }
        if k < wb {
            return Ok(None);
        }
        // Evaluate candidate base coefficients `cand_k` (starting with `0`, then every distinct
        // partition coefficient) to minimize emitted terms. Whenever any partition is dead
        // (`acc[p, s] == 0`), `cand_k = 0` strictly beats any non-zero anchor (avoiding invented
        // `var * C - (var & M_dead) * C` cancellation pairs); when all partitions are live,
        // a non-zero anchor absorbs one mask or collapses two opposite-sign classes into one XOR.
        let rem_slots = MAX_MASKED_RESIDUALS.saturating_sub(masked_terms.len());
        if rem_slots == 0 {
            return Ok(None);
        }
        let kz_j = var_kz[j];
        let nkz_j = BitVec::un_unchecked(UnOp::Not, &kz_j);
        let mut cands: Vec<BitVec> = Vec::with_capacity(parts.len() + 1);
        cands.push(zero);
        for p in 0..parts.len() {
            if !kz_j.is_zero() && BitVec::bin_unchecked(BinOp::And, &parts[p], &nkz_j).is_zero() {
                continue;
            }
            let ck = acc[p * corners + s];
            if !cands.contains(&ck) {
                cands.push(ck);
            }
        }
        #[derive(Clone, Copy)]
        enum ResidualKind {
            Plain,
            FullXor,
            MaskedXor,
        }
        type AnchorPlan = (
            (usize, usize, u8, u32),
            BitVec,
            Vec<(BitVec, BitVec, u16)>,
            ResidualKind,
        );
        let mut best: Option<AnchorPlan> = None;
        for cand_k in cands {
            let mut classes: Vec<(BitVec, BitVec, u16)> = Vec::new();
            let mut overflow = false;
            for (p, &tz) in rep_bits.iter().enumerate() {
                // On bits proved zero for `var`, `cand_k * (var & parts[p]) == 0` identically,
                // so any `cand_k` matches `acc[p, s] == 0` without introducing a residual class.
                if !kz_j.is_zero() && BitVec::bin_unchecked(BinOp::And, &parts[p], &nkz_j).is_zero()
                {
                    continue;
                }
                let diff = BitVec::bin_unchecked(BinOp::Sub, &acc[p * corners + s], &cand_k);
                if vanishes(&diff, tz) {
                    continue;
                }
                if let Some(found) = classes.iter_mut().find(|(_, dc, min_tz)| {
                    let cmp_tz = (*min_tz).min(tz);
                    let delta = BitVec::bin_unchecked(BinOp::Sub, &diff, dc);
                    vanishes(&delta, cmp_tz)
                }) {
                    found.0 = BitVec::bin_unchecked(BinOp::Or, &found.0, &parts[p]);
                    if tz < found.2 {
                        found.1 = diff;
                        found.2 = tz;
                    }
                } else {
                    if classes.len() >= rem_slots.max(2) {
                        overflow = true;
                        break;
                    }
                    classes.push((parts[p], diff, tz));
                }
            }
            if overflow {
                continue;
            }
            // Single-class XOR identity:
            // `cand_k * var + (-2 * cand_k) * (var & M) == cand_k * (var ^ M) - cand_k * M`.
            let is_full_xor = classes.len() == 1 && !cand_k.is_zero() && {
                let (_, diff_m, tz_m) = classes[0];
                let two_k = BitVec::bin_unchecked(BinOp::Add, &cand_k, &cand_k);
                let sum_check = BitVec::bin_unchecked(BinOp::Add, &diff_m, &two_k);
                vanishes(&sum_check, tz_m)
            };
            // Opposite-sign masked XOR identity:
            // `k * (var & M_pos) - k * (var & M_neg) == k * ((var & (M_pos | M_neg)) ^ M_neg) - k * M_neg`.
            let is_masked_xor = !is_full_xor && cand_k.is_zero() && classes.len() == 2 && {
                let (_, d0, tz0) = classes[0];
                let (_, d1, tz1) = classes[1];
                let sum_d = BitVec::bin_unchecked(BinOp::Add, &d0, &d1);
                vanishes(&sum_d, tz0.min(tz1))
            };
            if !is_full_xor && !is_masked_xor && classes.len() > rem_slots {
                continue;
            }
            let (kind, score) = if is_full_xor {
                let non_pos_one = u8::from(cand_k != one);
                (ResidualKind::FullXor, (1usize, 1usize, non_pos_one, 0u32))
            } else if is_masked_xor {
                let (_, d0, _) = classes[0];
                let (_, d1, _) = classes[1];
                let non_unit = u8::from(d0 != one && d1 != one);
                (ResidualKind::MaskedXor, (1usize, 1usize, non_unit, 1u32))
            } else {
                let total_terms = usize::from(!cand_k.is_zero()) + classes.len();
                let mask_count = classes.len();
                let non_unit = u8::from(!cand_k.is_zero() && cand_k != one && cand_k != ones);
                let res_pop: u32 = classes
                    .iter()
                    .map(|(m, _, _)| m.limbs().iter().map(|l| l.count_ones()).sum::<u32>())
                    .sum();
                (
                    ResidualKind::Plain,
                    (total_terms, mask_count, non_unit, res_pop),
                )
            };
            if best.as_ref().is_none_or(|b| score < b.0) {
                best = Some((score, cand_k, classes, kind));
            }
        }
        let Some((_, k_j, classes, kind)) = best else {
            return Ok(None);
        };
        match kind {
            ResidualKind::FullXor => {
                let (mask_m, _, _) = classes[0];
                let neg_k = BitVec::un_unchecked(UnOp::Neg, &k_j);
                if neg_k < k_j {
                    let inv_m = BitVec::un_unchecked(UnOp::Not, &mask_m);
                    let m_plus_1 = BitVec::bin_unchecked(BinOp::Add, &mask_m, &one);
                    let adj = BitVec::bin_unchecked(BinOp::Mul, &neg_k, &m_plus_1);
                    const_part = BitVec::bin_unchecked(BinOp::Add, &const_part, &adj);
                    masked_terms.push((var, ones, inv_m, neg_k, kz_j));
                } else {
                    let km = BitVec::bin_unchecked(BinOp::Mul, &k_j, &mask_m);
                    const_part = BitVec::bin_unchecked(BinOp::Sub, &const_part, &km);
                    masked_terms.push((var, ones, mask_m, k_j, kz_j));
                }
                continue;
            }
            ResidualKind::MaskedXor => {
                let (m0, d0, _) = classes[0];
                let (m1, d1, _) = classes[1];
                let (m_pos, m_neg, k_use) = if d0 == one || (d1 != one && d0 < d1) {
                    (m0, m1, d0)
                } else {
                    (m1, m0, d1)
                };
                let m_union = BitVec::bin_unchecked(BinOp::Or, &m_pos, &m_neg);
                let km = BitVec::bin_unchecked(BinOp::Mul, &k_use, &m_neg);
                const_part = BitVec::bin_unchecked(BinOp::Sub, &const_part, &km);
                masked_terms.push((var, m_union, m_neg, k_use, kz_j));
                continue;
            }
            ResidualKind::Plain => {}
        }
        if !k_j.is_zero() {
            if !kz_j.is_zero() && classes.is_empty() {
                masked_terms.push((var, ones, zero, k_j, kz_j));
            } else {
                affine_terms.push((var, k_j));
            }
        }
        for (mask_m, diff_m, _) in classes {
            masked_terms.push((var, mask_m, zero, diff_m, kz_j));
        }
    }

    for (p, mask) in parts.iter().enumerate() {
        let c0 = &acc[p * corners];
        if !c0.is_zero() {
            let term = BitVec::bin_unchecked(BinOp::Mul, c0, mask);
            const_part = BitVec::bin_unchecked(BinOp::Add, &const_part, &term);
        }
    }

    if !masked_terms.is_empty() && masks.len() < 2 {
        return Ok(None);
    }

    // Materialize `x + hi_k` only for split-add variables that actually survived into the output.
    if var_hi_add.iter().any(Option::is_some) {
        let mut repl: IdMap<u32, u32> = IdMap::default();
        for (j, &orig_var) in vars.iter().enumerate() {
            let Some((x, hi_k)) = var_hi_add[j] else {
                continue;
            };
            let used = affine_terms.iter().any(|&(v, _)| v == orig_var)
                || masked_terms.iter().any(|&(v, _, _, _, _)| v == orig_var);
            if !used {
                continue;
            }
            let built = r.build(cx, |cx| {
                let hk = cx.mk_const_u64(wb, hi_k)?;
                cx.c_bin(BinOp::Add, x, hk)
            })?;
            repl.insert(orig_var, built);
            if !stops.contains(&x) {
                stops.push(x);
            }
        }
        if !repl.is_empty() {
            for (v, _) in &mut affine_terms {
                if let Some(&nv) = repl.get(v) {
                    *v = nv;
                }
            }
            for (v, _, _, _, _) in &mut masked_terms {
                if let Some(&nv) = repl.get(v) {
                    *v = nv;
                }
            }
        }
    }

    Ok(Some((
        const_part,
        affine_terms,
        masked_terms,
        stops,
        terms.len(),
        form_fin,
    )))
}

/// At a comparison root the two operands can each be hard to normalize even
/// though all their variable terms cancel in the difference. Prove a constant
/// difference directly, before rewriting either side loses the common terms.
/// Only a proof in the operand ring decides equality. Failure (including a
/// work cap) leaves the ordinary bottom-up walk available.
pub(in crate::engine) fn comparison(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Step, Stop> {
    let node = cx.node(n);
    let (a, b, eq) = (node.a, node.b, node.op == OpCode::Eq);
    let kind = PassKind::LinearMba;
    let cap = (r.meter.left_in(|b| b.pass_work) / 8).min(1 << 15);
    if !(2..=64).contains(&cx.wid(a)) || cap < 128 || r.quarantined_passes.contains(&kind) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let before = cx.len() as u32;
    // Avoid allocating a synthetic subtraction against a literal. In
    // particular, peeling an outer mask works directly on the original DAG.
    let (term, expected) = match (cx.const_val(a), cx.const_val(b)) {
        (Some(c), _) => (b, c.limbs()[0]),
        (_, Some(c)) => (a, c.limbs()[0]),
        _ => {
            // Unsigned comparisons on just one side often encode limb carries.
            // The signature treats them as independent atoms with no matching
            // terms to cancel. Let the word pass recover the product first.
            let carries =
                |id: u32| cx.meta[id as usize].ops & (bit(OpCode::Ult) | bit(OpCode::Ule)) != 0;
            if carries(a) != carries(b) {
                return Ok(Step::Normal(Fin::FINAL));
            }
            (r.build(cx, |cx| cx.c_bin(BinOp::Sub, a, b))?, 0)
        }
    };
    count(r).calls += 1;
    let cfg = super::bitpos_mba::LinearConfig::default()
        .with_max_work(cap)
        .with_max_nodes(1024);
    let value = bitpos_constant(r, cx, term, &cfg, &mut 0, &mut 0);
    super::discard(r, cx, before);
    let Some(value) = value? else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        cx.mk_const_u64(1, u64::from(eq == (value == expected)))
    })?;
    super::finish(r, cx, kind, n, e, before, &[], Fin::FINAL)
}

/// Charge direct constant proofs as they run. The caller charges any other signature work
/// at the end of the candidate, excluding the units already paid here.
pub(super) fn bitpos_constant(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    n: u32,
    cfg: &super::bitpos_mba::LinearConfig,
    work: &mut u64,
    charged: &mut u64,
) -> Result<Option<u64>, Stop> {
    let before = *work;
    let mut stop = None;
    let result = super::bitpos_mba::prove_linear_constant_with(
        cx,
        n,
        cfg,
        &mut r.linear_mba.bitpos,
        work,
        &mut |units| {
            if stop.is_none() {
                stop = r.meter.charge(Counter::PassWork, units).err();
            }
            stop.is_none()
        },
    );
    *charged += *work - before;
    match stop {
        Some(why) => Err(why.into()),
        None => Ok(result),
    }
}

/// Runs bit-position arbitrary-mask linear MBA proving, normalization, `mba_mul_mod`, and
/// `xorsum` completion on `n`, committing only when strictly smaller (or a constant).
fn solve_bitpos_mba(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    max_sig_work: Option<u64>,
    allow_tie: bool,
) -> Result<Option<Step>, Stop> {
    let w = cx.wid(n);
    if w == 0 || w > 64 {
        return Ok(None);
    }
    let op = cx.node(n).op;
    let is_mul = op == OpCode::Mul;
    let is_sum_root = matches!(op, OpCode::Add | OpCode::Sub)
        || (op == OpCode::Not && matches!(cx.node(cx.node(n).a).op, OpCode::Add | OpCode::Sub));
    if !is_mul && !is_sum_root {
        return Ok(None);
    }
    // Only run on the top of an `Add`/`Sub` chain (never every partial prefix link).
    if matches!(op, OpCode::Add | OpCode::Sub)
        && r.chain_parent
            .get(&n)
            .is_some_and(|&p| matches!(cx.node(p).op, OpCode::Add | OpCode::Sub | OpCode::Neg))
    {
        return Ok(None);
    }
    if r.linear_mba.bitpos_none.contains(&n) {
        return Ok(None);
    }
    let cap_max = if allow_tie { 1 << 15 } else { 1 << 14 };
    let cap = (r.meter.left_in(|b| b.pass_work) / 32)
        .min(max_sig_work.unwrap_or(cap_max))
        .min(cap_max);
    if cap < 64 {
        return Ok(None);
    }
    let bcfg = super::bitpos_mba::LinearConfig::default()
        .with_max_work(cap)
        .with_xorsum(false);
    // Reserve at least half of `cap` for normalization so a non-constant large sum never
    // starves `normalize_linear_mod_engine` in `bitpos_constant`.
    let bcfg_const = bcfg.with_max_work((cap / 2).max(64));
    let before = cx.len() as u32;
    let mut work = 0u64;
    let mut charged = 0;
    r.linear_mba.bitpos.proof_cut = false;
    let cand: Option<u32> = if is_mul {
        super::bitpos_mba::simplify_mul_mod_engine(
            cx,
            n,
            &bcfg,
            &mut r.linear_mba.bitpos,
            &mut work,
        )
        .map_err(Stop::Error)?
    } else if let Some(v) = bitpos_constant(r, cx, n, &bcfg_const, &mut work, &mut charged)? {
        Some(r.build(cx, |cx| cx.mk_const_u64(w, v))?)
    } else {
        let mut c = super::bitpos_mba::normalize_linear_mod_engine(
            cx,
            n,
            w,
            &bcfg,
            &mut r.linear_mba.bitpos,
            &mut work,
        )
        .map_err(Stop::Error)?;
        if c.is_none()
            && matches!(op, OpCode::Add | OpCode::Sub)
            && work < cap
            && let Some(completed) = super::bitpos_mba::complete_xorsum_engine(
                cx,
                n,
                &bcfg,
                &mut r.linear_mba.bitpos,
                &mut work,
            )
            .map_err(Stop::Error)?
        {
            c = if let Some(v) = bitpos_constant(r, cx, completed, &bcfg, &mut work, &mut charged)?
            {
                Some(r.build(cx, |cx| cx.mk_const_u64(w, v))?)
            } else {
                super::bitpos_mba::normalize_linear_mod_engine(
                    cx,
                    completed,
                    w,
                    &bcfg,
                    &mut r.linear_mba.bitpos,
                    &mut work,
                )
                .map_err(Stop::Error)?
                .or(Some(completed))
            };
        }
        c
    };
    r.meter.charge(Counter::PassWork, work - charged)?;
    let Some(e) = cand.filter(|&e| e != n) else {
        if work < cap && !r.linear_mba.bitpos.proof_cut {
            r.linear_mba.bitpos_none.insert(n);
        }
        super::discard(r, cx, before);
        return Ok(None);
    };
    super::discard_but(r, cx, before, e);
    let mut stops = Vec::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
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
    let tree = |i: u32| cx.meta[i as usize].tree;
    let tie = allow_tie && tree(n) != u32::MAX && tree(e) < tree(n);
    match finish_with(
        r,
        cx,
        PassKind::LinearMba,
        n,
        e,
        before,
        &stops,
        Fin::FINAL,
        tie,
    )? {
        Step::Normal(_) => Ok(None),
        step => Ok(Some(step)),
    }
}

/// Cheap bounded check whether an `Add`/`Sub`/`Not(Add|Sub)` root contains a bit-position MBA
/// candidate that `solve_bitpos_mba` can normalize when uniform-mask `linear_mba` returned
/// `!reg.mixed`:
/// - any constant-mask `pext`/`pdep` term, OR
/// - at least 2 non-constant linear addends with either:
///   - a non-power-of-two constant `Mul` inside a bitwise op (scaled multiplicative sub-atoms), or
///   - at least 2 bitwise ops carrying non-uniform constant masks under small/power-of-2 scales.
///
/// Leaves schoolbook limb products (`(x & M) * K_large`) and single-mask sums to `words` with zero
/// `PassWork`.
fn has_bitpos_candidate(cx: &Context, root: u32) -> bool {
    let start = match cx.node(root).op {
        OpCode::Add | OpCode::Sub => root,
        OpCode::Not if matches!(cx.node(cx.node(root).a).op, OpCode::Add | OpCode::Sub) => {
            cx.node(root).a
        }
        _ => return false,
    };
    let is_non_uniform_const = |id: u32| -> bool {
        cx.const_val(id)
            .is_some_and(|c| !c.is_zero() && !c.is_ones())
    };
    let is_small_or_pow2_scale = |c: &BitVec| -> bool {
        let neg_c = BitVec::un_unchecked(UnOp::Neg, c);
        if crate::facts::known::count_ones(c) <= 1 || crate::facts::known::count_ones(&neg_c) <= 1 {
            return true;
        }
        c.to_u64().is_some_and(|v| v <= 16) || neg_c.to_u64().is_some_and(|v| v <= 16)
    };
    let mut stack = vec![(start, false)];
    let mut steps = 0usize;
    let mut non_const_terms = 0u32;
    let mut non_uniform_bw = 0u32;
    let mut has_mul_in_bw = false;
    while let Some((id, in_bw)) = stack.pop() {
        if non_const_terms >= 2 && (has_mul_in_bw || non_uniform_bw >= 2) {
            return true;
        }
        steps += 1;
        if steps > 128 {
            break;
        }
        let n = cx.node(id);
        match n.op {
            OpCode::Const => {}
            OpCode::Add | OpCode::Sub if !in_bw => {
                stack.push((n.b, false));
                stack.push((n.a, false));
            }
            OpCode::Neg if !in_bw => stack.push((n.a, false)),
            OpCode::Shl if !in_bw && cx.is_const(n.b) => stack.push((n.a, false)),
            OpCode::Pext | OpCode::Pdep => return true,
            OpCode::Mul => {
                let const_side = match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (Some(c), None) => Some((c, n.b)),
                    (None, Some(c)) => Some((c, n.a)),
                    _ => None,
                };
                if let Some((c, other)) = const_side {
                    if in_bw {
                        let neg_c = BitVec::un_unchecked(UnOp::Neg, &c);
                        if crate::facts::known::count_ones(&c) > 1
                            && crate::facts::known::count_ones(&neg_c) > 1
                        {
                            has_mul_in_bw = true;
                        }
                    } else if is_small_or_pow2_scale(&c) {
                        stack.push((other, false));
                    } else {
                        non_const_terms += 1;
                        if matches!(
                            cx.node(other).op,
                            OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not
                        ) {
                            stack.push((other, true));
                        }
                    }
                } else if !in_bw {
                    non_const_terms += 1;
                }
            }
            OpCode::And | OpCode::Or | OpCode::Xor => {
                if !in_bw {
                    non_const_terms += 1;
                }
                if is_non_uniform_const(n.a) || is_non_uniform_const(n.b) {
                    non_uniform_bw += 1;
                }
                stack.push((n.b, true));
                stack.push((n.a, true));
            }
            OpCode::Not => {
                if !in_bw {
                    non_const_terms += 1;
                }
                stack.push((n.a, true));
            }
            _ => {
                if !in_bw {
                    non_const_terms += 1;
                }
            }
        }
    }
    non_const_terms >= 2 && (has_mul_in_bw || non_uniform_bw >= 2)
}

/// [`step`] when `commit`; else the form alone ([`normal`]).
/// When `max_sig_work` is `Some(cap)`, skip evaluating signatures whose cost exceeds `cap`.
fn solve(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    commit: bool,
    max_sig_work: Option<u64>,
) -> Result<(Step, Option<u32>), Stop> {
    let op = cx.node(n).op;
    if commit
        && max_sig_work.is_none()
        && matches!(
            op,
            OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Neg | OpCode::Shl
        )
        && !r.linear_mba.declined.contains_key(&n)
        && r.linear_mba.step_none.contains(&n)
    {
        return Ok((Step::Normal(Fin::FINAL), None));
    }
    let out = solve_inner(r, cx, n, commit, max_sig_work)?;
    if commit
        && max_sig_work.is_none()
        && matches!(
            op,
            OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Neg | OpCode::Shl
        )
        && matches!(&out, (Step::Normal(fin), None) if fin.done && fin.why.is_none())
        && !r.linear_mba.declined.contains_key(&n)
        && !r
            .chain_parent
            .get(&n)
            .is_some_and(|&p| matches!(cx.node(p).op, OpCode::Add | OpCode::Sub | OpCode::Neg))
    {
        r.linear_mba.step_none.insert(n);
    }
    Ok(out)
}

fn solve_inner(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    commit: bool,
    max_sig_work: Option<u64>,
) -> Result<(Step, Option<u32>), Stop> {
    let op = cx.node(n).op;
    if commit
        && op == OpCode::Mul
        && let Some(step @ Step::To(..)) = solve_bitpos_mba(r, cx, n, max_sig_work, true)?
    {
        return Ok((step, None));
    }
    if commit
        && matches!(op, OpCode::Add | OpCode::Sub)
        && let Some(step @ Step::To(..)) = solve_select_coeff_mba(r, cx, n, max_sig_work)?
    {
        return Ok((step, None));
    }
    if commit && r.linear_mba.lane_solved && matches!(op, OpCode::And | OpCode::Or | OpCode::Xor) {
        if let Some(step @ Step::To(..)) = super::bitwise::packed_lane_add(r, cx, n)? {
            return Ok((step, None));
        }
        if let Some(step @ Step::To(..)) = super::bitwise::pack_via_lane_sig(r, cx, n)? {
            return Ok((step, None));
        }
    }
    if !(is_linear(op) || is_bitwise(op)) || !interior(cx, n, Mode::Linear) {
        return Ok((Step::Normal(Fin::FINAL), None));
    }
    if commit && let Some((bounds, most)) = r.linear_mba.declined.get(&n).cloned() {
        if let Some(f) = worth_building(r, cx, n, &bounds, most)? {
            count(r).rejected_cost += 1;
            return Ok((Step::Normal(f), None));
        }
        r.linear_mba.declined.remove(&n);
    }
    if commit
        && matches!(op, OpCode::Add | OpCode::Sub)
        && let Some(step @ Step::To(..)) = solve_masked_linear_mba(r, cx, n)?
    {
        r.linear_mba.lane_solved = true;
        return Ok((step, None));
    }
    if commit
        && matches!(op, OpCode::Add | OpCode::Sub)
        && let Some(step @ Step::To(..)) = solve_lane_linear_mba(r, cx, n)?
    {
        r.linear_mba.lane_solved = true;
        return Ok((step, None));
    }
    let Some(mut reg) = region(r, cx, n)? else {
        if commit {
            if let Some(step @ Step::To(..)) =
                solve_split_orthogonal(r, cx, n, max_sig_work, MAX_ATOMS)?
            {
                return Ok((step, None));
            }
            if let Some(step @ Step::To(..)) = solve_split_components(r, cx, n, max_sig_work)? {
                return Ok((step, None));
            }
            if let Some(step @ Step::To(..)) = solve_bitpos_mba(r, cx, n, max_sig_work, true)? {
                return Ok((step, None));
            }
        }
        count(r).atomized += 1;
        return Ok((Step::Normal(Fin::FINAL), None));
    };
    // Pure linear or pure bitwise regions belong to those passes, except when a top-level sum
    // contains non-uniform masked bitwise terms or constant-mask `pext`/`pdep` that `region`
    // atomized (so `reg.mixed == false`) and `solve_bitpos_mba` can collapse directly.
    if !reg.mixed || reg.bounds.is_empty() {
        if commit
            && has_bitpos_candidate(cx, n)
            && let Some(step @ Step::To(..)) = solve_bitpos_mba(r, cx, n, max_sig_work, false)?
        {
            return Ok((step, None));
        }
        return Ok((Step::Normal(Fin::FINAL), None));
    }
    let w = cx.width_of(n);
    // The lifted atoms are built now: `before` lets a rejection discard them.
    let before = cx.len() as u32;
    lift(r, cx, &mut reg, w.bits())?;
    let t = reg.atoms.len();
    if t > MAX_ATOMS {
        super::discard(r, cx, before);
        if commit {
            if let Some(step @ Step::To(..)) =
                solve_split_orthogonal(r, cx, n, max_sig_work, MAX_ATOMS)?
            {
                return Ok((step, None));
            }
            if let Some(step @ Step::To(..)) = solve_split_components(r, cx, n, max_sig_work)? {
                return Ok((step, None));
            }
            if let Some(step @ Step::To(..)) = solve_bitpos_mba(r, cx, n, max_sig_work, true)? {
                return Ok((step, None));
            }
        }
        count(r).atomized += 1;
        return Ok((Step::Normal(Fin::FINAL), None));
    }
    // For wide sums (`t >= 6`) with orthogonal plain linear terms, splitting off the orthogonal
    // terms first avoids evaluating `2^t` corners (and running CoBRA over `t` atoms) when the
    // bitwise-mixed sub-sum lives over strictly fewer atoms.
    if commit
        && t >= 5
        && reg.lifts.is_empty()
        && let Some(step @ Step::To(..)) = solve_split_orthogonal(r, cx, n, max_sig_work, t - 1)?
    {
        return Ok((step, None));
    }
    let sig_work = (reg.order.len() << t) as u64;
    if max_sig_work.is_some_and(|cap| sig_work > cap) {
        super::discard(r, cx, before);
        return Ok((Step::Normal(Fin::FINAL), None));
    }
    r.meter.charge(Counter::PassWork, sig_work)?;
    let sig = signature(cx, &reg, n, &mut r.linear_mba);
    let mut d = mobius(&sig);
    let _shifted_atoms = transfer_shifted_linear_atoms(cx, &reg.atoms, &mut d);
    let lifted = reg
        .lifts
        .iter()
        .filter(|&&(_, l)| {
            l >= before
                && reg
                    .atoms
                    .iter()
                    .position(|&a| a == l)
                    .is_some_and(|j| (1..d.len()).any(|s| (s >> j) & 1 == 1 && !d[s].is_zero()))
        })
        .count() as u32;
    let mut cands: Vec<(u32, Candidate)> = Vec::new();
    if (0..d.len()).all(|s| (s as u32).count_ones() < 2 || d[s].is_zero()) {
        let konst = BitVec::un_unchecked(UnOp::Neg, &d[0]);
        let terms: Vec<(usize, BitVec)> = (0..t)
            .filter(|&j| !d[1 << j].is_zero())
            .map(|j| (j, d[1 << j]))
            .collect();
        let placeholder: Vec<(u32, BitVec)> =
            terms.iter().map(|(j, k)| (reg.atoms[*j], *k)).collect();
        let est = linear::estimate(&linear::Form::of(konst, &placeholder));
        cands.push((est, Candidate::Affine(konst, terms)));
    }
    let mut cobra_short = false;
    if (0..d.len()).any(|s| (s as u32).count_ones() >= 2 && !d[s].is_zero()) {
        let konst = BitVec::un_unchecked(UnOp::Neg, &d[0]);
        let terms: Vec<(usize, BitVec)> = (1..d.len())
            .filter(|&s| !d[s].is_zero())
            .map(|s| (s, d[s]))
            .collect();
        // Each conjunction of m atoms costs m − 1 ands (an upper bound: none are shared).
        let ands: u32 = terms
            .iter()
            .map(|&(s, _)| (s as u32).count_ones() - 1)
            .sum();
        let placeholder: Vec<(u32, BitVec)> = terms
            .iter()
            .enumerate()
            .map(|(k, &(_, c))| (u32::MAX - k as u32, c))
            .collect();
        let est = ands + linear::estimate(&linear::Form::of(konst, &placeholder));
        cands.push((est, Candidate::Conjunctions(konst, terms)));

        // A form over the atoms the sum depends on has an operator fewer than there are of
        // them, at least: where replacing `n` frees no more than that, no form over the basis
        // commits, and the decomposition (the most this pass reads) is not looked for.
        let depends = (0..t)
            .filter(|&j| (1..d.len()).any(|s| s >> j & 1 == 1 && !d[s].is_zero()))
            .count() as u32;
        let least = (depends.saturating_sub(1) + lifted).saturating_sub(1);
        // (What the decomposition reads is pass work, within a share of the call's and what
        // is left of it: one that runs out of its share is no candidate, and the call goes
        // on. A chain's top that declines hands every link below it a decomposition of its
        // own.)
        let cobra = if r.inner.strategy.basis_sums
            && t >= 3
            && (!commit || super::can_pay(r, cx, n, &reg.bounds, least)?)
        {
            let share = (r.meter.limit.pass_work / COBRA_SHARE).max(1);
            let allow = r.meter.left_in(|b| b.pass_work).min(share);
            let mut left = allow;
            let terms = crate::cobra::decompose(t, w, u32::from(w.bits()), &d, &mut left);
            // An attempt cut short costs this pass its whole share.
            let spent = if terms.is_err() {
                if allow < share {
                    cobra_short = true;
                }
                allow
            } else {
                allow - left
            };
            r.meter.charge(Counter::PassWork, spent)?;
            terms.ok().flatten()
        } else {
            None
        };
        if let Some(cobra_terms) = cobra {
            let push_cobra =
                |cands: &mut Vec<(u32, Candidate)>,
                 k0: BitVec,
                 ts: Vec<(crate::cobra::BasisOp, BitVec)>| {
                    let gates: u32 = ts.iter().map(|(op, _)| op.gate_cost()).sum();
                    let ph: Vec<(u32, BitVec)> = ts
                        .iter()
                        .enumerate()
                        .map(|(idx, (_, c))| (u32::MAX - idx as u32, *c))
                        .collect();
                    let est = gates + linear::estimate(&linear::Form::of(k0, &ph));
                    cands.push((est, Candidate::Cobra(k0, ts)));
                };
            if !konst.is_zero() {
                let mut k_traded = konst;
                let mut t_traded = cobra_terms.clone();
                crate::cobra::trade_unmasked_constant(&mut k_traded, &mut t_traded);
                if k_traded.is_zero() {
                    push_cobra(&mut cands, k_traded, t_traded);
                }
            }
            push_cobra(&mut cands, konst, cobra_terms);
        }
    }
    push_indicator_candidates(&reg.atoms, &d, &mut cands);
    cands.sort_by_key(|c| c.0);
    let Some((est, cand)) = cands.into_iter().next() else {
        super::discard(r, cx, before);
        return Ok((Step::Normal(Fin::FINAL), None));
    };
    // (A form that only ties may still commit below: one node fewer is asked of it here.)
    let most = (est + lifted).saturating_sub(1);
    if commit && let Some(f) = worth_building(r, cx, n, &reg.bounds, most)? {
        count(r).rejected_cost += 1;
        if !cobra_short {
            r.linear_mba.declined.insert(n, (reg.bounds, most));
        }
        super::discard(r, cx, before);
        if has_bitpos_candidate(cx, n)
            && let Some(step @ Step::To(..)) = solve_bitpos_mba(r, cx, n, max_sig_work, false)?
        {
            return Ok((step, None));
        }
        return Ok((Step::Normal(f), None));
    }
    let kind = match &cand {
        Candidate::Affine(..) => "affine",
        Candidate::Indicators(..) => "indicators",
        Candidate::Cobra(..) => "cobra",
        Candidate::Conjunctions(..) => "conjunctions",
    };
    let mut extra_stops: Vec<u32> = Vec::new();
    let form = match cand {
        Candidate::Affine(konst, terms) => {
            let terms: Vec<(u32, BitVec)> =
                terms.iter().map(|(j, k)| (reg.atoms[*j], *k)).collect();
            linear::Form::of(konst, &terms)
        }
        Candidate::Indicators(ind_atoms, u0, ind) => {
            let mut terms = Vec::new();
            for (k, tt) in ind {
                let g = bitwise::emit(r, cx, tt, &ind_atoms)?;
                terms.push((g, k));
            }
            linear::Form::of(u0, &terms)
        }
        Candidate::Cobra(konst, ops) => {
            let mut terms = Vec::with_capacity(ops.len());
            for (op, k) in ops {
                let g = emit_basis_op(r, cx, &op, &reg.atoms)?;
                terms.push((g, k));
            }
            linear::Form::of(konst, &terms)
        }
        Candidate::Conjunctions(konst, sets) => {
            // Recombine disjoint shift pairs `(AND_S & shl) + (AND_S & lshr) == AND_S & rot`
            // whenever `reg.rot_unions` recorded `(rot, shl, lshr)` and both halves share the same
            // coefficient `k`.
            let rot_bits: Vec<(u32, usize, usize)> = reg
                .rot_unions
                .iter()
                .filter_map(|&(rot, shl, lshr)| {
                    let i = reg.atoms.iter().position(|&a| a == shl)?;
                    let j = reg.atoms.iter().position(|&a| a == lshr)?;
                    Some((rot, 1usize << i, 1usize << j))
                })
                .collect();
            let mut used = vec![false; sets.len()];
            let mut terms = Vec::new();
            for idx in 0..sets.len() {
                if used[idx] {
                    continue;
                }
                let (set, k) = sets[idx];
                let mut recombined = None;
                for &(rot, b1, b2) in &rot_bits {
                    let partner_opt = if (set & b1) != 0 && (set & b2) == 0 {
                        Some((set ^ b1, (set ^ b1) | b2))
                    } else if (set & b2) != 0 && (set & b1) == 0 {
                        Some((set ^ b2, (set ^ b2) | b1))
                    } else {
                        None
                    };
                    if let Some((base, partner)) = partner_opt
                        && let Some(j) = sets.iter().enumerate().position(|(j, &(s2, k2))| {
                            j > idx && !used[j] && s2 == partner && k2 == k
                        })
                    {
                        used[j] = true;
                        recombined = Some((base, rot));
                        if !extra_stops.contains(&rot) {
                            extra_stops.push(rot);
                        }
                        break;
                    }
                }
                let mut acc: Option<u32> = None;
                let (mask_bits, extra) = match recombined {
                    Some((base, rot)) => (base, Some(rot)),
                    None => (set, None),
                };
                for (j, &a) in reg.atoms.iter().enumerate() {
                    if mask_bits & (1 << j) != 0 {
                        acc = Some(match acc {
                            None => a,
                            Some(x) => r.build(cx, |cx| cx.c_bin(BinOp::And, x, a))?,
                        });
                    }
                }
                if let Some(rot) = extra {
                    acc = Some(match acc {
                        None => rot,
                        Some(x) => r.build(cx, |cx| cx.c_bin(BinOp::And, x, rot))?,
                    });
                }
                if let Some(g) = acc {
                    terms.push((g, k));
                }
            }
            linear::Form::of(konst, &terms)
        }
    };
    let e = linear::emit(r, cx, &form)?;
    if !commit {
        return Ok((Step::Normal(Fin::FINAL), Some(e)));
    }
    super::discard_but(r, cx, before, e);
    r.explain_with(|| crate::engine::Explanation::LinearMba {
        atoms: reg.atoms.iter().map(|&a| cx.handle(a)).collect(),
        corners: sig.clone(),
        form: kind,
    });
    // The form is the cheapest of its kind and nothing writes it back as the sum it was, so
    // it also commits where the DAG only ties and the tree gets smaller: `a + b - 2(a & b)`
    // whose `a + b` and `a & b` something else reads (the carries of limb arithmetic) frees
    // one node for the `a ^ b` it becomes, and every sum built on it then reads an XOR.
    let tree = |i: u32| cx.meta[i as usize].tree;
    let tie = tree(n) != u32::MAX && tree(e) < tree(n);
    let mut stops = reg.bounds;
    stops.extend(extra_stops);
    let step = finish_with(
        r,
        cx,
        PassKind::LinearMba,
        n,
        e,
        before,
        &stops,
        Fin::FINAL,
        tie,
    )?;
    if matches!(step, Step::Normal(_))
        && has_bitpos_candidate(cx, n)
        && let Some(bp_step @ Step::To(..)) = solve_bitpos_mba(r, cx, n, max_sig_work, false)?
    {
        return Ok((bp_step, None));
    }
    Ok((step, None))
}

/// Simplifies causal linear-MBA sum `n` (`width <= 64`) modulo `2^k` (`1 <= k < width`),
/// returning an expression at `n`'s width that agrees identically with `n` on the low `k` bits
/// whenever the modulo-`2^k` normal form strictly shrinks `n`'s interior operator count.
pub(super) fn simplify_prefix(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    k: u16,
    exact_prefix: bool,
) -> Result<Option<u32>, Stop> {
    let w_bits = cx.wid(n);
    if k == 0
        || k >= w_bits
        || w_bits > 64
        || !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub)
        || !interior(cx, n, Mode::Linear)
        || r.linear_mba.prefix_none.contains(&(n, k, exact_prefix))
    {
        return Ok(None);
    }
    let Some(mut reg) = region(r, cx, n)? else {
        if let Some((konst, mut terms, masked, _, original, form_fin)) =
            masked_linear_form(r, cx, n, k)?
            && form_fin.rel.is_none()
            && (terms.len() + masked.len() < original || terms.is_empty())
        {
            emit_masked_residuals(r, cx, masked, &mut terms)?;
            let e = linear::emit(r, cx, &linear::Form::of(konst, &terms))?;
            if e != n {
                return Ok(Some(e));
            }
        }
        if has_bitpos_candidate(cx, n) {
            let cap = (r.meter.left_in(|b| b.pass_work) / 16).min(1 << 11);
            if cap >= 64 {
                let bcfg = super::bitpos_mba::LinearConfig::default().with_max_work(cap);
                let mut work = 0u64;
                r.linear_mba.bitpos.proof_cut = false;
                let res = super::bitpos_mba::normalize_linear_mod_engine(
                    cx,
                    n,
                    k,
                    &bcfg,
                    &mut r.linear_mba.bitpos,
                    &mut work,
                )
                .map_err(Stop::Error)?;
                r.meter.charge(Counter::PassWork, work)?;
                if let Some(e) = res.filter(|&e| e != n) {
                    return Ok(Some(e));
                }
                if work < cap && !r.linear_mba.bitpos.proof_cut {
                    r.linear_mba.prefix_none.insert((n, k, exact_prefix));
                }
            }
        } else {
            r.linear_mba.prefix_none.insert((n, k, exact_prefix));
        }
        return Ok(None);
    };
    let try_bitpos_prefix =
        |r: &mut Runner<'_, '_>, cx: &mut Context| -> Result<Option<u32>, Stop> {
            if !has_bitpos_candidate(cx, n) {
                return Ok(None);
            }
            let cap = (r.meter.left_in(|b| b.pass_work) / 16).min(1 << 11);
            if cap < 64 {
                return Ok(None);
            }
            let bcfg = super::bitpos_mba::LinearConfig::default().with_max_work(cap);
            let mut work = 0u64;
            r.linear_mba.bitpos.proof_cut = false;
            let res = super::bitpos_mba::normalize_linear_mod_engine(
                cx,
                n,
                k,
                &bcfg,
                &mut r.linear_mba.bitpos,
                &mut work,
            )
            .map_err(Stop::Error)?;
            r.meter.charge(Counter::PassWork, work)?;
            Ok(res.filter(|&e| e != n))
        };
    if !reg.mixed || !reg.lifts.is_empty() || reg.atoms.is_empty() || reg.order.len() < 3 {
        if let Some(e) = try_bitpos_prefix(r, cx)? {
            return Ok(Some(e));
        }
        r.linear_mba.prefix_none.insert((n, k, exact_prefix));
        return Ok(None);
    }
    // Also merge atoms that become equal or bitwise complements modulo `2^k` after `demanded`
    // narrowed constants on the `k`-bit prefix.
    merge_complement_atoms_at(cx, &mut reg, k);
    let t = reg.atoms.len();
    if t == 0 || t > MAX_ATOMS {
        if let Some(e) = try_bitpos_prefix(r, cx)? {
            return Ok(Some(e));
        }
        return Ok(None);
    }
    let kmask = u64::MAX >> (64 - k);
    // When `n` is observed directly on its entire `k`-bit prefix (`exact_prefix`, e.g. `n & (2^k - 1)`
    // or `trunc<k>(n)`) and `Phase::Mba` (`nf`'s multi-class `low_read`) is active, defer sums
    // with >= 2 non-uniform constant-masked bitwise atoms so `nf` can unify bit classes across
    // shared underlying variables instead of treating each masked term as an independent atom.
    #[cfg(feature = "mba")]
    if exact_prefix
        && !r.quarantined_passes.contains(&PassKind::Mba)
        && r.inner
            .strategy
            .phases
            .iter()
            .any(|ph| matches!(ph, crate::engine::Phase::Mba(_)))
    {
        let masked_atoms = reg
            .atoms
            .iter()
            .filter(|&&a| {
                let an = cx.node(a);
                matches!(an.op, OpCode::And | OpCode::Or | OpCode::Xor)
                    && cx
                        .const_val(an.a)
                        .or_else(|| cx.const_val(an.b))
                        .and_then(|v| v.to_u64())
                        .is_some_and(|cv| {
                            let cm = cv & kmask;
                            cm != 0 && cm != kmask
                        })
            })
            .count();
        if masked_atoms >= 1 {
            r.linear_mba.prefix_none.insert((n, k, exact_prefix));
            return Ok(None);
        }
    }
    #[cfg(not(feature = "mba"))]
    let _ = exact_prefix;
    let sig_work = (reg.order.len() << t) as u64;
    if sig_work > 8192 {
        r.linear_mba.prefix_none.insert((n, k, exact_prefix));
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, sig_work)?;
    let kw = crate::Width::new(k).map_err(|e| Stop::Error(e.into()))?;
    let w = cx.width_of(n);
    let sig_k: Vec<BitVec> = {
        let Some(row) = signature_words(cx, &reg, n, &mut r.linear_mba) else {
            return Ok(None);
        };
        row.iter()
            .map(|&v| BitVec::wrapping_from_u64(kw, v & kmask))
            .collect()
    };
    let lift_coeff = |ck: &BitVec| -> BitVec {
        if ck.is_zero() {
            return BitVec::zero(w);
        }
        let neg_ck = BitVec::un_unchecked(UnOp::Neg, ck);
        if crate::facts::known::count_ones(&neg_ck) < crate::facts::known::count_ones(ck)
            && let Ok(zn) = neg_ck.zext(w)
        {
            return BitVec::un_unchecked(UnOp::Neg, &zn);
        }
        ck.zext(w).unwrap_or_else(|_| BitVec::zero(w))
    };

    let d = mobius(&sig_k);
    let canon = reg.atoms.clone();
    let mut cands: Vec<(u32, Candidate)> = Vec::new();
    if (0..d.len()).all(|s| (s as u32).count_ones() < 2 || d[s].is_zero()) {
        let konst = lift_coeff(&BitVec::un_unchecked(UnOp::Neg, &d[0]));
        let terms: Vec<(usize, BitVec)> = (0..t)
            .filter(|&j| !d[1 << j].is_zero())
            .map(|j| (j, lift_coeff(&d[1 << j])))
            .collect();
        let placeholder: Vec<(u32, BitVec)> =
            terms.iter().map(|(j, c)| (reg.atoms[*j], *c)).collect();
        let est = linear::estimate(&linear::Form::of(konst, &placeholder));
        cands.push((est, Candidate::Affine(konst, terms)));
    } else {
        let konst = lift_coeff(&BitVec::un_unchecked(UnOp::Neg, &d[0]));
        let terms: Vec<(usize, BitVec)> = (1..d.len())
            .filter(|&s| !d[s].is_zero())
            .map(|s| (s, lift_coeff(&d[s])))
            .collect();
        let ands: u32 = terms
            .iter()
            .map(|&(s, _)| (s as u32).count_ones().saturating_sub(1))
            .sum();
        let placeholder: Vec<(u32, BitVec)> = terms
            .iter()
            .enumerate()
            .map(|(idx, &(_, c))| (u32::MAX - idx as u32, c))
            .collect();
        let est = ands + linear::estimate(&linear::Form::of(konst, &placeholder));
        cands.push((est, Candidate::Conjunctions(konst, terms)));

        // Any expression genuinely depending on `u` atoms needs at least `u - 1` binary ops,
        // so `est + 1 >= u`; COBRA can only pass `est + 1 < reg.order.len()` when `u < reg.order.len()`.
        let active_mask = (1..d.len())
            .filter(|&s| !d[s].is_zero())
            .fold(0usize, |acc, s| acc | s);
        let active_atoms = active_mask.count_ones() as usize;
        if r.inner.strategy.basis_sums && t >= 3 && active_atoms < reg.order.len() {
            let share = (r.meter.limit.pass_work / COBRA_SHARE).clamp(1, 1 << 10);
            let allow = r.meter.left_in(|b| b.pass_work).min(share);
            let mut left = allow;
            let cobra_res = crate::cobra::decompose(t, kw, u32::from(k), &d, &mut left);
            let spent = if cobra_res.is_err() {
                allow
            } else {
                allow - left
            };
            r.meter.charge(Counter::PassWork, spent)?;
            if let Ok(Some(cobra_terms)) = cobra_res {
                let lifted_ts: Vec<(crate::cobra::BasisOp, BitVec)> = cobra_terms
                    .into_iter()
                    .map(|(op, c)| (op, lift_coeff(&c)))
                    .collect();
                let gates: u32 = lifted_ts.iter().map(|(op, _)| op.gate_cost()).sum();
                let ph: Vec<(u32, BitVec)> = lifted_ts
                    .iter()
                    .enumerate()
                    .map(|(idx, (_, c))| (u32::MAX - idx as u32, *c))
                    .collect();
                let est = gates + linear::estimate(&linear::Form::of(konst, &ph));
                cands.push((est, Candidate::Cobra(konst, lifted_ts)));
            }
        }
    }

    if t <= 3 {
        let mut distinct: Vec<BitVec> = Vec::new();
        for v in &sig_k {
            if !distinct.contains(v) {
                distinct.push(*v);
            }
        }
        let pos: Vec<usize> = canon
            .iter()
            .map(|a| reg.atoms.iter().position(|b| b == a).unwrap_or(0))
            .collect();
        for &u0 in &distinct {
            let u0_w = lift_coeff(&u0);
            let mut ind: Vec<(BitVec, u8)> = Vec::new();
            let mut funcs = 0u32;
            let mut placeholder: Vec<(u32, BitVec)> = Vec::new();
            for &uk in distinct.iter().filter(|&&u| u != u0) {
                let mut tt = 0u8;
                for i in 0..8usize {
                    let mut p = 0usize;
                    for (ci, &j) in pos.iter().enumerate() {
                        p |= ((i >> ci) & 1) << j;
                    }
                    if sig_k[p & ((1 << t) - 1)] == uk {
                        tt |= 1 << i;
                    }
                }
                funcs += bitwise::min_forms().forms[tt as usize]
                    .0
                    .iter()
                    .filter(|tok| !matches!(tok, bitwise::T::Var(_)))
                    .count() as u32;
                let diff_w = lift_coeff(&BitVec::bin_unchecked(BinOp::Sub, &u0, &uk));
                placeholder.push((u32::MAX - placeholder.len() as u32, diff_w));
                ind.push((diff_w, tt));
            }
            let est = funcs + linear::estimate(&linear::Form::of(u0_w, &placeholder));
            cands.push((est, Candidate::Indicators(canon.clone(), u0_w, ind)));
        }
    }

    cands.sort_by_key(|c| c.0);
    let Some((est, cand)) = cands.into_iter().next() else {
        r.linear_mba.prefix_none.insert((n, k, exact_prefix));
        return Ok(None);
    };
    if est.saturating_add(1) >= reg.order.len() as u32 {
        if let Some(e) = try_bitpos_prefix(r, cx)? {
            return Ok(Some(e));
        }
        r.linear_mba.prefix_none.insert((n, k, exact_prefix));
        return Ok(None);
    }
    let before = cx.len() as u32;
    let form = match cand {
        Candidate::Affine(konst, terms) => {
            let terms: Vec<(u32, BitVec)> =
                terms.iter().map(|(j, c)| (reg.atoms[*j], *c)).collect();
            linear::Form::of(konst, &terms)
        }
        Candidate::Indicators(ind_atoms, u0, ind) => {
            let mut terms = Vec::new();
            for (c, tt) in ind {
                let g = bitwise::emit(r, cx, tt, &ind_atoms)?;
                terms.push((g, c));
            }
            linear::Form::of(u0, &terms)
        }
        Candidate::Cobra(konst, ops) => {
            let mut terms = Vec::with_capacity(ops.len());
            for (op, c) in ops {
                let g = emit_basis_op(r, cx, &op, &reg.atoms)?;
                terms.push((g, c));
            }
            linear::Form::of(konst, &terms)
        }
        Candidate::Conjunctions(konst, sets) => {
            let mut terms = Vec::new();
            for (set, c) in sets {
                let mut acc: Option<u32> = None;
                for (j, &a) in reg.atoms.iter().enumerate() {
                    if set & (1 << j) != 0 {
                        acc = Some(match acc {
                            None => a,
                            Some(x) => r.build(cx, |cx| cx.c_bin(BinOp::And, x, a))?,
                        });
                    }
                }
                if let Some(g) = acc {
                    terms.push((g, c));
                }
            }
            linear::Form::of(konst, &terms)
        }
    };
    let e = linear::emit(r, cx, &form)?;
    if e == n {
        super::discard(r, cx, before);
        return Ok(None);
    }
    Ok(Some(e))
}

#[cfg(test)]
mod extra_tests {
    use crate::engine::{Budget, Engine, Run, Strategy};
    use crate::{Context, ParseOptions, View, Width};

    #[cfg(feature = "prove")]
    #[test]
    fn zero_extensions_of_complemented_atoms_use_the_original_zero_corner() {
        use crate::engine::Phase;

        let strategy = Strategy::new("linear", vec![Phase::LinearMba])
            .with_whole_first(true)
            .with_max_rounds(1)
            .with_basis_sums(true);
        let engine = Engine::builder()
            .builtin()
            .strategy(strategy)
            .build()
            .unwrap();
        let cfg = crate::prove::Config::default().with_simplify(false);
        for width in [Width::W32, Width::W128] {
            // The lifted low byte is the complement of `~a | -256`. Reading
            // the wrong corner adds or drops 256 depending on the outer NOT.
            for narrow in ["%0 & b:8 ^ %0", "~(%0 & b:8 ^ %0)"] {
                let w = width.bits();
                let text = format!(
                    "let %0 = trunc<8>(a:{w}); zext<{w}>({narrow}) + 870 + (~a | -256) + c:{w}"
                );
                let mut cx = Context::new();
                let e = cx.parse(&text, &ParseOptions::width(width)).unwrap();
                let out = engine.simplify(&mut cx, e).unwrap().expr;
                assert_ne!(e, out);
                let eq = cx.eq(e, out).unwrap();
                assert!(
                    matches!(
                        crate::prove::valid(&mut cx, eq, &cfg).unwrap(),
                        crate::prove::Outcome::Proved(_)
                    ),
                    "{text} => {}",
                    cx.display(out)
                );
            }
        }
    }

    #[test]
    fn masked_coefficient_only_counts_free_bits() {
        let mut cx = Context::new();
        let engine = Engine::standard();
        for (mask, expected) in [(3, Some(128)), (11, None)] {
            // t + 2*(t & 63) - 3*(t | 192) = (t & 192) - 3*192.
            // With mask 3, both high bits are one. With mask 11, x=0 and x=8
            // yield different high bits; a constant would be unsound.
            let src = format!(
                "let %0 = rotl((x:8 & {mask}) + 11, 3) ^ 147; \
                 %0 + 2*(%0 & 63) - 3*(%0 | 192)"
            );
            let e = cx.parse(&src, &ParseOptions::width(Width::W8)).unwrap();
            let out = engine.run(&mut cx, &[e], Run::default()).unwrap();
            let value = cx
                .as_const(out.roots[0].expr)
                .unwrap()
                .and_then(|v| v.to_u64());
            assert_eq!(value, expected, "mask {mask}");
        }
    }

    #[test]
    fn proves_complement_atom_and_disjoint_shift_scale_equal() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();

        // Expanded complement `a * (-C) - 1 == ~(a * C)` merges into a single atom column.
        let comp = "let %0 = x * 0x123456789abcdef1; \
                    let %1 = x * 0xedcba9876543210f - 1; \
                    (%0 | y) + (%0 & y) + (~%1 ^ y) * 2 == (%0 + y) * 3 - (%0 & y) * 4";
        let e1 = cx.parse(comp, &opt).unwrap();
        let out1 = engine
            .run(
                &mut cx,
                &[e1],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        assert!(matches!(cx.view(out1.roots[0].expr).unwrap(), View::Const(v) if !v.is_zero()));

        // Disjoint shifted halves (`(x << 6) & (x >>u 58) == 0`) plus shift-scale transfer
        // `x * (5 << 6) == (x << 6) * 5`, and `2^62 * ((x << 6) & y) == 0`.
        let shift = "let %0 = x >>u 58; let %1 = x << 6; \
                     (%1 & %0) * 0xdeadbeef + (%1 & y) * 0x400000000000000a \
                     + (%1 & ~y) * 5 + (y & ~%1) * 5 == x * 0x140 + y * 5";
        let e2 = cx.parse(shift, &opt).unwrap();
        let out2 = engine
            .run(
                &mut cx,
                &[e2],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        assert!(matches!(cx.view(out2.roots[0].expr).unwrap(), View::Const(v) if !v.is_zero()));
    }

    #[test]
    fn proves_equal_affine_atoms_through_disjoint_or_and_subset_xor() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let s = r#"
let %0 = #4294967296 + 0x35f9c8925e0c9046 | 0x7d77deffbfdbef77;
let %1 = %0 * 0x629b1e1e3cc3fe54;
let %2 = %0 * 0xa3fbf9b0c587df45;
let %3 = %1 & %2;
let %4 = %0 * 0x15ebb07b3718d004;
let %5 = %0 * 0x7e9a1541094fe1af;
let %6 = %4 & %5;
let %7 = %5 & (%4 & %1);
let %8 = #4294967300 & 0x3c7300;
let %9 = (#4294967297 & 1) << 2;
let %10 = zext<64>(#4294967299 + 3872 == #4294967298 | 0xffff000000000000) << 6;
let %11 = %0 * 0x273849cc4174b75 * 0x1cd4d30c & 0xffffffff;
let %12 = %0 * 0xddc254deb1929446 + (%8 | %9 ^ 6 | %10) + %11 - 3994;
let %13 = %12 & %1;
let %14 = %12 & %4;
let %15 = %1 & %5;
let %16 = %2 & %6;
let %17 = %0 * 0x1fe9c349b6a17bf9;
let %18 = %0 * 0x30cc30b6ca5a7408;
let %19 = %11 + (%8 | %10) - %9 - %0 * 0x223dab214e6d6bba - 3988;
~(%3 + %6 + (%2 & %7) + (%2 & (%5 & %13)) + (%2 & (%5 & %14)) + %15 - %1 - %5 - (%2 & %15) - %7 - %16 - (%2 & (%5 & (%1 & %14))) - (%2 & %13) + 0x18753c9efc59fa95 & %17) | %18 == ~(%6 + (~(%19 | %5) & %3) + %15 + %0 * 0x1ecacca0b9ec1ffd - (~%19 & %16) - (%2 & (%5 & (%1 & (%19 & %4)))) - (~%2 & %7) + 0x18753c9efc59fa95 & %17) | %18
"#;
        let e = cx.parse(s, &opt).unwrap();
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate().with_basis_sums(false))
            .build()
            .unwrap();
        let out = engine
            .run(
                &mut cx,
                &[e],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        assert!(matches!(cx.view(out.roots[0].expr).unwrap(), View::Const(v) if !v.is_zero()));
    }

    #[test]
    #[cfg(feature = "prove")]
    fn proves_peeled_masked_congruence_and_nonuniform_mask_atoms() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 15);
        for text in [
            // Shared non-constant Xor/And wrapper over mod-2^32 equivalent MBA subterms
            "let u1 = (a ^ b) + 2 * (a & b); let u2 = (a | b) + (a & b) + 0x100000000; \
             ((w ^ u1) & 0xffffffff) == ((w ^ u2) & 0xffffffff)",
            // Shared non-uniform sparse mask atom inside peeled non-constant wrapper
            "let m1 = ((a ^ b) + 2 * (a & b)) & 0x8afbc799; \
             let m2 = ((a | b) + (a & b)) & 0x8afbc799; \
             ((w ^ (m1 + c)) & 0x8afbc799) == ((w ^ (m2 + c)) & 0x8afbc799)",
        ] {
            let e = cx.parse(text, &opt).unwrap();
            let outcome = crate::prove::valid_under_with(&mut cx, e, None, &cfg, &prover).unwrap();
            assert!(
                matches!(outcome, crate::prove::Outcome::Proved(_)),
                "expected Proved for {text}, got {outcome:?}"
            );
        }
    }

    #[test]
    #[cfg(feature = "prove")]
    fn rejects_unsound_affine_atoms_and_non_complementary_rot_unions() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        for text in [
            // Non-disjoint Or is NOT Add (`(x & 6) | (y & 2)` overlaps at bit 1)
            "let a = (x & 6) | (y & 2); let b = (x & 6) + (y & 2); (a & z) + (a | z) == (b & z) + (b | z)",
            // Non-subset Xor is NOT Sub (`(x & 8)` is NOT a subset of 6)
            "let a = (x & 8) ^ 6; let b = 6 - (x & 8); (a & z) + (a | z) == (b & z) + (b | z)",
            // Non-complementary shifts do NOT form a rotate union
            "let r = rotl(x, 6); let s1 = x << 5; let s2 = x >>u 58; (r & y) + (r | y) == ((s1 | s2) & y) + ((s1 | s2) | y)",
            // Non-zero affine remainder after degree >= 2 cancellation
            "let a = x * 3; let b = x * 5; (a & y) + (a | y) + b == y + x * 9",
            // Peeled masked congruence must reject difference inside the live mask (bit 31)
            "let u1 = (a ^ b) + 2 * (a & b); let u2 = (a | b) + (a & b) + 0x80000000; \
             ((w ^ u1) & 0xffffffff) == ((w ^ u2) & 0xffffffff)",
        ] {
            let e = cx.parse(text, &opt).unwrap();
            let outcome = crate::prove::valid_under_with(&mut cx, e, None, &cfg, &prover).unwrap();
            assert!(
                matches!(outcome, crate::prove::Outcome::Refuted(_)),
                "expected Refuted for {text}, got {outcome:?}"
            );
        }
    }

    /// A lifted handler's 201-node selector: masked MBA over two words whose constants the
    /// demanded pass narrows to the low 32 bits, read through `trunc<32>(…) >>u 13 & 0x60201`.
    /// Its value is 1 for every input. With the walk's engine (deobfuscate, opaque sweep) at
    /// `fuel(1 << 14)` it was left at 83 nodes; the prefix-masked linear form folds it there.
    #[test]
    #[cfg(feature = "mba")]
    fn narrowed_masked_selector_folds_at_small_fuel() {
        let src = "\
            let %0 = a:64 ^ b:64;
            let %1 = (%0 | 0x70900289080063f8) & 0x7fd237dd3e3ee7fb;
            let %2 = zext<64>(p1:8 & 102) << 8 | zext<64>(p0:8 & -71) | zext<64>(p2:8 & 63) << 16 | zext<64>(p3:8 & -111) << 24 | zext<64>(p4:8 & -3 & 3) << 32 | zext<64>(p5:8 & -118) << 48 | zext<64>(p6:8 & 96) << 56;
            let %3 = zext<64>(trunc<32>((zext<64>(extract<48, 16>(%2)) << 48 | zext<64>(trunc<40>(%2))) >>u 55) & 1);
            let %4 = %1 * %3;
            let %5 = ~b;
            let %6 = ~a;
            let %7 = %6 & 0xe228580b1603ac80;
            let %8 = ~(a & 0x1dd7a7f4e9fc537f) & ~%7;
            let %9 = (a | b) & 0x1dd7a7f4e9fc537f;
            let %10 = %5 & 0x1dd7a7f4e9fc5379;
            let %11 = (b | 6) & 0xe228580b1603ac80;
            let %12 = b & -7;
            let %13 = %4 * 0x6db6db6db6db6db7 + %1 * (~(%5 & 6) & %7) * (%3 * 0xb6db6db6db6db6dc) + %4 * 0xdb6db6db6db6db6e * (~(~(%5 & a) & ~(%6 & b) & -7) & (zext<64>(trunc<8>(~(%0 & 6) & 0x1dd7a7f4e9fc537f)) | 0x1dd7a7f4e9fc5300)) + %4 * (%8 & 6 ^ b) * 0x2492492492492492 + %1 * (%9 ^ -7) * %3 * 0x9249249249249249 + %4 * (b & 0xe228580b1603ac86 & (%6 ^ a) ^ a) * 0x6db6db6db6db6db7 + %4 * b * 0x6db6db6db6db6db7 + %1 * (~%10 & ~%11 & a | %6 & (%11 | %10)) * %3 * 0x6db6db6db6db6db7 + ~(%12 & %8) * %4 * 0xb6db6db6db6db6db + ~((%9 | %5 & %7) & 6) * %4 * 0xb6db6db6db6db6db + %4 * (~((%12 | 0xe228580b1603ac80) & a) & ~(%6 & (~%12 & 0x1dd7a7f4e9fc537f))) * 0xb6db6db6db6db6db + (a & 0xe228580b1603ac86 | b) * %3 * %1 * 0x9249249249249249 + (%6 & ((b ^ 0xe228580b1603ac80) & 6)) * %3 * %1 * 0xb6db6db6db6db6db;
            let %14 = %13 | 0xa2002003001a722c;
            let %15 = %13 ^ 0xa2002003001a722c;
            trunc<32>(%14 * %15 * -1 + ~%15 * %14 * -1) >>u 13 & 0x60201";
        let engine = Engine::builder()
            .builtin()
            .strategy(
                Strategy::deobfuscate()
                    .with_mba(crate::mba::MbaConfig::default().with_opaque_sweep(true)),
            )
            .build()
            .unwrap();
        for fuel in [1u64 << 14, 1 << 19] {
            let mut cx = Context::new();
            let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
            let out = engine
                .run(
                    &mut cx,
                    &[e],
                    Run::default().with_per_call(Budget::fuel(fuel)),
                )
                .unwrap();
            assert_eq!(
                cx.view(out.roots[0].expr).unwrap(),
                View::Const(crate::BitVec::one(Width::W32)),
                "fuel {fuel}"
            );
            assert_eq!(out.stats.mba.calls, 0, "folded before the MBA phase");
        }
    }

    #[test]
    fn signed_complementary_products_and_partition_masked_linear_mba() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();

        // 1. Signed complementary products: `-(a * b) - (~b * a) == a`,
        //    `a * b * -1 + ~b * a * -1 == a`, `-(a * b) + -(~b * a) == a`.
        for (src, want) in [
            ("-(a * b) - (~b * a)", "a"),
            ("a * b * -1 + ~b * a * -1", "a"),
            ("-(a * b) + -(~b * a)", "a"),
            ("(a * b) - -(~b * a)", "-a"),
        ] {
            let e = cx.parse(src, &o64).unwrap();
            let expected = cx.parse(want, &o64).unwrap();
            let out = engine
                .run(
                    &mut cx,
                    &[e],
                    Run::default().with_per_call(Budget::fuel(1 << 14)),
                )
                .unwrap();
            assert_eq!(out.roots[0].expr, expected, "failed on {src}");
        }

        // 2. Partition-masked 2-variable linear MBA collapsing to a constant and to an affine form
        //    at 64-bit and 128-bit widths within `fuel(16384)` and without `Phase::Mba`.
        let masked_const = "\
            let m0 = 0x1dd7a7f4e9fc5379; \
            let m1 = 0xe228580b1603ac80; \
            let m2 = 6; \
            let a = (x & m0) + (~x & m0) + (y & m1) + (~y & m1) + ((x ^ y) & m2) + (~(x ^ y) & m2) + 2; \
            a";
        let e_mc = cx.parse(masked_const, &o64).unwrap();
        let out_mc = engine
            .run(
                &mut cx,
                &[e_mc],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        assert_eq!(
            cx.view(out_mc.roots[0].expr).unwrap(),
            View::Const(crate::BitVec::one(Width::W64))
        );

        let masked_affine = "\
            let m0 = 0x0f0f0f0f0f0f0f0f; \
            let m1 = 0xf0f0f0f0f0f0f0f0; \
            ((x & m0) | (y & m0)) + ((x & m0) & (y & m0)) \
            + ((x & m1) ^ (y & m1)) + 2 * ((x & m1) & (y & m1))";
        let e_ma = cx.parse(masked_affine, &o64).unwrap();
        let want_ma = cx.parse("x + y", &o64).unwrap();
        let out_ma = engine
            .run(
                &mut cx,
                &[e_ma],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        assert_eq!(out_ma.roots[0].expr, want_ma);

        // 128-bit masked constant.
        let o128 = ParseOptions::width(Width::W128);
        let masked_128 = "((p & 0x00ff00ff00ff00ff00ff00ff00ff00ff) + (~p & 0x00ff00ff00ff00ff00ff00ff00ff00ff)) \
                        + ((q & 0xff00ff00ff00ff00ff00ff00ff00ff00) + (~q & 0xff00ff00ff00ff00ff00ff00ff00ff00)) + 1";
        let e_128 = cx.parse(masked_128, &o128).unwrap();
        let out_128 = engine
            .run(
                &mut cx,
                &[e_128],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        assert_eq!(
            cx.view(out_128.roots[0].expr).unwrap(),
            View::Const(crate::BitVec::zero(Width::W128))
        );

        // 3. Soundness guard: `(x & 1) * 2 - (x & 2)` vanishes at `x = 0` and `x = -1`,
        //    but NOT at `x = 1` (equals 2); must NOT fold to 0.
        let non_const = cx.parse("(x & 1) * 2 - (x & 2)", &o64).unwrap();
        let out_nc = engine
            .run(
                &mut cx,
                &[non_const],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        assert!(
            !matches!(cx.view(out_nc.roots[0].expr).unwrap(), View::Const(_)),
            "must not mis-fold non-constant masked expression"
        );
    }

    #[test]
    fn masked_xor_residual_complement_atoms_select_coeffs_and_packed_lanes() {
        use crate::engine::{Budget, Engine, Run, Strategy};
        use crate::{Bounded, ParseOptions, Width};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let o64 = ParseOptions::width(Width::W64);
        let o32 = ParseOptions::width(Width::W32);

        // 1. Partition-masked linear MBA collapsing to `(x ^ M) + K` (distinct partition
        //    coefficients `+1` and `-1`, with `<= 8` masked atoms where uncorrelated signature
        //    evaluation previously missed `M | ~M == -1`).
        let mut cx = Context::new();
        let src_xor = "(x & 0xd45e8a06a619d390) - (~x & 0x2ba175f959e62c6f) * 0x764a54eb3b553b4a \
                       - (x & 0x2ba175f959e62c6f) * 0x764a54eb3b553b4b + 0x4e1724930687e7a6";
        let e_xor = cx.parse(src_xor, &o64).unwrap();
        let (out_xor, deriv_xor) = engine
            .derive(
                &mut cx,
                e_xor,
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        let Bounded::Exact(sz_xor) = cx.dag_size(&[out_xor.expr], 64).unwrap() else {
            panic!("expected compact DAG");
        };
        assert!(
            sz_xor <= 6,
            "expected <= 6 nodes, got {sz_xor}: {}",
            cx.display(out_xor.expr)
        );
        #[cfg(feature = "prove")]
        {
            let rep = deriv_xor.check(&crate::prove::Config::default()).unwrap();
            assert!(rep.certified() && rep.unproved.is_empty(), "{rep:?}");
        }

        // 2. Complementary affine atoms (`a = u * -16 + 0xffffffffffd44700` and
        //    `b = u * 16 + 0x2bb8ff` satisfy `a + b == -1`, i.e. `b == ~a`) inside a
        //    partition-masked sum.
        let mut cx = Context::new();
        let src_comp = "\
            let a = u * -16 + 0xffffffffffd44700; \
            let b = u * 16 + 0x2bb8ff; \
            (a & 0xf0f0f0f0f0f0f0f0) + (b & 0xf0f0f0f0f0f0f0f0) \
            + (a & 0x0f0f0f0f0f0f0f0f) + (b & 0x0f0f0f0f0f0f0f0f) + 1";
        let e_comp = cx.parse(src_comp, &o64).unwrap();
        let (out_comp, deriv_comp) = engine
            .derive(
                &mut cx,
                e_comp,
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        assert!(cx.as_const(out_comp.expr).unwrap().unwrap().is_zero());
        #[cfg(feature = "prove")]
        {
            let rep = deriv_comp.check(&crate::prove::Config::default()).unwrap();
            assert!(rep.certified() && rep.unproved.is_empty(), "{rep:?}");
        }

        // 3. Constant-armed `select` folded through `~`, `&`, `|`, `*`, `+` and solved across
        //    selector-parameterized MBA products (where the `false` arm collapses to a constant).
        let mut cx = Context::new();
        let src_sel = "\
            let c = k == 7; \
            let s0 = ~select(c, 0xee415c7b:32, 0x4e527510) & 0x20000019; \
            let c1 = (s0 | 0xfbc70b46) & select(c, -1:32, 0xdfffffff); \
            let c2 = select(c, 0x6871e96b:32, 0x4871e962); \
            let c3 = (s0 | 0x978e1697) & select(c, -1:32, -2); \
            let c4 = (s0 | 0x0438f4b8) & select(c, -1:32, -9); \
            let p = x + 0x4031bd; \
            let q = -x + 0x3aef8; \
            let r = x + 0xfffc5107; \
            ~((x + 0xfffc5106) * c1 + ((p & q) + (p ^ q)) * c2 \
              + ~(r & (-x + 0xffbfce42)) * c3 + r * c4)";
        let e_sel = cx.parse(src_sel, &o32).unwrap();
        let (out_sel, deriv_sel) = engine
            .derive(
                &mut cx,
                e_sel,
                Run::default().with_per_call(Budget::fuel(1 << 15)),
            )
            .unwrap();
        let Bounded::Exact(sz_sel) = cx.dag_size(&[out_sel.expr], 64).unwrap() else {
            panic!("expected compact DAG");
        };
        assert!(
            sz_sel <= 22,
            "expected <= 22 nodes, got {sz_sel}: {}",
            cx.display(out_sel.expr)
        );
        #[cfg(feature = "prove")]
        {
            let rep = deriv_sel.check(&crate::prove::Config::default()).unwrap();
            assert!(rep.certified() && rep.unproved.is_empty(), "{rep:?}");
        }

        // 4. Disjoint-lane packed constant addition (`((x + C_i) & M_i) | ...` and `concat` form)
        //    folded to SWAR carry-barrier form in <= 10 nodes.
        let mut cx = Context::new();
        let src_lanes = "\
            ((x + 0x2352c046) & 0xff) | ((x + 0x100) & 0xff00) \
            | ((x + 0xda0000) & 0xff0000) | ((x + 0x24000000) & 0xff000000)";
        let e_lanes = cx.parse(src_lanes, &o32).unwrap();
        let (out_lanes, deriv_lanes) = engine
            .derive(
                &mut cx,
                e_lanes,
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        let Bounded::Exact(sz_lanes) = cx.dag_size(&[out_lanes.expr], 64).unwrap() else {
            panic!("expected compact DAG");
        };
        assert!(
            sz_lanes <= 11,
            "expected <= 11 nodes, got {sz_lanes}: {}",
            cx.display(out_lanes.expr)
        );
        #[cfg(feature = "prove")]
        {
            let rep = deriv_lanes.check(&crate::prove::Config::default()).unwrap();
            assert!(rep.certified() && rep.unproved.is_empty(), "{rep:?}");
        }

        // 5. Slice `concat` of per-byte constant additions folded to SWAR carry-barrier form.
        let mut cx = Context::new();
        let src_concat = "\
            concat(extract<24, 8>(x + 0x24000000:32), \
              concat(extract<16, 8>(x + 0xda0000), \
                concat(extract<8, 8>(x + 0x100), extract<0, 8>(x + 0x2352c046))))";
        let e_concat = cx.parse(src_concat, &o32).unwrap();
        let (out_concat, deriv_concat) = engine
            .derive(
                &mut cx,
                e_concat,
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        let Bounded::Exact(sz_concat) = cx.dag_size(&[out_concat.expr], 64).unwrap() else {
            panic!("expected compact DAG");
        };
        assert!(
            sz_concat <= 11,
            "expected <= 11 nodes, got {sz_concat}: {}",
            cx.display(out_concat.expr)
        );
        #[cfg(feature = "prove")]
        {
            let rep = deriv_concat
                .check(&crate::prove::Config::default())
                .unwrap();
            assert!(rep.certified() && rep.unproved.is_empty(), "{rep:?}");
        }
        let _ = (
            &deriv_xor,
            &deriv_comp,
            &deriv_sel,
            &deriv_lanes,
            &deriv_concat,
        );
    }

    #[test]
    fn masked_linear_form_anchors_at_zero_when_dead_bits_dominate() {
        use crate::engine::{Budget, Engine, Run, Strategy};
        use crate::{Bounded, ParseOptions, Width};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let o32 = ParseOptions::width(Width::W32);

        // Bit 0 is in a small nonzero partition (`m_live`), while most bits (`m_dead`, 22 bits)
        // cancel to effective coefficient 0. Anchoring on bit 0 would fabricate an unmasked
        // `x * 0x2a4df44b` plus a dead-bit cancellation term `-(x & ~m_live) * 0x2a4df44b`.
        let mut cx = Context::new();
        let src = "\
            let m_live = 0x24006051:32; \
            let m_dead = 0x5b7f97a6:32; \
            (x & m_live) * 0x2a4df44b + (x & m_dead) * 0x12345678 + (~x & m_dead) * 0x12345678";
        let e = cx.parse(src, &o32).unwrap();
        let (out, deriv) = engine
            .derive(
                &mut cx,
                e,
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        let rendered = cx.display(out.expr).to_string();
        let Bounded::Exact(sz) = cx.dag_size(&[out.expr], 64).unwrap() else {
            panic!("expected compact DAG");
        };
        assert!(
            sz <= 8,
            "expected dead bits to stay masked out in <= 8 nodes, got {sz}: {rendered}"
        );
        assert!(
            rendered.contains("0x24006051"),
            "expected masked live partition, got: {rendered}"
        );
        #[cfg(feature = "prove")]
        {
            let rep = deriv.check(&crate::prove::Config::default()).unwrap();
            assert!(rep.certified() && rep.unproved.is_empty(), "{rep:?}");
        }
        let _ = &deriv;
    }

    #[test]
    fn split_components_only_factors_equal_multiplier_buckets_that_simplify() {
        use crate::engine::{Budget, Engine, Run, Strategy};
        use crate::{ParseOptions, Width};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let o32 = ParseOptions::width(Width::W32);

        // 1. >8-atom sum containing two unsimplifiable terms sharing multiplier `0x13579bdf`:
        //    must NOT nest them as `((a & b) - (c & d)) * 0x13579bdf`, which hides them from
        //    outer flat MBA passes without reducing op count.
        let mut cx = Context::new();
        let unsimplifiable = "\
            (a & b) * 0x13579bdf - (c & d) * 0x13579bdf \
            + e * 3 + f * 5 + g * 7 + h * 11 + i * 13 + j * 17 + k * 19";
        let e_flat = cx.parse(unsimplifiable, &o32).unwrap();
        let out_flat = engine
            .run(
                &mut cx,
                &[e_flat],
                Run::default().with_per_call(Budget::fuel(1 << 13)),
            )
            .unwrap();
        let rendered_flat = cx.display(out_flat.roots[0].expr).to_string();
        assert!(
            !rendered_flat.contains(") * 0x13579bdf")
                || rendered_flat.contains("(a & b) * 0x13579bdf"),
            "unsimplifiable equal-multiplier bucket should not be factored: {rendered_flat}"
        );

        // 2. >8-atom sum where the equal-multiplier bucket genuinely collapses:
        //    `(a & b) * C + (a ^ b) * C -> (a | b) * C`.
        let simplifiable = "\
            (a & b) * 0x13579bdf + (a ^ b) * 0x13579bdf \
            + e * 3 + f * 5 + g * 7 + h * 11 + i * 13 + j * 17 + k * 19";
        let e_simp = cx.parse(simplifiable, &o32).unwrap();
        let (out_simp, deriv_simp) = engine
            .derive(
                &mut cx,
                e_simp,
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )
            .unwrap();
        let rendered_simp = cx.display(out_simp.expr).to_string();
        assert!(
            rendered_simp.contains("a | b") || rendered_simp.contains("b | a"),
            "simplifiable equal-multiplier bucket should collapse to `(a | b) * C`: {rendered_simp}"
        );
        #[cfg(feature = "prove")]
        {
            let rep = deriv_simp.check(&crate::prove::Config::default()).unwrap();
            assert!(rep.certified() && rep.unproved.is_empty(), "{rep:?}");
        }
        let _ = &deriv_simp;
    }

    #[test]
    fn prefix_masked_linear_mba_folds_cleanly_within_tight_pass_work() {
        use crate::engine::{Budget, Engine, Run, Strategy};
        use crate::{ParseOptions, Width};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let o32 = ParseOptions::width(Width::W32);
        let mut cx = Context::new();
        let src = "trunc<8>((x & 0xff) * 3 + (~x & 0xff) * 3 + (y & 0xf0) + (~y & 0xf0))";
        let e = cx.parse(src, &o32).unwrap();
        let out = engine
            .run(
                &mut cx,
                &[e],
                Run::default().with_per_call(Budget::fuel(1 << 13)),
            )
            .unwrap();
        // Low 8 bits of `0xff * 3 + 0xf0 = 0x2fd + 0xf0 = 0x3ed` -> `0xed`.
        assert_eq!(
            cx.as_const(out.roots[0].expr)
                .unwrap()
                .and_then(|v| v.to_u64()),
            Some(0xed)
        );
    }

    /// `a + (a >>u 31)` carries out of bit 0 when both low bits are set: the lane reading of the
    /// sum must not treat the bits above as `a`'s (which turned this `srem(a, 2)` into `y & 1`).
    #[cfg(all(feature = "mba", feature = "prove"))]
    #[test]
    fn lane_sums_of_two_varying_bits_carry() {
        use crate::engine::{Engine, Strategy};
        use crate::{ParseOptions, Width};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let prove_cfg = crate::prove::Config::default().with_simplify(false);
        for src in [
            "let %0 = (y + 0x80000) ^ 0xe6b933ee; %0 - ((%0 + (%0 >>u 31)) & 0xfffffffe)",
            "let %0 = (y + 1) ^ 2; %0 - ((%0 + (%0 >>u 31) * 3) & 0xfffffffc)",
        ] {
            let mut cx = Context::new();
            let e = cx.parse(src, &ParseOptions::width(Width::W32)).unwrap();
            let out = engine.simplify(&mut cx, e).unwrap().expr;
            let eq = cx.eq(e, out).unwrap();
            assert!(
                matches!(
                    crate::prove::valid(&mut cx, eq, &prove_cfg).unwrap(),
                    crate::prove::Outcome::Proved(_)
                ),
                "{src} => {}",
                cx.display(out)
            );
        }
    }

    #[cfg(all(feature = "mba", feature = "prove"))]
    #[test]
    fn swar_split_masks_and_mixed_byte_lane_mbas_canonicalize_within_budget() {
        use crate::engine::{Budget, End, Engine, Run, Strategy, Verify};
        use crate::mba::MbaConfig;
        use crate::{Bounded, ParseOptions, Width};

        let verify = Verify {
            sampled_points: 64,
            unproven_points: 64,
            ..Verify::default()
        };
        let engine = Engine::builder()
            .builtin()
            .strategy(
                Strategy::deobfuscate()
                    .with_mba(MbaConfig::default().with_opaque_sweep(true))
                    .with_words_proved(false),
            )
            .verify(verify)
            .build()
            .unwrap();
        let o64 = ParseOptions::width(Width::W64);
        let prove_cfg = crate::prove::Config::default()
            .with_simplify(false)
            .with_max_conflicts(4000);

        // 1. Generalized SWAR carry-free low-bit + MSB splice (`0x7e`/`0x81`, `0x78`/`0x87`, high-byte post-add).
        let split_swar = "\
            let %0 = x ^ 0xf3ded3ba14a56123; \
            (((%0 & 0x7f7e7f787f7e7e) + 0x61660f5837160e ^ %0 & 0xff80818087808181) \
             + 0xb100000000000000 ^ 0x4b5b82f5482d923a) + 408";
        let mut cx = Context::new();
        let e1 = cx.parse(split_swar, &o64).unwrap();
        let out1 = engine
            .run(
                &mut cx,
                &[e1],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_eq!(out1.roots[0].end, End::Completed);
        assert_eq!(out1.stats.rejected, 0);
        assert!(
            matches!(cx.dag_size(&[out1.roots[0].expr], 64).unwrap(), Bounded::Exact(n) if n <= 14)
        );
        let d1 = cx.display(out1.roots[0].expr).to_string();
        assert!(
            d1.contains("0x7f7f7f7f7f7f7f7f") && d1.contains("0x8080808080808080"),
            "{d1}"
        );
        let eq1 = cx.eq(e1, out1.roots[0].expr).unwrap();
        assert!(matches!(
            crate::prove::valid(&mut cx, eq1, &prove_cfg).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        // Bare canonical SWAR adder should spend zero MBA solver calls when re-run.
        let rerun1 = engine
            .run(
                &mut cx,
                &[out1.roots[0].expr],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_eq!(rerun1.roots[0].end, End::Completed);
        assert_eq!(rerun1.stats.mba.calls, 0);

        // 2. Weighted linear MBA over split-mask SWAR + sub-byte masked adds (66 -> 14 nodes).
        let weighted_swar = "\
            let %0 = x ^ 0x73ded3ba14a56123; \
            let %1 = (%0 & 0x7f7e7f787f7e7e) + 0x61660f5837160e ^ %0 & 0xff80818087808181; \
            let %2 = %1 + 0x3100000000000000; \
            let %3 = x ^ 0x14a56123; \
            (%2 & 0x14a47d0a11506d05) * 0x71c71c72fa851fe8 \
              + (((%3 & 0x787f7e7e) + 0x5837160e ^ %3 & 0x87808181) & 0xffffffffe68e80e0) * 0x2f684bda930ccd4d \
              + (%2 & 0xa68200c0) * 0x425ed0986778529b \
              + (%2 & 0x4b5b82f50821121a) * 0x71c71c72fa851fe6 \
              + (x & 32768 ^ (((x ^ 0x14006123) & 0x78007e7e) + 0x5800160e & 0x400c8020 ^ (x ^ 0xff25e123) + 0xb70000 & 0xc0000)) * 0x425ed09867785299 \
              - %1 * 0x71c71c72fa851fe7 + 0x145b82f5482d93f2";
        let e2 = cx.parse(weighted_swar, &o64).unwrap();
        let out2 = engine
            .run(
                &mut cx,
                &[e2],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_eq!(out2.roots[0].end, End::Completed);
        assert_eq!(out2.stats.rejected, 0);
        assert!(
            matches!(cx.dag_size(&[out2.roots[0].expr], 64).unwrap(), Bounded::Exact(n) if n <= 16)
        );
        // Prove exact equality against the ground-truth canonical SWAR pointer decode via SAT
        // without simplifier assistance (the raw 64-bit mul sum exceeds unsimplified SAT conflicts,
        // and was already step-verified by `Verify` above).
        let want2 = cx
            .parse(
                "let %0 = x ^ 0x73ded3ba14a56123; \
                 (((%0 & 0x7f7f7f7f7f7f7f7f) + 0x3161660f5837160e ^ %0 & 0x8080808080808080) \
                  ^ 0x4b5b82f5482d923a) + 0x1b8",
                &o64,
            )
            .unwrap();
        let eq2 = cx.eq(out2.roots[0].expr, want2).unwrap();
        assert!(matches!(
            crate::prove::valid(&mut cx, eq2, &prove_cfg).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));

        // 3. Mixed shifted-byte modular adds + 32-bit SWAR + 2-bit nonlinear multiplier select guard.
        let mixed_sel = "\
            let %0 = (v & 24) * 0x3dd2facba7a1e91d == (v & 16) * 0xdd2facba7a1e91e; \
            let %1 = select(%0, 0x73c1d33a14258123:64, 0x73d7d33a14252123) ^ x; \
            let %2 = select(%0, 0x14258023:64, 0x14252023) ^ x; \
            (((%1 + 0x660000000000 & 0xfe0000000000 \
              | (%1 + 0x8f00000000 & 0xff00000000 \
                | (%1 + 0x4000000000000 & 0xff010000000000 \
                  | (%2 & 0xff0000007f7f7f7f) + 0x5837163f ^ %2 & 0x80808080 ^ 32768))) \
              ^ 0x7300000000000100) + 0x3100000000000000 ^ 0x4bec82f548ad9285) + 72";
        let e3 = cx.parse(mixed_sel, &o64).unwrap();
        let out3 = engine
            .run(
                &mut cx,
                &[e3],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_eq!(out3.roots[0].end, End::Completed);
        assert_eq!(out3.stats.rejected, 0);
        assert!(
            matches!(cx.dag_size(&[out3.roots[0].expr], 64).unwrap(), Bounded::Exact(n) if n <= 22)
        );
        let d3 = cx.display(out3.roots[0].expr).to_string();
        assert!(
            !d3.contains('*'),
            "expected multiplier-free guard and canonical SWAR: {d3}"
        );
        let eq3 = cx.eq(e3, out3.roots[0].expr).unwrap();
        assert!(matches!(
            crate::prove::valid(&mut cx, eq3, &prove_cfg).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));

        // 4. Right-shifted multiplier + high-slice even-multiplier mod-2^7 linear cancellation +
        //    parked-pass resolution + low-zero add-OR split.
        let hi_slice_mba = "\
            let %0 = trunc<1>(v >>u 4); \
            let %1 = 0x8ffffffffffff - (select(%0, 0x1600000000a000:64, 0) ^ x ^ 0x8c282cc5ebdadedc); \
            let %2 = %1 + 0xfff7008f00000000; \
            let %3 = %1 + 0xfff7660000000000; \
            let %4 = ((x ^ 0x73c1d33a14258123) & 0xff00000000000000) + 0x3100000000000000; \
            let %5 = %4 & 0x7f00000000000000; \
            let %6 = %5 * 107; \
            let %7 = %1 & 0xff000000000000; \
            let %8 = (x & 0x7f00000000000000 ^ 0x7300000000000000) * 0x198bc405d5430f6a; \
            let %9 = (x & 0x7e7f00000000 ^ 0x523a00000000) + 0x660f00000000 ^ x & 0x818000000000; \
            let %10 = ((%7 | x & 0xff00000000000000) ^ 0xcff000000000000) + 0x4f00ffffffffffff; \
            let %11 = %10 | 0xe89cf89b98d2daf; \
            (((x & 0x7f7f7f7f ^ select(%0, 0x14250123:64, 0x14252123)) + 0x5837163e ^ (x & 0x80808080 ^ select(%0, 32768:64, 0)) ^ 0xffffffff7fff7fff) \
              & ((%2 >>u 30 & 1020 | %3 >>u 30 & 0x3fc00) * 0x51ec2bdb00000000 \
                - (%2 & 0x7600000000 | %3 & 0x300000000000) * 0x42260d2674f3e43 \
                - (%2 & 0x8900000000 | %3 & 0xcf0000000000) * 0xf2553ef1cee9cb7 \
                + (%4 & 0x80005e0fe420b2ba) * 0x63e072a0b4e2be89 \
                + ((%6 | %7) - %8 + 0xb600000000000000 & 0x717600004672d250) * 0xc456c9cd119836a \
                + ((%8 + (%9 ^ 0x49ff7e7fffffffff) ^ %7) - %6 & 0xe89cf89b98d2daf) * 0x2cfe012104c73db0 \
                + %7 * 0x24a6ee0e3b4392cf + %5 * 0x51c57ff2c5309185 \
                + (x & 0x7800000000000000 ^ 0x7000000000000000) * 10 \
                + (x & 0x700000000000000 ^ 0x300000000000000) * 0x3e7df03f4a52d04a \
                - (%11 & (%9 ^ 0xffff7e7fffffffff)) * 0x8d131effcd1dce9 \
                - (%10 | 0xf17630764672d250) * 0x7b584e8d2f9daae0 \
                - %11 * 0x4943aedf5ceb0cdf - (%9 ^ 0x8e894e09b98d2daf) * 0x1c007a1edd334e11 \
                + 0x174473033f5fd856 ^ 0xf17630764672d250) ^ 0xb4ec7d0a37526db5) + 40";
        let e4 = cx.parse(hi_slice_mba, &o64).unwrap();
        let out4 = engine
            .run(
                &mut cx,
                &[e4],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_eq!(out4.roots[0].end, End::Completed);
        assert_eq!(out4.stats.rejected, 0);
        assert!(
            matches!(cx.dag_size(&[out4.roots[0].expr], 64).unwrap(), Bounded::Exact(n) if n <= 20)
        );
        assert!(
            out4.stats.mba.calls <= 6,
            "expected minimal MBA calls, got {}",
            out4.stats.mba.calls
        );
        let want4 = cx
            .parse(
                "let %0 = select(extract<4, 1>(v), 0x73c1d33a14258123:64, 0x73d7d33a14252123) ^ x; \
                 (((%0 & 0x7f7f7f7f7f7f7f7f) + 0x3109660f5837163e ^ %0 & 0x8080808080808080) \
                  ^ 0x4b13827548ad124a) + 40",
                &o64,
            )
            .unwrap();
        let eq4 = cx.eq(out4.roots[0].expr, want4).unwrap();
        assert!(matches!(
            crate::prove::valid(&mut cx, eq4, &prove_cfg).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));

        // 5. Low-zero add-OR split `~(A | 0x00ff.. | B) + (~A & (B ^ 0x00ff..))`.
        let low_zero_split = "\
            let %0 = select(extract<4, 1>(v), 0x73c1d33a14258123:64, 0x73d7d33a14252123) ^ x; \
            let %1 = (x ^ 0xf300000000000000) & 0xff00000000000000; \
            let %2 = %0 + 0x9000000000000; \
            (~(%0 + 0x8f00000000 & 0xff00000000 | %0 + 0x660000000000 & 0xff0000000000) \
             & ~(%1 + 0xb1ff000000000000 | %2) + (0x4effffffffffffff - %1 & (%2 ^ 0xff000000000000)) \
             & ((%0 & 0x7f7f7f7f) + 0x5837163e ^ %0 & 0x80808080 ^ 0xffffffff7fff7fff) \
             ^ 0xb4ec7d0a37526db5) + 169";
        let e5 = cx.parse(low_zero_split, &o64).unwrap();
        let out5 = engine
            .run(
                &mut cx,
                &[e5],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_eq!(out5.roots[0].end, End::Completed);
        assert_eq!(out5.stats.rejected, 0);
        assert!(
            matches!(cx.dag_size(&[out5.roots[0].expr], 64).unwrap(), Bounded::Exact(n) if n <= 20)
        );
        let eq5 = cx.eq(e5, out5.roots[0].expr).unwrap();
        assert!(matches!(
            crate::prove::valid(&mut cx, eq5, &prove_cfg).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
    }

    #[cfg(all(feature = "prove", feature = "mba"))]
    #[test]
    fn swar_cse_canonicalization_and_low_zero_mul_linear_mbas() {
        use crate::engine::{Budget, End, Engine, Run, Strategy};
        use crate::expr::Bounded;
        use crate::mba::MbaConfig;

        let engine = Engine::builder()
            .builtin()
            .strategy(
                Strategy::deobfuscate()
                    .with_mba(MbaConfig::default().with_opaque_sweep(true))
                    .with_words_proved(false),
            )
            .build()
            .unwrap();
        let prove_cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        let o64 = ParseOptions::width(Width::W64);

        // 1. Disjoint high/low SWAR (`ptr_a`) and isolated per-byte subtractions (`ptr_b`)
        //    over shared `(u6, u7, u8)` must collapse to the EXACT same canonical 64-bit SWAR node.
        let mut cx = Context::new();
        let ptr_a = cx
            .parse(
                "let u6 = select(b:1, 0x73c1d33a14258123:64, 0x73d7d33a14252123) ^ t:64; \
                 let u7 = select(b, 0x3a14258100:64, 0x3a14252100) ^ t ^ 0x23; \
                 let u8 = ((u7 & 0x7f7f7f7f) + 0x5837163e) ^ (u7 & 0x80808080) ^ 0x80008000; \
                 ~((((u6 & 0x7f7f7f7f00000000) + 0x3109660f00000000) ^ (u6 & 0x8080808000000000) ^ 0x8000000000 | u8) ^ 0xb4ec7d0a37526db5)",
                &o64,
            )
            .unwrap();
        let ptr_b = cx
            .parse(
                "let u6 = select(b:1, 0x73c1d33a14258123:64, 0x73d7d33a14252123) ^ t:64; \
                 let u7 = select(b, 0x3a14258100:64, 0x3a14252100) ^ t ^ 0x23; \
                 let u8 = ((u7 & 0x7f7f7f7f) + 0x5837163e) ^ (u7 & 0x80808080) ^ 0x80008000; \
                 ((((t ^ 0x0c00000000000000) & 0xff00000000000000) \
                   - ((u6 + 0x8f00000000) & 0xff00000000) \
                   - ((u6 + 0x660000000000) & 0xff0000000000) \
                   - ((u6 + 0x09000000000000) & 0xff000000000000) \
                   + 0x4fffffffffffffff) & ~u8) ^ 0xb4ec7d0a37526db5",
                &o64,
            )
            .unwrap();
        let canon = cx
            .parse(
                "let u6 = select(b:1, 0x73c1d33a14258123:64, 0x73d7d33a14252123) ^ t:64; \
                 ((u6 & 0x7f7f7f7f7f7f7f7f) + 0x3109660f5837163e) ^ (u6 & 0x8080808080808080) ^ 0x4b13827548ad124a",
                &o64,
            )
            .unwrap();
        // Single-root runs must both collapse to the exact canonical SWAR node.
        let out_a = engine
            .run(
                &mut cx,
                &[ptr_a],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        let out_b = engine
            .run(
                &mut cx,
                &[ptr_b],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_eq!(out_a.roots[0].end, End::Completed);
        assert_eq!(out_b.roots[0].end, End::Completed);
        assert_eq!(
            out_a.roots[0].expr,
            out_b.roots[0].expr,
            "ptr_a (`{}`) and ptr_b (`{}`) must canonicalize identically for CSE",
            cx.display(out_a.roots[0].expr),
            cx.display(out_b.roots[0].expr),
        );
        assert_eq!(out_a.roots[0].expr, canon);
        // Multi-root run (shared `u8`) must also collapse both to the exact same node.
        let out_ab = engine
            .run(
                &mut cx,
                &[ptr_a, ptr_b],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_eq!(out_ab.roots[0].expr, out_ab.roots[1].expr);
        assert_eq!(out_ab.roots[0].expr, canon);
        for orig in [ptr_a, ptr_b] {
            let eq = cx.eq(orig, canon).unwrap();
            assert!(matches!(
                crate::prove::valid(&mut cx, eq, &prove_cfg).unwrap(),
                crate::prove::Outcome::Proved(_)
            ));
        }

        // 2. Linear / semi-linear MBAs over multiplied subterms with known-zero low bits (Cases A, B, C).
        let cases = [
            (
                "case 0x4c",
                "let w = rotl(r0:64, 0x36); \
                 let u38 = ((w & 0xffffffffffffff00) ^ 0xe024ac2ee35d7700) * 0xd93eacd7570e1d; \
                 ((0xc7e161fd11ef144d - (((w & 0xc0) ^ 0xaf985ea8823a75f) & ~u38)) ^ (w & 0x20)) - (u38 & 0xf5067a1577dc5820)",
                "let w = rotl(r0:64, 0x36); \
                 ((((w ^ 0xe024ac2ee35d7799) >>u 8) * 0xd93eacd7570e1d00 | (w & 0xe0)) ^ 0xf5067a1577dc58a0) + 0xc7e161fd11ef144e",
                16u32,
            ),
            (
                "case 0x54",
                "let p = rotl(r0:64 ^ 0x92b0bb8d75de6780, 0x2e) * 0x676d7b8dd92c2300; \
                 0xc7e161fd11ef144d - (((((r0 >>u 0xf) & 7) << 5) - (p & 0xa02b5b6d7da80d9f) + 0xa02b5b6d7da80d1f) | (p & 0x5fd4a4928257f260))",
                "let w = rotl(r0:64, 0x36); \
                 ((((w ^ 0xe024ac2ee35d7799) >>u 8) * 0x676d7b8dd92c2300 | ((r0 >>u 0xa) & 0xe0)) ^ 0x5fd4a4928257f2e0) + 0xc7e161fd11ef144e",
                16u32,
            ),
            (
                "case 0x48",
                "let w = rotl(r0:64, 0x36); \
                 0xc7e161fd11ef146d - ((w ^ 0xa0) & 0xe0) - ((((w ^ 0xe024ac2ee35d7799) >>u 8) * 0xc36132c771a6c900) ^ 0x750b0f32f916493f)",
                "let w = rotl(r0:64, 0x36); \
                 ((((w ^ 0xe024ac2ee35d7799) >>u 8) * 0xc36132c771a6c900 | (w & 0xe0)) ^ 0x8af4f0cd06e9b640) + 0xc7e161fd11ef144e",
                16u32,
            ),
        ];
        for (name, src, want_src, max_nodes) in cases {
            let e = cx.parse(src, &o64).unwrap();
            let want = cx.parse(want_src, &o64).unwrap();
            let out = engine
                .run(
                    &mut cx,
                    &[e],
                    Run::default().with_per_call(Budget::fuel(200_000)),
                )
                .unwrap();
            assert_eq!(out.roots[0].end, End::Completed, "{name}");
            let got = out.roots[0].expr;
            assert!(
                matches!(cx.dag_size(&[got], 64).unwrap(), Bounded::Exact(sz) if sz <= max_nodes),
                "{name}: expected <= {max_nodes} nodes, got `{}`",
                cx.display(got)
            );
            let disp = cx.display(got).to_string();
            assert!(
                disp.contains("+ 0xc7e161fd11ef144e"),
                "{name}: expected canonical `+ 0xc7e161fd11ef144e`, got `{disp}`"
            );
            let eq = cx.eq(got, want).unwrap();
            assert!(
                matches!(
                    crate::prove::valid(&mut cx, eq, &prove_cfg).unwrap(),
                    crate::prove::Outcome::Proved(_)
                ),
                "{name}: `{disp}` not proved equal to expected"
            );
        }
    }
}
