//! Affine maps over GF(2) across widths `1..=512` and up to [`MAX_ATOMS`] atoms (called by the
//! xor pass): an expression built from atoms `x_0, ..., x_{K-1}` by `^`, `~`, constant `&`/`|`,
//! constant shifts and rotations, byte swaps, bit reversals, slices, zero/sign extensions, and
//! concatenations is `c ⊕ ⊕_m M_m·x_m` over GF(2).
//!
//! Each surviving atom's matrix `M_m` is emitted in its smallest structural representation —
//! identity, unary permutation/extension/slice, arithmetic shift, or diagonal rotation-mask
//! decomposition (over `x_m`, `bswap(x_m)`, or `bitrev(x_m)`, and across width changes via
//! `zext`/`sext`/`extract`) — whenever the canonical form strictly shrinks the DAG. Multi-atom
//! homomorphisms (`((x ^ y) >>u k) ^ (x >>u k) -> y >>u k`, `bswap(x ^ y) ^ bswap(x) -> bswap(y)`,
//! CRC/SPN/ARX linear mixes, and 256/512-bit xorshift involutions) collapse in one pass.

use super::{Fin, PassKind, Runner, Step, Stop, finish, worth_building};
use crate::engine::budget::Counter;
use crate::expr::{Context, Node, OpCode};
use crate::invert::gf2::{self, Row, Rows, ZERO_ROW, row_bit, row_is_zero, row_set};
use crate::ops::{BinOp, UnOp};
use crate::{BitVec, Width};

/// Maximum interior GF(2) nodes in one analyzed region.
const MAX_NODES: usize = 256;

/// Maximum distinct non-constant leaf atoms in one analyzed region.
const MAX_ATOMS: usize = 12;

/// Fast per-node summary cached for the call so ordinary expressions without bit movement or
/// with too many atoms exit in `O(1)` without allocating.
#[derive(Clone, Copy, Default)]
pub(crate) struct Summary {
    /// 64-bit Bloom filter of leaf atom IDs below this node.
    bloom: u64,
    /// Saturated count of GF(2)-interior operations below this node.
    ops: u16,
    /// Whether any bit-moving or width-changing operation appears inside the region.
    moves: bool,
    /// Whether this slot has been populated.
    ready: bool,
}

#[inline]
fn atom_bit(id: u32) -> u64 {
    1u64 << (id.wrapping_mul(0x9E37_79B9) >> 26)
}

/// Returns the source operand `x` when `node` is `trunc<1>(popcnt(x))` (exact GF(2) parity).
#[inline]
fn popcnt_parity_src(cx: &Context, node: &Node) -> Option<u32> {
    if node.op == OpCode::Extract && node.b == 0 && node.width == 1 {
        let child = cx.node(node.a);
        if child.op == OpCode::Popcnt && child.width > 0 && child.width <= gf2::MAX_BITS {
            return Some(child.a);
        }
    }
    None
}

/// Whether `node` (at `id`) is a valid interior GF(2)-affine operator (masks and shift counts
/// must be constants; when `allow_disjoint`, disjoint `Or`/`Add` are also affine).
fn interior_op(cx: &Context, node: &Node, allow_disjoint: bool) -> bool {
    if node.width == 0 || node.width > gf2::MAX_BITS {
        return false;
    }
    match node.op {
        OpCode::Xor
        | OpCode::Not
        | OpCode::Bswap
        | OpCode::BitRev
        | OpCode::Extract
        | OpCode::Zext
        | OpCode::Sext
        | OpCode::Concat => true,
        OpCode::Add => {
            node.width == 1 || (allow_disjoint && gf2::disjoint_pair(cx, node.a, node.b))
        }
        OpCode::Sub | OpCode::Neg => node.width == 1,
        OpCode::And => cx.is_const(node.a) || cx.is_const(node.b),
        OpCode::Or => {
            cx.is_const(node.a)
                || cx.is_const(node.b)
                || (allow_disjoint && gf2::disjoint_pair(cx, node.a, node.b))
        }
        OpCode::Shl
        | OpCode::LShr
        | OpCode::AShr
        | OpCode::RotL
        | OpCode::RotR
        | OpCode::Pdep
        | OpCode::Pext => cx.is_const(node.b),
        _ => false,
    }
}

#[inline]
fn moves_bits(op: OpCode) -> bool {
    matches!(
        op,
        OpCode::Shl
            | OpCode::LShr
            | OpCode::AShr
            | OpCode::RotL
            | OpCode::RotR
            | OpCode::Pdep
            | OpCode::Pext
            | OpCode::Bswap
            | OpCode::BitRev
            | OpCode::Extract
            | OpCode::Zext
            | OpCode::Sext
            | OpCode::Concat
    )
}

/// Varying children of an interior GF(2) node (excludes constant shift counts and masks, and
/// looks through `trunc<1>(popcnt(x))` directly to `x`).
fn varying_children(cx: &Context, node: &Node) -> impl Iterator<Item = u32> {
    let mut kids = [None; 3];
    if let Some(src) = popcnt_parity_src(cx, node) {
        if !cx.is_const(src) {
            kids[0] = Some(src);
        }
        return kids.into_iter().flatten();
    }
    let counted = matches!(
        node.op,
        OpCode::Shl
            | OpCode::LShr
            | OpCode::AShr
            | OpCode::RotL
            | OpCode::RotR
            | OpCode::Pdep
            | OpCode::Pext
    );
    let mut len = 0;
    for c in node.children() {
        if !(counted && c == node.b) && !cx.is_const(c) {
            kids[len] = Some(c);
            len += 1;
        }
    }
    kids.into_iter().flatten()
}

#[inline]
fn can_root_mode(cx: &Context, n: u32, allow_disjoint: bool) -> bool {
    let node = cx.node(n);
    if !interior_op(cx, &node, allow_disjoint) {
        return false;
    }
    if popcnt_parity_src(cx, &node).is_some() {
        return true;
    }
    // Bare cast of an atom (`zext(x)`, `extract(x)`) is already canonical unless its operand is
    // itself an interior GF(2) op.
    if matches!(
        node.op,
        OpCode::Extract
            | OpCode::Zext
            | OpCode::Sext
            | OpCode::Bswap
            | OpCode::BitRev
            | OpCode::Not
    ) {
        let child = cx.node(node.a);
        return interior_op(cx, &child, allow_disjoint);
    }
    true
}

/// Whether `n` can be the root of a worthwhile GF(2) region (called from `xor::step`).
#[inline]
pub(super) fn can_root(cx: &Context, n: u32) -> bool {
    can_root_mode(cx, n, true)
}

fn summary_of(r: &mut Runner<'_, '_>, cx: &Context, n: u32) -> Summary {
    if r.gf2.summaries.len() < cx.len() {
        r.gf2.summaries.resize(cx.len(), Summary::default());
    }
    if r.gf2.summaries[n as usize].ready {
        return r.gf2.summaries[n as usize];
    }
    let mut stack = core::mem::take(&mut r.gf2.stack);
    stack.clear();
    stack.push((n, false));
    while let Some((i, done)) = stack.pop() {
        if r.gf2.summaries[i as usize].ready {
            continue;
        }
        if cx.is_const(i) {
            r.gf2.summaries[i as usize] = Summary {
                bloom: 0,
                ops: 0,
                moves: false,
                ready: true,
            };
            continue;
        }
        let node = cx.node(i);
        if !interior_op(cx, &node, true) {
            r.gf2.summaries[i as usize] = Summary {
                bloom: atom_bit(i),
                ops: 0,
                moves: false,
                ready: true,
            };
            continue;
        }
        if !done {
            stack.push((i, true));
            for c in varying_children(cx, &node) {
                if !r.gf2.summaries[c as usize].ready {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let mut bloom = 0u64;
        let mut ops = 1u16;
        let mut moves = moves_bits(node.op)
            || (matches!(node.op, OpCode::Add | OpCode::Or)
                && gf2::disjoint_pair(cx, node.a, node.b));
        for c in varying_children(cx, &node) {
            let cs = r.gf2.summaries[c as usize];
            bloom |= cs.bloom;
            ops = ops.saturating_add(cs.ops);
            moves |= cs.moves;
        }
        r.gf2.summaries[i as usize] = Summary {
            bloom,
            ops,
            moves,
            ready: true,
        };
    }
    r.gf2.stack = stack;
    r.gf2.summaries[n as usize]
}

/// Collects the leaf `atoms` (sorted in canonical `cx.order`), topological interior `nodes`,
/// and whether any disjoint `Or`/`Add` interior node was crossed, when within `[1..=MAX_ATOMS]`
/// atoms and `[min_nodes..=MAX_NODES]` interior nodes.
fn collect_roots(
    cx: &Context,
    roots: &[u32],
    min_nodes: usize,
    allow_disjoint: bool,
) -> Option<(Vec<u32>, Vec<u32>, bool)> {
    let mut atoms: Vec<u32> = Vec::new();
    let mut nodes: Vec<u32> = Vec::new();
    let mut seen: crate::hash::IdMap<u32, u8> = crate::hash::IdMap::default();
    let mut stack: Vec<(u32, bool)> = roots.iter().rev().map(|&r| (r, false)).collect();
    let mut moves = false;
    let mut has_disjoint = false;
    while let Some((i, expanded)) = stack.pop() {
        if expanded {
            if seen.get(&i) == Some(&1) {
                seen.insert(i, 2);
                nodes.push(i);
            }
            continue;
        }
        if seen.contains_key(&i) || cx.is_const(i) {
            continue;
        }
        let node = cx.node(i);
        if !interior_op(cx, &node, allow_disjoint) {
            if node.width == 0 || node.width > gf2::MAX_BITS {
                return None;
            }
            if !atoms.contains(&i) {
                if atoms.len() >= MAX_ATOMS {
                    return None;
                }
                atoms.push(i);
            }
            seen.insert(i, 2);
            continue;
        }
        if nodes.len() >= MAX_NODES {
            return None;
        }
        let is_disj = allow_disjoint
            && ((node.op == OpCode::Add && node.width > 1)
                || (node.op == OpCode::Or && !cx.is_const(node.a) && !cx.is_const(node.b)));
        has_disjoint |= is_disj;
        moves |= moves_bits(node.op) || is_disj;
        seen.insert(i, 1);
        stack.push((i, true));
        for c in varying_children(cx, &node) {
            if !seen.contains_key(&c) {
                stack.push((c, false));
            }
        }
    }
    if !moves || atoms.is_empty() || nodes.len() < min_nodes || nodes.len() > MAX_NODES {
        return None;
    }
    atoms.sort_by(|a, b| cx.order(*a, *b));
    Some((atoms, nodes, has_disjoint))
}

/// Decides `a == b` (`Some(true)`) or `a != b` (`Some(false)`) when `a` and `b` share a
/// GF(2)-affine region whose per-atom linear matrices match identically.
pub(super) fn equal(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    a: u32,
    b: u32,
) -> Result<Option<bool>, Stop> {
    let w = cx.wid(a);
    if w == 0 || w > gf2::MAX_BITS {
        return Ok(None);
    }
    let sa = summary_of(r, cx, a);
    let sb = summary_of(r, cx, b);
    if !(sa.moves || sb.moves)
        || sa.ops.saturating_add(sb.ops) == 0
        || (sa.bloom | sb.bloom).count_ones() as usize > MAX_ATOMS
    {
        return Ok(None);
    }
    let Some((atoms, nodes, _)) = collect_roots(cx, &[a, b], 1, true) else {
        return Ok(None);
    };
    r.meter.charge(
        Counter::PassWork,
        (nodes.len() * atoms.len().max(1) * 3) as u64,
    )?;
    let Some((fa, fb)) = gf2::affine_pair(cx, &atoms, &nodes, a, b) else {
        return Ok(None);
    };
    let same_mats = fa.mats.iter().zip(&fb.mats).all(|(ma, mb)| match (ma, mb) {
        (None, None) => true,
        (Some(ra), Some(rb)) => ra == rb,
        (Some(rows), None) | (None, Some(rows)) => rows.iter().all(row_is_zero),
    });
    if same_mats {
        Ok(Some(fa.konst == fb.konst))
    } else {
        Ok(None)
    }
}

// ----- matrix planning & compact emission -------------------------------------------------------

/// Pre-planned emission for one square `W × W` matrix over a base node of width `W` whose bits
/// `[valid_bits..W)` are known to be zero (`valid_bits == W` when arbitrary).
enum SquarePlan {
    /// Exact identity (`base` itself, 0 new nodes).
    Identity,
    /// Arithmetic right shift `base >>s s` (`s > 0`, 2 new nodes).
    AShr(u32),
    /// Multi-run parallel bit deposit/extract `pdep(base, mask)` / `pext(base, mask)` (2 new nodes).
    BitPerm { op: BinOp, mask: BitVec },
    /// Cyclic diagonals over `base`, `bswap(base)`, or `bitrev(base)`.
    Diags {
        pre: Option<UnOp>,
        terms: Vec<DiagTerm>,
    },
}

enum DiagTerm {
    /// `base` (unmasked, `k == 0`).
    Id,
    /// `base & mask`.
    Mask(BitVec),
    /// `base << k`.
    Shl(u32),
    /// `base >>u s`.
    LShr(u32),
    /// `rotl(base, k)`.
    RotL(u32),
    /// `rotl(base, k) & mask`.
    RotLMask(u32, BitVec),
}

impl DiagTerm {
    fn cost(&self) -> u32 {
        match self {
            DiagTerm::Id => 0,
            DiagTerm::Mask(_) | DiagTerm::Shl(_) | DiagTerm::LShr(_) | DiagTerm::RotL(_) => 2,
            DiagTerm::RotLMask(_, _) => 4,
        }
    }

    fn emit(&self, cx: &mut Context, base: u32, w: Width) -> Result<u32, crate::Error> {
        let count =
            |cx: &mut Context, v: u32| cx.mk_const(&BitVec::wrapping_from_u64(w, u64::from(v)));
        match self {
            DiagTerm::Id => Ok(base),
            DiagTerm::Mask(d) => {
                let m = cx.mk_const(d)?;
                cx.c_bin(BinOp::And, base, m)
            }
            DiagTerm::Shl(k) => {
                let c = count(cx, *k)?;
                cx.c_bin(BinOp::Shl, base, c)
            }
            DiagTerm::LShr(s) => {
                let c = count(cx, *s)?;
                cx.c_bin(BinOp::LShr, base, c)
            }
            DiagTerm::RotL(k) => {
                let c = count(cx, *k)?;
                cx.c_bin(BinOp::RotL, base, c)
            }
            DiagTerm::RotLMask(k, d) => {
                let c = count(cx, *k)?;
                let r = cx.c_bin(BinOp::RotL, base, c)?;
                let m = cx.mk_const(d)?;
                cx.c_bin(BinOp::And, r, m)
            }
        }
    }
}

impl SquarePlan {
    fn cost(&self) -> u32 {
        match self {
            SquarePlan::Identity => 0,
            SquarePlan::AShr(_) | SquarePlan::BitPerm { .. } => 2,
            SquarePlan::Diags { pre, terms } => {
                let pre_cost = u32::from(pre.is_some());
                let body: u32 = terms.iter().map(DiagTerm::cost).sum();
                let joins = (terms.len() as u32).saturating_sub(1);
                pre_cost + body + joins
            }
        }
    }

    fn emit(&self, cx: &mut Context, base: u32, w: Width) -> Result<u32, crate::Error> {
        match self {
            SquarePlan::Identity => Ok(base),
            SquarePlan::AShr(s) => {
                let c = cx.mk_const(&BitVec::wrapping_from_u64(w, u64::from(*s)))?;
                cx.c_bin(BinOp::AShr, base, c)
            }
            SquarePlan::BitPerm { op, mask } => {
                let m = cx.mk_const(mask)?;
                cx.c_bin(*op, base, m)
            }
            SquarePlan::Diags { pre, terms } => {
                let src = match pre {
                    Some(op) => cx.c_un(*op, base)?,
                    None => base,
                };
                let mut acc: Option<u32> = None;
                for t in terms {
                    let e = t.emit(cx, src, w)?;
                    acc = Some(match acc {
                        None => e,
                        Some(a) => cx.c_bin(BinOp::Xor, a, e)?,
                    });
                }
                Ok(acc.unwrap_or(src))
            }
        }
    }
}

fn is_unit_row(r: &Row, col: usize) -> bool {
    let mut expected = ZERO_ROW;
    row_set(&mut expected, col);
    *r == expected
}

/// Decomposes `rows` (`wb × wb`) into cyclic diagonals over a `w`-bit value whose bits
/// `[valid_bits..wb)` are known zero (`valid_bits == wb` when arbitrary).
fn build_diags(
    rows: &[Row],
    w: Width,
    valid_bits: usize,
    column: impl Fn(usize) -> usize,
) -> Vec<DiagTerm> {
    let wb = usize::from(w.bits());
    if wb <= 64 {
        index_diags(rows, w, valid_bits, column, &mut [[0; 1]; 64][..wb])
    } else {
        index_diags(rows, w, valid_bits, column, &mut vec![ZERO_ROW; wb])
    }
}

fn index_diags<const LIMBS: usize>(
    rows: &[Row],
    w: Width,
    valid_bits: usize,
    column: impl Fn(usize) -> usize,
    diagonals: &mut [[u64; LIMBS]],
) -> Vec<DiagTerm> {
    let wb = usize::from(w.bits());
    // Each set coefficient (i,j) belongs to exactly one cyclic diagonal, k = i-j mod wb.
    // Index just those coefficients instead of searching every row of every diagonal.
    // Applying the column permutation here avoids constructing two more square matrices.
    for (i, row) in rows.iter().enumerate() {
        for (l, &word) in row[..valid_bits.div_ceil(64)].iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let j = l * 64 + bits.trailing_zeros() as usize;
                if j >= valid_bits {
                    break;
                }
                let j = column(j);
                let k = if j > i { wb + i - j } else { i - j };
                diagonals[k][i / 64] |= 1 << (i % 64);
                bits &= bits - 1;
            }
        }
    }

    let count = |n: usize| BitVec::wrapping_from_u64(w, n as u64);
    let valid = BitVec::bin_unchecked(BinOp::LShr, &BitVec::ones(w), &count(wb - valid_bits));
    let mut terms = Vec::new();
    for (k, limbs) in diagonals.iter().enumerate() {
        if limbs.iter().all(|&l| l == 0) {
            continue;
        }
        let d = BitVec::wrapping_from_limbs(w, limbs);
        let term = if k == 0 {
            if d == valid {
                DiagTerm::Id
            } else {
                DiagTerm::Mask(d)
            }
        } else {
            // The live bits of a rotation in its non-wrapping and wrapping halves.
            // Invalid source columns need no mask, since those bits are already zero.
            let left = BitVec::bin_unchecked(BinOp::Shl, &valid, &count(k));
            let right = BitVec::bin_unchecked(BinOp::LShr, &valid, &count(wb - k));
            if d == left {
                DiagTerm::Shl(k as u32)
            } else if d == right {
                DiagTerm::LShr((wb - k) as u32)
            } else if d == BitVec::bin_unchecked(BinOp::Or, &left, &right) {
                DiagTerm::RotL(k as u32)
            } else {
                DiagTerm::RotLMask(k as u32, d)
            }
        };
        terms.push(term);
    }
    terms
}

fn plan_square(rows: &[Row], w: Width, valid_bits: usize) -> SquarePlan {
    let wb = usize::from(w.bits());
    if valid_bits == wb && (0..wb).all(|i| is_unit_row(&rows[i], i)) {
        return SquarePlan::Identity;
    }
    // Exact arithmetic right shift `x >>s s` (`1 <= s < wb`).
    if valid_bits == wb && wb >= 2 && is_unit_row(&rows[wb - 1], wb - 1) {
        let mut first_col = None;
        for c in 0..wb {
            if is_unit_row(&rows[0], c) {
                first_col = Some(c);
                break;
            }
        }
        if let Some(s) = first_col
            && s > 0
            && (0..wb).all(|i| is_unit_row(&rows[i], (i + s).min(wb - 1)))
        {
            return SquarePlan::AShr(s as u32);
        }
    }
    let plain_terms = build_diags(rows, w, valid_bits, |j| j);
    let plain_len = plain_terms.len();
    let mut best = SquarePlan::Diags {
        pre: None,
        terms: plain_terms,
    };
    if valid_bits == wb && best.cost() > 1 {
        if wb >= 16 && wb.is_multiple_of(8) {
            let bs_terms = build_diags(rows, w, wb, |j| (wb / 8 - 1 - j / 8) * 8 + j % 8);
            // Only adopt a `bswap` basis when it collapses to a single diagonal; multi-diagonal
            // `rotl(bswap(x), k)` splits indicate either non-byte-aligned rotations or accidental
            // fixed points of odd-byte-rotated `bswap`.
            if bs_terms.len() == 1 && (plain_len > 1 || wb > 16) {
                let bs = SquarePlan::Diags {
                    pre: Some(UnOp::Bswap),
                    terms: bs_terms,
                };
                if bs.cost() < best.cost() {
                    best = bs;
                }
            }
        }
        if best.cost() > 1 && wb >= 2 {
            let br_terms = build_diags(rows, w, wb, |j| wb - 1 - j);
            if br_terms.len() == 1 {
                let br = SquarePlan::Diags {
                    pre: Some(UnOp::BitRev),
                    terms: br_terms,
                };
                if br.cost() < best.cost() {
                    best = br;
                }
            }
        }
    }
    if best.cost() > 2
        && let Some(bp) = detect_bit_perm(rows, w, valid_bits)
    {
        best = bp;
    }
    best
}

fn is_single_run(m: &BitVec) -> bool {
    if m.is_zero() {
        return true;
    }
    let tz = crate::facts::known::trailing_zeros(m);
    let ones = crate::facts::known::count_ones(m);
    let run = crate::facts::known::bv_shl(&crate::facts::known::low_mask(m.width(), ones), tz);
    *m == run
}

fn detect_bit_perm(rows: &[Row], w: Width, valid_bits: usize) -> Option<SquarePlan> {
    let wb = usize::from(w.bits());
    // Check `pdep(base, mask)`: non-zero rows `i` are unit rows at columns `0, 1, ..., k - 1`.
    {
        let mut mask_limbs = [0u64; 8];
        let mut src_k = 0usize;
        let mut ok = true;
        for (i, r) in rows.iter().enumerate().take(wb) {
            if row_is_zero(r) {
                continue;
            }
            if src_k >= valid_bits || !is_unit_row(r, src_k) {
                ok = false;
                break;
            }
            mask_limbs[i >> 6] |= 1u64 << (i & 63);
            src_k += 1;
        }
        if ok && src_k >= 2 {
            let mask = BitVec::wrapping_from_limbs(w, &mask_limbs);
            if !is_single_run(&mask) {
                return Some(SquarePlan::BitPerm {
                    op: BinOp::Pdep,
                    mask,
                });
            }
        }
    }
    // Check `pext(base, mask)`: rows `0..k` are unit rows at strictly increasing columns `< valid_bits`.
    {
        let k = rows.iter().take_while(|r| !row_is_zero(r)).count();
        if k >= 2 && rows[k..wb].iter().all(row_is_zero) {
            let mut mask_limbs = [0u64; 8];
            let mut prev_col: Option<usize> = None;
            let mut ok = true;
            for r in rows.iter().take(k) {
                let Some(col) = (0..valid_bits).find(|&c| row_bit(r, c)) else {
                    ok = false;
                    break;
                };
                if !is_unit_row(r, col) || prev_col.is_some_and(|p| col <= p) {
                    ok = false;
                    break;
                }
                mask_limbs[col >> 6] |= 1u64 << (col & 63);
                prev_col = Some(col);
            }
            if ok {
                let mask = BitVec::wrapping_from_limbs(w, &mask_limbs);
                if !is_single_run(&mask) {
                    return Some(SquarePlan::BitPerm {
                        op: BinOp::Pext,
                        mask,
                    });
                }
            }
        }
    }
    None
}

enum AtomPlan {
    Same(u32, SquarePlan),
    Zext(u32, SquarePlan),
    Sext(u32),
    Slices(Vec<(u32, u16, u16, bool, SquarePlan)>),
    /// A map that reads only `len` bits of `x` from `lo` and writes only the low `len` bits:
    /// the square plan at width `len` over `extract<lo, len>(x)`, zero-extended.
    Low(u32, u16, Width, SquarePlan),
}

impl AtomPlan {
    fn cost(&self) -> u32 {
        match self {
            AtomPlan::Same(_, p) => p.cost(),
            AtomPlan::Zext(_, p) => 1 + p.cost(),
            AtomPlan::Sext(_) => 1,
            AtomPlan::Slices(chunks) => {
                let sum: u32 = chunks
                    .iter()
                    .map(|(_, _, _, need_zext, p)| 1 + u32::from(*need_zext) + p.cost())
                    .sum();
                sum + (chunks.len() as u32).saturating_sub(1)
            }
            AtomPlan::Low(_, _, _, p) => 2 + p.cost(),
        }
    }

    fn emit(&self, cx: &mut Context, w: Width) -> Result<u32, crate::Error> {
        let wb = w.bits();
        match self {
            AtomPlan::Same(x, p) => p.emit(cx, *x, w),
            AtomPlan::Zext(x, p) => {
                let z = cx.c_zext(*x, wb)?;
                p.emit(cx, z, w)
            }
            AtomPlan::Sext(x) => cx.c_sext(*x, wb),
            AtomPlan::Slices(chunks) => {
                let mut acc: Option<u32> = None;
                for (x, lo, len, need_zext, p) in chunks {
                    let s = cx.c_extract(*x, *lo, *len)?;
                    let base = if *need_zext { cx.c_zext(s, wb)? } else { s };
                    let e = p.emit(cx, base, w)?;
                    acc = Some(match acc {
                        None => e,
                        Some(a) => cx.c_bin(BinOp::Xor, a, e)?,
                    });
                }
                Ok(acc.expect("non-empty slices"))
            }
            AtomPlan::Low(x, lo, len, p) => {
                let s = cx.c_extract(*x, *lo, len.bits())?;
                let e = p.emit(cx, s, *len)?;
                cx.c_zext(e, wb)
            }
        }
    }
}

fn shift_cols_right(rows: &[Row], base: usize, len: usize) -> Rows {
    rows.iter()
        .map(|r| {
            let mut out = ZERO_ROW;
            for j in 0..len {
                if row_bit(r, base + j) {
                    row_set(&mut out, j);
                }
            }
            out
        })
        .collect()
}

fn col_bounds(rows: &[Row], wx: usize) -> Option<(usize, usize)> {
    let (mut lo, mut hi) = (wx, 0usize);
    for r in rows {
        if row_is_zero(r) {
            continue;
        }
        for j in 0..wx {
            if row_bit(r, j) {
                lo = lo.min(j);
                hi = hi.max(j);
            }
        }
    }
    (lo <= hi).then_some((lo, hi))
}

/// The narrowest word width [`AtomPlan::Low`] plans at.
const MIN_LOW_WIDTH: usize = 8;

/// The plan for atom `x`'s matrix `rows`: [`plan_wide`], or, where the map reads a
/// power-of-two window of `x` (of at least [`MIN_LOW_WIDTH`] bits) and writes only as many low
/// bits, and is there a sum of whole rotations of the window, [`AtomPlan::Low`] when that is
/// cheaper (a SHA-256 `Σ₀` of the low word of a 64-bit `x` is `zext<64>` of three 32-bit
/// rotations, where at 64 bits each rotation is two masked diagonals). A window of another
/// width, or one with masked terms, would only respell the wide plan in pieces the passes that
/// join slices into words no longer see as one. Without `low`, [`plan_wide`] alone.
fn plan_atom(x: u32, wx: usize, rows: &[Row], w: Width, low: bool) -> Option<AtomPlan> {
    let wide = plan_wide(x, wx, rows, w)?;
    if !low {
        return Some(wide);
    }
    let wb = usize::from(w.bits());
    let (lo_col, hi_col) = col_bounds(rows, wx)?;
    let high_row = rows.iter().rposition(|r| !row_is_zero(r))?;
    let len = (high_row + 1)
        .max(hi_col - lo_col + 1)
        .max(MIN_LOW_WIDTH)
        .next_power_of_two();
    if len >= wb || len >= wx {
        return Some(wide);
    }
    let Ok(lw) = Width::new(len as u16) else {
        return Some(wide);
    };
    let base = lo_col.min(wx - len);
    let sub = shift_cols_right(&rows[..len], base, len);
    let plan = plan_square(&sub, lw, len);
    let rotations = matches!(
        &plan,
        SquarePlan::Diags { pre: None, terms }
            if terms.iter().any(|t| matches!(t, DiagTerm::RotL(_)))
                && terms.iter().all(|t| matches!(t, DiagTerm::RotL(_) | DiagTerm::Id))
    );
    let low = AtomPlan::Low(x, base as u16, lw, plan);
    Some(if rotations && low.cost() < wide.cost() {
        low
    } else {
        wide
    })
}

fn plan_wide(x: u32, wx: usize, rows: &[Row], w: Width) -> Option<AtomPlan> {
    let wb = usize::from(w.bits());
    let (lo_col, hi_col) = col_bounds(rows, wx)?;
    if wx == wb {
        return Some(AtomPlan::Same(x, plan_square(rows, w, wb)));
    }
    if wx < wb {
        // Exact `sext<wb>(x)`: low `wx` rows are identity and high rows all read `wx - 1`.
        if (0..wx).all(|i| is_unit_row(&rows[i], i))
            && (wx..wb).all(|i| is_unit_row(&rows[i], wx - 1))
        {
            return Some(AtomPlan::Sext(x));
        }
        return Some(AtomPlan::Zext(x, plan_square(rows, w, wx)));
    }
    // `wx > wb`: if every used column fits in one `wb`-bit slice, extract once at width `wb`.
    if hi_col - lo_col < wb {
        let base = lo_col.min(wx - wb);
        let shifted = shift_cols_right(rows, base, wb);
        return Some(AtomPlan::Slices(vec![(
            x,
            base as u16,
            wb as u16,
            false,
            plan_square(&shifted, w, wb),
        )]));
    }
    // Otherwise partition `[0..wx)` into chunks of width `<= wb`.
    let mut chunks = Vec::new();
    let mut start = 0usize;
    while start < wx {
        let len = (wx - start).min(wb);
        let sub = shift_cols_right(rows, start, len);
        if sub.iter().any(|r| !row_is_zero(r)) {
            let need_zext = len < wb;
            chunks.push((
                x,
                start as u16,
                len as u16,
                need_zext,
                plan_square(&sub, w, len),
            ));
        }
        start += len;
    }
    (!chunks.is_empty()).then_some(AtomPlan::Slices(chunks))
}

/// Attempts to canonicalize one GF(2) region at `n`. When `allow_disjoint` crosses disjoint
/// `Or`/`Add` nodes, `require_cancel` restricts commitment to regions where at least one atom
/// cancels out (`plans.len() < atoms.len()`), avoiding replacing disjoint bit-assemblies with
/// multi-atom XOR/bswap spellings that hinder `shuffle` and `linear_mba`.
fn step_region(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    w: Width,
    allow_disjoint: bool,
    require_cancel: bool,
) -> Result<Option<Step>, Stop> {
    let Some((mut atoms, mut nodes, has_disjoint)) = collect_roots(cx, &[n], 2, allow_disjoint)
    else {
        return Ok(None);
    };
    if require_cancel && !has_disjoint {
        return Ok(None);
    }
    // Avoid peeling a constant flip (`x ^ K` or `~x`) off a shared node when `x` is a leaf atom
    // that enters the region exclusively through that single node: doing so never cancels `x` or
    // collapses any bit movement, and manufactures an extra constant XOR while breaking sharing.
    let mut has_leaf_flip = false;
    for &u in &nodes {
        if u == n {
            continue;
        }
        let un = cx.node(u);
        let flip_src = match un.op {
            OpCode::Not => Some(un.a),
            OpCode::Xor if cx.is_const(un.a) => Some(un.b),
            OpCode::Xor if cx.is_const(un.b) => Some(un.a),
            _ => None,
        };
        if flip_src.is_some_and(|x| atoms.contains(&x)) {
            has_leaf_flip = true;
            break;
        }
    }
    if has_leaf_flip {
        super::refresh_uses(r, cx)?;
        let mut promoted = false;
        for atom in &mut atoms {
            let x = *atom;
            let mut sole_parent: Option<u32> = None;
            let mut multiple = false;
            for &u in &nodes {
                let un = cx.node(u);
                for c in varying_children(cx, &un) {
                    if c == x {
                        if sole_parent.is_some() {
                            multiple = true;
                            break;
                        }
                        sole_parent = Some(u);
                    }
                }
                if multiple {
                    break;
                }
            }
            if !multiple
                && let Some(u) = sole_parent
                && u != n
                && r.life.live.uses(u).is_some_and(|uses| uses > 1)
            {
                let un = cx.node(u);
                let is_const_flip = un.op == OpCode::Not
                    || (un.op == OpCode::Xor && (cx.is_const(un.a) || cx.is_const(un.b)));
                if is_const_flip {
                    *atom = u;
                    nodes.retain(|&id| id != u);
                    promoted = true;
                }
            }
        }
        if promoted {
            if nodes.len() < 2 {
                return Ok(None);
            }
            atoms.sort_by(|a, b| cx.order(*a, *b));
        }
    }
    r.meter.charge(
        Counter::PassWork,
        (nodes.len() * atoms.len().max(1) * 3) as u64,
    )?;
    let Some(aff) = gf2::affine(cx, &atoms, &nodes) else {
        return Ok(None);
    };
    let plan_all = |low: bool| {
        let mut plans: Vec<AtomPlan> = Vec::new();
        for (idx, &x) in atoms.iter().enumerate() {
            if let Some(rows) = &aff.mats[idx]
                && let Some(p) = plan_atom(x, usize::from(cx.wid(x)), rows, w, low)
            {
                plans.push(p);
            }
        }
        plans
    };
    let estimate_of = |plans: &[AtomPlan]| {
        let konst_cost = if plans.is_empty() {
            1
        } else if aff.konst.is_zero() {
            0
        } else if aff.konst.is_ones() {
            1
        } else {
            2
        };
        let body_cost: u32 = plans.iter().map(AtomPlan::cost).sum();
        let joins = (plans.len() as u32).saturating_sub(1);
        body_cost + joins + konst_cost
    };
    // (Refused only weighing sharing: a decision sharing made, so provisional.)
    let refused = r.gf2.low_refused.contains_key(&n);
    let mut shared_fin = if refused {
        Fin::PROVISIONAL
    } else {
        Fin::FINAL
    };
    let mut plans = plan_all(!refused);
    if require_cancel && plans.len() > 1 && plans.len() >= atoms.len() {
        return Ok(None);
    }
    let mut estimate = estimate_of(&plans);
    // Constant collapse (`plans.is_empty()`) always commits; otherwise pre-reject when clearly
    // larger than everything the region could free.
    if !plans.is_empty() {
        if estimate >= 2 * nodes.len() as u32 {
            return Ok(None);
        }
        let mut verdict = worth_building(r, cx, n, &atoms, estimate)?;
        // A narrower plan is a second spelling of what the region's wide nodes compute: where
        // something outside the region reads any of them (whatever the commit rule counts),
        // they stay, and the narrow spelling beside them splits what the passes after see as
        // one (the nibble sums of a SHA-256 round read prefixes of the wide `Σ` terms). Asked
        // only of a plan that would be built (a wide one costs more, so it would not be), and
        // only weighing sharing: ignoring it, the region is the node's alone.
        if verdict.is_none()
            && !super::alone(r)
            && plans.iter().any(|p| matches!(p, AtomPlan::Low(..)))
        {
            let cap = nodes.len() as u32 + 1;
            let alone = super::dying_in(r, cx, n, false, cap, false)?;
            if super::dying_in(r, cx, n, false, cap, true)? < alone {
                shared_fin = Fin::PROVISIONAL;
                r.gf2.low_refused.insert(n, ());
                plans = plan_all(false);
                estimate = estimate_of(&plans);
                if estimate >= 2 * nodes.len() as u32 {
                    return Ok(Some(Step::Normal(shared_fin)));
                }
                verdict = worth_building(r, cx, n, &atoms, estimate)?;
            }
        }
        if let Some(f) = verdict {
            r.stats
                .passes
                .entry(PassKind::Xor.name())
                .or_default()
                .rejected_cost += 1;
            return Ok(Some(Step::Normal(f.and(shared_fin))));
        }
    }
    let before = cx.len() as u32;
    let konst = aff.konst;
    let e = r.build(cx, |cx| {
        let mut acc: Option<u32> = None;
        for p in &plans {
            let t = p.emit(cx, w)?;
            acc = Some(match acc {
                None => t,
                Some(a) => cx.c_bin(BinOp::Xor, a, t)?,
            });
        }
        let Some(body) = acc else {
            return cx.mk_const(&konst);
        };
        if konst.is_zero() {
            Ok(body)
        } else if konst.is_ones() {
            cx.c_un(UnOp::Not, body)
        } else {
            let k = cx.mk_const(&konst)?;
            cx.c_bin(BinOp::Xor, body, k)
        }
    })?;
    Ok(Some(finish(
        r,
        cx,
        PassKind::Xor,
        n,
        e,
        before,
        &atoms,
        shared_fin,
    )?))
}

/// The xor pass's GF(2)-affine canonicalizer at `n`, if it applies.
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let w = cx.width_of(n);
    if w.bits() == 0 || w.bits() > gf2::MAX_BITS || !can_root(cx, n) {
        return Ok(None);
    }
    let sum = summary_of(r, cx, n);
    if !sum.moves || sum.ops < 2 {
        return Ok(None);
    }
    let mut declined = None;
    if can_root_mode(cx, n, false) {
        match step_region(r, cx, n, w, false, false)? {
            Some(step @ Step::To(..)) => return Ok(Some(step)),
            other => declined = other,
        }
    }
    if sum.bloom.count_ones() as usize <= MAX_ATOMS
        && let Some(step) = step_region(r, cx, n, w, true, true)?
    {
        return Ok(Some(step));
    }
    Ok(declined)
}

/// Scratch state kept across a single `Runner` call.
#[derive(Default)]
pub(crate) struct State {
    pub(crate) summaries: Vec<Summary>,
    pub(crate) stack: Vec<(u32, bool)>,
    /// The region roots whose narrower plans were refused for sharing (asked once a root).
    pub(crate) low_refused: crate::hash::IdMap<u32, ()>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn live_columns_determine_diagonal_terms_across_limb_boundaries() {
        for wb in [63, 64, 65, 129] {
            let w = Width::new(wb as u16).unwrap();
            let valid = 19;
            let mut rows = vec![ZERO_ROW; wb];
            for (i, row) in rows.iter_mut().enumerate() {
                for k in [0, 1, wb - 4, wb - 3] {
                    let j = (i + wb - k) % wb;
                    if j < valid && (k != wb - 3 || i < k) {
                        row_set(row, j);
                    }
                }
                // A set coefficient outside the live input cannot contribute to a term.
                row_set(row, wb - 1);
            }
            assert!(matches!(
                build_diags(&rows, w, valid, |j| j).as_slice(),
                [DiagTerm::Id, DiagTerm::Shl(1), DiagTerm::RotL(k), DiagTerm::LShr(3)]
                    if *k == (wb - 4) as u32
            ));
        }
    }

    #[test]
    fn disjoint_or_cancels_or_consolidates_single_atom_without_breaking_shared_flips() {
        use crate::engine::{Budget, Engine, Run, Strategy};
        use crate::{ParseOptions, Width};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let o64 = ParseOptions::width(Width::W64);

        // 1. Multi-atom disjoint `Or` vs `Add` cancellation still collapses to 0.
        let mut cx = Context::new();
        let cancel = cx
            .parse(
                "((x & 0x0f0f0f0f0f0f0f0f) | (y & 0xf0f0f0f0f0f0f0f0)) \
                 ^ ((x & 0x0f0f0f0f0f0f0f0f) + (y & 0xf0f0f0f0f0f0f0f0))",
                &o64,
            )
            .unwrap();
        let out_cancel = engine
            .run(
                &mut cx,
                &[cancel],
                Run::default().with_per_call(Budget::fuel(1 << 13)),
            )
            .unwrap();
        assert!(
            cx.as_const(out_cancel.roots[0].expr)
                .unwrap()
                .unwrap()
                .is_zero()
        );

        // 2. Single-atom disjoint `Or` byte-swap assembly still collapses to `rotl(bswap(x), 32) & M`.
        let bs = cx
            .parse(
                "((x & 0x330000000000) << 8) | ((x & 0x8100000000) << 24) \
                 | ((x & 0xac000000000000) >>u 8)",
                &o64,
            )
            .unwrap();
        let out_bs = engine
            .run(
                &mut cx,
                &[bs],
                Run::default().with_per_call(Budget::fuel(1 << 13)),
            )
            .unwrap();
        let rendered_bs = cx.display(out_bs.roots[0].expr).to_string();
        assert!(
            rendered_bs.contains("bswap(x)"),
            "expected single-atom bswap collapse, got: {rendered_bs}"
        );

        // 3. Shared constant-XOR leaf (`p = x ^ K`) feeding a byte assembly must keep `p` intact
        //    rather than peeling `^ K` out into a separate constant XOR.
        let shared = cx
            .parse(
                "let p = x ^ 0xe024ac2ee35d7799; \
                 let lo = ((p >>u 48 & 255) | (p >>u 40 << 8)) & 65535; \
                 (p >>u 32 << 16 | lo) + p",
                &o64,
            )
            .unwrap();
        let out_shared = engine
            .run(
                &mut cx,
                &[shared],
                Run::default().with_per_call(Budget::fuel(1 << 13)),
            )
            .unwrap();
        let rendered_shared = cx.display(out_shared.roots[0].expr).to_string();
        assert!(
            !rendered_shared.contains("44068") && !rendered_shared.contains("0xac24"),
            "shared constant-XOR leaf should not be peeled out: {rendered_shared}"
        );

        // 4. `plan_square` must not select a multi-diagonal `Bswap` plan (e.g. odd-byte-rotated
        //    `bswap` fixed points mixed with another `bswap` diagonal).
        let w = Width::W64;
        let mut rows = vec![ZERO_ROW; 64];
        // Bytes 0 and 4 stay in place (fixed points of `rotl(bswap, 8)`), while bytes 1, 2, 3
        // map via `rotl(bswap, 40)` (`dst_byte = (7 - src_byte + 5) % 8 = (12 - src_byte) % 8`).
        for b in [0usize, 4] {
            for bit in 0..8 {
                row_set(&mut rows[b * 8 + bit], b * 8 + bit);
            }
        }
        for (dst, src) in [(1usize, 3usize), (2, 2), (3, 1)] {
            for bit in 0..8 {
                row_set(&mut rows[dst * 8 + bit], src * 8 + bit);
            }
        }
        let plan = plan_square(&rows, w, 64);
        assert!(
            !matches!(
                plan,
                SquarePlan::Diags {
                    pre: Some(UnOp::Bswap),
                    ref terms
                } if terms.len() > 1
            ),
            "plan_square must not emit multi-diagonal Bswap plans"
        );
    }

    /// The matrix of `zext<64>` of the sum of 32-bit right rotations of `x`'s low word by `ks`,
    /// with `extra` (row, column) coefficients added.
    fn low_rotations(ks: &[usize], extra: &[(usize, usize)]) -> Rows {
        let mut rows = vec![ZERO_ROW; 64];
        for &k in ks {
            for (i, row) in rows.iter_mut().enumerate().take(32) {
                row[0] ^= 1 << ((i + k) % 32);
            }
        }
        for &(i, j) in extra {
            row_set(&mut rows[i], j);
        }
        rows
    }

    #[test]
    fn low_word_map_plans_at_its_own_width() {
        let rows = low_rotations(&[2, 13, 22], &[]);
        match plan_atom(7, 64, &rows, Width::W64, true) {
            Some(AtomPlan::Low(7, 0, w, SquarePlan::Diags { pre: None, terms }))
                if w == Width::W32 =>
            {
                assert!(
                    terms.iter().all(|t| matches!(t, DiagTerm::RotL(_))),
                    "expected unmasked 32-bit rotations"
                );
                assert_eq!(terms.len(), 3);
            }
            _ => panic!("expected a 32-bit plan over the low word"),
        }
        // A coefficient writing bit 40 is outside the 32-bit square.
        let wide = low_rotations(&[2, 13, 22], &[(40, 3)]);
        assert!(!matches!(
            plan_atom(7, 64, &wide, Width::W64, true),
            Some(AtomPlan::Low(_, _, w, _)) if w == Width::W32
        ));
        // A low-word shift (`zext<64>(trunc<32>(x) << 3)`) is no sum of whole rotations: the
        // wide plan's shift and mask stay.
        let mut shifted = vec![ZERO_ROW; 64];
        for (i, row) in shifted.iter_mut().enumerate().take(32).skip(3) {
            row_set(row, i - 3);
        }
        assert!(!matches!(
            plan_atom(7, 64, &shifted, Width::W64, true),
            Some(AtomPlan::Low(..))
        ));
        // A coefficient reading bit 33 into the low word widens the window past 32 bits.
        let read_high = low_rotations(&[2, 13, 22], &[(0, 33)]);
        assert!(!matches!(
            plan_atom(7, 64, &read_high, Width::W64, true),
            Some(AtomPlan::Low(_, _, w, _)) if w == Width::W32
        ));
    }

    #[test]
    fn low_word_rotations_of_a_wide_value_fold_and_agree() {
        use crate::engine::{Budget, Engine, Run, Strategy};
        use crate::{ParseOptions, Width};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let o64 = ParseOptions::width(Width::W64);
        // SHA-256 `Σ₀` of the low word of `x`, each rotation spelled as a masked 64-bit
        // rotation and the zero-extended slice it wraps.
        let sigma = "rotl(x, 30) & 0xc0000000 ^ (rotl(x, 19) & 0xfff80000 ^ rotl(x, 10) & 0xfffffc00) \
                     ^ zext<64>(extract<22, 10>(x)) ^ zext<64>(extract<13, 19>(x)) \
                     ^ zext<64>(extract<2, 30>(x))";
        // The same with one more bit (bit 32 of `x`, in place) that a 32-bit plan cannot hold.
        let near = format!("{sigma} ^ x & 0x100000000");
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        let points: Vec<u64> = [
            0,
            u64::MAX,
            0x8000_0000,
            0x8000_0000_0000_0000,
            0xffff_ffff,
            0xffff_ffff_0000_0000,
            1,
        ]
        .into_iter()
        .chain((0..32).map(|_| next()))
        .collect();
        for (text, low) in [(sigma, true), (near.as_str(), false)] {
            let mut cx = Context::new();
            let e = cx.parse(text, &o64).unwrap();
            let out = engine
                .run(
                    &mut cx,
                    &[e],
                    Run::default().with_per_call(Budget::fuel(1 << 14)),
                )
                .unwrap();
            let got = out.roots[0].expr;
            let rendered = cx.display(got).to_string();
            if low {
                assert!(
                    rendered.starts_with("let %0 = trunc<32>(x);\nzext<64>(")
                        && ["rotl(%0, 10)", "rotl(%0, 19)", "rotl(%0, 30)"]
                            .iter()
                            .all(|t| rendered.contains(t))
                        && !rendered.contains('&'),
                    "{rendered}"
                );
            }
            for &xv in &points {
                let env =
                    crate::FnEnv(|_: &crate::SymbolKey, w| Some(BitVec::wrapping_from_u64(w, xv)));
                let vals = cx.eval(&[e, got], &env).unwrap();
                assert_eq!(
                    vals[0], vals[1],
                    "{text}: mismatch at x={xv:#x}: {rendered}"
                );
            }
        }
    }
}
