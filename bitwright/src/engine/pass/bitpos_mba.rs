#![cfg_attr(not(feature = "mba"), allow(dead_code))]
//! Bit-position-by-bit-position arbitrary-mask linear MBA normalization, constant proving, and
//! hidden-operand XOR completion (`xorsum`), operating directly on [`Context`] node indices.
//!
//! Unlike mask-partitioning solvers (which explode when many distinct constant masks fragment the
//! bit positions), every algorithm here treats constant bit masks as zero-cost per-bit constants:
//!
//! 1. **Bit-position constant proof** ([`decide_linear_const`]): when every output bit of a
//!    bitwise term reads its leaves at most at one leaf bit position, any linear combination
//!    satisfies `f(L) - f(0) == sum_j (f(L_j) - f(0)) (mod 2^W)`, proving constancy exactly in
//!    `1 + span * (2^n - 1)` evaluations with zero false positives and no SAT solver.
//! 2. **Bit-parallel arbitrary-mask normalizer** ([`normalize_linear`], [`normalize_linear_mod`]):
//!    bit-slices up to 8 variable slots (with `select` conditions, structural disjoint-bit-range
//!    slot packing, complement-sum folding, carry-free `add`/`sub`, and reverse-topological
//!    frontier cuts), runs a per-bit Möbius transform, and rebuilds constants, pure bitwise
//!    expressions, scaled bitwise forms `k + s * W`, or strictly smaller masked sums.
//! 3. **Hidden-operand XOR completion** ([`complete_xorsum`]): proves `S == ~p` (or `S == p`) on
//!    the contiguous low bits `q` may set via bit-position linear proving so `t + q - 2 * (S & q)`
//!    rewrites `S & q -> t & q` (and `~q & K -> K - q`), exposing `t ^ q`.

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroU32;

use crate::error::{Error, WidthError};
use crate::expr::{Context, Expr, Node, OpCode};
use crate::hash::{IdMap, IdSet};
use crate::ops::{BinOp, UnOp};
use crate::value::BitVec;
use crate::value::narrow::solve_mul_mod_u64;

/// Maximum supported variable slots for bit-parallel normalization (`2^8 = 256` truth-table entries).
const HARD_MAX_VARS: u8 = 8;
/// Stack-allocated fast-path slot limit (`2^5 = 32` entries = 256 bytes per table).
const STACK_VARS: usize = 5;
const STACK_SLOTS: usize = 1 << STACK_VARS;
/// Maximum leaves allowed during classification before pruning to live root cone.
const MAX_SEEN_LEAVES: usize = 64;
/// Maximum DAG size for recursive sub-constant queries.
const MAX_OWN_NODES: usize = 512;
/// Maximum bases tried by affine reparametrization (`u = base + b0`).
const MAX_REPARAMS: usize = 4;
/// Depth bound for `sum_form` affine-form inspection.
const SUM_DEPTH: u32 = 16;
/// Frontier cut search step limit and slack above `max_vars`.
const FRONTIER_STEPS: usize = 128;
const FRONTIER_SLACK: usize = 8;
/// Maximum `and` / `xor` candidates inspected by `complete_xorsum`.
const XORSUM_MAX_CANDIDATES: usize = 64;
/// Random sample points required before constructing a proof term in `complete_xorsum`.
const XORSUM_SAMPLES: u64 = 8;

/// Bit-position sentinel: bit reads no leaf bits (constant).
const POS_CONST: i16 = i16::MIN;
/// Bit-position sentinel: bit combines >= 2 distinct leaf bit positions.
const POS_MIXED: i16 = i16::MAX;

/// Configuration and deterministic budgets for single-pass bit-position linear MBA.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct LinearConfig {
    /// Maximum non-constant variable slots for bit-parallel normalization (`1..=8`, default `5`).
    pub max_vars: u8,
    /// Maximum independent leaves for bit-position constant proving (`1..=8`, default `4`).
    pub max_proof_leaves: u8,
    /// Maximum DAG nodes visited in a single call (default `4096`).
    pub max_nodes: u32,
    /// Deterministic work budget for classification visits, evaluations and Möbius operations (default `1 << 16`).
    pub max_work: u64,
    /// Descend through carry-free `add`/`sub`, constant shifts, and disjoint-bit slot packing
    /// (default `true`).
    pub expand_carry_free: bool,
    /// Run reverse-topological frontier cut search when full expansion overflows `max_vars`
    /// (default `true`).
    pub frontier_cuts: bool,
    /// Attempt hidden-operand `xorsum` completion (`S == ~p` on `mask(q)`) (default `true`).
    pub xorsum: bool,
    /// Maximum recursive sub-constant proof depth (`0` disables recursion; default `32`).
    pub max_proof_depth: u16,
    /// Maximum distinct masked terms emitted by normalization (default `16`).
    pub max_emitted_terms: u16,
}

setters!(LinearConfig {
    with_max_vars: max_vars: u8,
    with_max_proof_leaves: max_proof_leaves: u8,
    with_max_nodes: max_nodes: u32,
    with_max_work: max_work: u64,
    with_expand_carry_free: expand_carry_free: bool,
    with_frontier_cuts: frontier_cuts: bool,
    with_xorsum: xorsum: bool,
    with_max_proof_depth: max_proof_depth: u16,
    with_max_emitted_terms: max_emitted_terms: u16,
});

impl Default for LinearConfig {
    fn default() -> Self {
        LinearConfig {
            max_vars: 5,
            max_proof_leaves: 4,
            max_nodes: 4096,
            max_work: 1 << 16,
            expand_carry_free: true,
            frontier_cuts: true,
            xorsum: true,
            max_proof_depth: 32,
            max_emitted_terms: 16,
        }
    }
}

/// Reusable scratch buffers and depth-deterministic constant-proof memo for hot symbolic loops.
///
/// Automatically clears cached proofs if passed to a different [`Context`] or after a rollback.
#[derive(Debug, Default)]
pub struct LinearWorkspace {
    /// Set when any nested constant proof hits a cap. Engine callers reset this per candidate.
    pub(super) proof_cut: bool,
    arena_revision: Option<(NonZeroU32, u64)>,
    /// Depth-independent constant proofs: `node -> (answer_u64, proof_tree_height)`.
    const_memo: IdMap<u32, (Option<u64>, u16)>,
    /// Cached bounded DAG sizes (up to `MAX_OWN_NODES + 1`).
    size_memo: IdMap<u32, u16>,
    /// Reusable evaluation registers for flat compiled programs.
    eval_vals: Vec<u64>,
}

impl LinearWorkspace {
    /// Creates an empty reusable workspace.
    pub fn new() -> Self {
        Self::default()
    }

    /// Clears cached constant proofs and bounded DAG sizes while retaining allocated capacity.
    pub fn clear(&mut self) {
        self.arena_revision = None;
        self.proof_cut = false;
        self.const_memo.clear();
        self.size_memo.clear();
        self.eval_vals.clear();
    }

    fn sync_context(&mut self, cx: &Context) {
        let revision = cx.arena_revision();
        if self.arena_revision != Some(revision) {
            self.const_memo.clear();
            self.size_memo.clear();
            self.arena_revision = Some(revision);
        }
    }
}

/// Result of a single-pass [`normalize_linear`] call.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct LinearOutcome {
    /// Simplified expression (equals the input when unchanged).
    pub expr: Expr,
    /// `true` iff `expr != input`.
    pub changed: bool,
    /// Deterministic work units spent.
    pub work: u64,
}

// ============================================================================
// Public entry points (re-exported by `bitwright::mba`)
// ============================================================================

/// Single-pass bit-position arbitrary-mask linear MBA normalization on `e` (with optional
/// `xorsum` completion, `mba_mul_mod`, and frontier cut search).
///
/// Operates directly on `cx` without running a multi-round `Engine` or SAT solver. Returned
/// expressions are guaranteed equivalent to `e` for all inputs and strictly smaller in DAG size
/// whenever `changed == true`.
pub fn normalize_linear(
    cx: &mut Context,
    e: Expr,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
) -> Result<LinearOutcome, Error> {
    let id = cx.id(e)?;
    let (out, work) = normalize_linear_id(cx, id, cfg, ws)?;
    Ok(LinearOutcome {
        expr: cx.handle(out),
        changed: out != id,
        work,
    })
}

/// Single-pass bit-position linear MBA normalization valid modulo `2^valid_bits`
/// (`1 <= valid_bits <= width(e)`).
///
/// Returns `Ok(Some(simplified))` when `e` collapses modulo `2^valid_bits` (for instance, a
/// multiplier factor `(x << tz) * rhs` only needs `rhs` modulo `2^(W - tz)`).
pub fn normalize_linear_mod(
    cx: &mut Context,
    e: Expr,
    valid_bits: u16,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
) -> Result<Option<Expr>, Error> {
    let id = cx.id(e)?;
    let w = cx.wid(id);
    if valid_bits == 0 || valid_bits > w {
        return Ok(None);
    }
    let mut work = 0u64;
    let res = normalize_linear_mod_id(cx, id, valid_bits, cfg, ws, &mut work)?;
    Ok(res.map(|out| cx.handle(out)))
}

/// Exact bit-position constant proof (`f(L) - f(0) == sum_j (f(L_j) - f(0))`) with outer mask
/// peeling, affine reparametrization (`Reparam`), `MaskedSums`, and optional `xorsum` completion.
///
/// Returns `Ok(Some(c))` only with a zero-false-positive proof that `e == c` for every assignment
/// of its symbols; `Ok(None)` means undecided. Rolls back any temporary probe nodes built in `cx`.
pub fn decide_linear_const(
    cx: &mut Context,
    e: Expr,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
) -> Result<Option<BitVec>, Error> {
    let id = cx.id(e)?;
    let mut work = 0u64;
    decide_linear_const_id(cx, id, cfg, ws, &mut work)
}

/// Fast exact bit-position linear MBA equivalence check for `a == b` (or `(a & mask) == (b & mask)`).
///
/// Proves `(a - b) & mask == 0` without leaving temporary probe nodes in `cx`.
pub fn decide_linear_equal(
    cx: &mut Context,
    a: Expr,
    b: Expr,
    mask: Option<&BitVec>,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
) -> Result<bool, Error> {
    let (ia, ib) = (cx.id(a)?, cx.id(b)?);
    let (wa, wb) = (cx.wid(ia), cx.wid(ib));
    if wa != wb {
        return Err(WidthError::Mismatch {
            left: wa,
            right: wb,
        }
        .into());
    }
    if let Some(m) = mask
        && m.width().bits() != wa
    {
        return Err(WidthError::Mismatch {
            left: wa,
            right: m.width().bits(),
        }
        .into());
    }
    let mut work = 0u64;
    decide_linear_equal_id(cx, ia, ib, mask, cfg, ws, &mut work)
}

/// Standalone hidden-operand XOR completion (`S & q -> t & q` and `~q & K -> K - q`).
///
/// Returns `Ok(Some(rewritten))` when at least one hidden-operand XOR product was proved via
/// bit-position linear proving and rewritten.
pub fn complete_xorsum(
    cx: &mut Context,
    e: Expr,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
) -> Result<Option<Expr>, Error> {
    let id = cx.id(e)?;
    let mut work = 0u64;
    let out = complete_xorsum_id(cx, id, cfg, ws, &mut work)?;
    Ok(out.map(|n| cx.handle(n)))
}

// ============================================================================
// Internal helpers & shared utilities
// ============================================================================

#[inline]
fn low_u64(bits: u16) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

#[inline]
fn const_u64(cx: &Context, id: u32) -> Option<u64> {
    let w = cx.wid(id);
    if w == 0 || w > 64 {
        return None;
    }
    cx.const_val(id)
        .and_then(|v| v.to_u64())
        .map(|v| v & low_u64(w))
}

#[inline]
fn node_kids(cx: &Context, id: u32) -> ([u32; 3], usize) {
    let mut out = [0u32; 3];
    let mut len = 0usize;
    for c in cx.node(id).children() {
        out[len] = c;
        len += 1;
    }
    (out, len)
}

/// Counts distinct reachable nodes in `cx` starting from `root`, stopping at `cap`.
fn dag_size_u32(cx: &Context, root: u32, cap: usize) -> usize {
    dag_size_with(cx, root, cap, &mut || Some(())).unwrap()
}

fn dag_size_with(
    cx: &Context,
    root: u32,
    cap: usize,
    visit: &mut impl FnMut() -> Option<()>,
) -> Option<usize> {
    let mut seen: IdSet<u32> = IdSet::default();
    let mut stack = vec![root];
    while let Some(n) = stack.pop() {
        visit()?;
        if !seen.insert(n) {
            continue;
        }
        if seen.len() >= cap {
            return Some(cap);
        }
        let node = cx.node(n);
        for c in node.children() {
            if !seen.contains(&c) {
                stack.push(c);
            }
        }
    }
    Some(seen.len())
}

/// Lightweight pure-`u64` known-bits domain for unconditional soundness inside classification
/// (leaves are always `Kb::unknown(w)` — never reading external `declared_known` or `Assumptions`).
#[derive(Copy, Clone, Debug)]
struct Kb {
    zero: u64,
    one: u64,
}

impl Kb {
    #[inline]
    fn unknown(_w: u16) -> Self {
        Kb { zero: 0, one: 0 }
    }

    #[inline]
    fn constant(v: u64, w: u16) -> Self {
        let m = low_u64(w);
        let v = v & m;
        Kb {
            zero: (!v) & m,
            one: v,
        }
    }

    #[inline]
    fn known(self, w: u16) -> u64 {
        (self.zero | self.one) & low_u64(w)
    }

    #[inline]
    fn may_one(self, w: u16) -> u64 {
        (!self.zero) & low_u64(w)
    }

    #[inline]
    fn as_const(self, w: u16) -> Option<u64> {
        let m = low_u64(w);
        ((self.zero | self.one) & m == m).then_some(self.one & m)
    }
}

/// Sound pure-`u64` known-bits transfer over unconstrained leaves.
fn kb_transfer(cx: &Context, id: u32, a_kb: &[Kb]) -> Kb {
    let n = cx.node(id);
    let w = n.width;
    let m = low_u64(w);
    match n.op {
        OpCode::Not => {
            let a = a_kb[0];
            Kb {
                zero: a.one & m,
                one: a.zero & m,
            }
        }
        OpCode::And => {
            let (a, b) = (a_kb[0], a_kb[1]);
            Kb {
                zero: (a.zero | b.zero) & m,
                one: (a.one & b.one) & m,
            }
        }
        OpCode::Or => {
            let (a, b) = (a_kb[0], a_kb[1]);
            Kb {
                zero: (a.zero & b.zero) & m,
                one: (a.one | b.one) & m,
            }
        }
        OpCode::Xor => {
            let (a, b) = (a_kb[0], a_kb[1]);
            Kb {
                zero: ((a.zero & b.zero) | (a.one & b.one)) & m,
                one: ((a.zero & b.one) | (a.one & b.zero)) & m,
            }
        }
        OpCode::Add => kb_add(a_kb[0], a_kb[1], false, w),
        OpCode::Sub => {
            let nb = Kb {
                zero: a_kb[1].one & m,
                one: a_kb[1].zero & m,
            };
            kb_add(a_kb[0], nb, true, w)
        }
        OpCode::Neg => {
            let na = Kb {
                zero: a_kb[0].one & m,
                one: a_kb[0].zero & m,
            };
            kb_add(Kb::constant(0, w), na, true, w)
        }
        OpCode::Mul => {
            if let Some(c) = a_kb[1].as_const(w) {
                kb_mul_const(a_kb[0], c, w)
            } else if let Some(c) = a_kb[0].as_const(w) {
                kb_mul_const(a_kb[1], c, w)
            } else {
                let tz =
                    (a_kb[0].zero.trailing_ones() + a_kb[1].zero.trailing_ones()).min(u32::from(w));
                Kb {
                    zero: low_u64(tz as u16),
                    one: 0,
                }
            }
        }
        OpCode::Shl => {
            if let Some(s) = a_kb[1].as_const(w) {
                if s >= u64::from(w) {
                    Kb::constant(0, w)
                } else {
                    let s = s as u32;
                    Kb {
                        zero: ((a_kb[0].zero << s) | low_u64(s as u16)) & m,
                        one: (a_kb[0].one << s) & m,
                    }
                }
            } else {
                Kb::unknown(w)
            }
        }
        OpCode::LShr => {
            if let Some(s) = a_kb[1].as_const(w) {
                if s >= u64::from(w) {
                    Kb::constant(0, w)
                } else {
                    let s = s as u32;
                    let hi_zero = m & !low_u64(w - s as u16);
                    Kb {
                        zero: ((a_kb[0].zero >> s) | hi_zero) & m,
                        one: (a_kb[0].one >> s) & m,
                    }
                }
            } else {
                Kb::unknown(w)
            }
        }
        OpCode::AShr => {
            if let Some(s) = a_kb[1].as_const(w) {
                let aw = w;
                let s = s.min(u64::from(aw - 1)) as u32;
                let sign = aw - 1;
                let hi_mask = m & !low_u64(aw - s as u16);
                let sz = if (a_kb[0].zero >> sign) & 1 == 1 {
                    hi_mask
                } else {
                    0
                };
                let so = if (a_kb[0].one >> sign) & 1 == 1 {
                    hi_mask
                } else {
                    0
                };
                Kb {
                    zero: ((a_kb[0].zero >> s) | sz) & m,
                    one: ((a_kb[0].one >> s) | so) & m,
                }
            } else {
                Kb::unknown(w)
            }
        }
        OpCode::RotL | OpCode::RotR => {
            if let Some(s) = a_kb[1].as_const(w) {
                let r = (s % u64::from(w)) as u32;
                let r = if n.op == OpCode::RotL {
                    r
                } else {
                    (u32::from(w) - r) % u32::from(w)
                };
                let rot = |v: u64| {
                    if r == 0 {
                        v & m
                    } else {
                        ((v << r) | (v >> (u32::from(w) - r))) & m
                    }
                };
                Kb {
                    zero: rot(a_kb[0].zero),
                    one: rot(a_kb[0].one),
                }
            } else {
                Kb::unknown(w)
            }
        }
        OpCode::Bswap if w.is_multiple_of(8) => {
            let sh = 64 - u32::from(w);
            Kb {
                zero: (a_kb[0].zero.swap_bytes() >> sh) & m,
                one: (a_kb[0].one.swap_bytes() >> sh) & m,
            }
        }
        OpCode::BitRev => {
            let sh = 64 - u32::from(w);
            Kb {
                zero: (a_kb[0].zero.reverse_bits() >> sh) & m,
                one: (a_kb[0].one.reverse_bits() >> sh) & m,
            }
        }
        OpCode::Zext => {
            let aw = cx.wid(n.a);
            let hi_zero = m & !low_u64(aw);
            Kb {
                zero: (a_kb[0].zero | hi_zero) & m,
                one: a_kb[0].one & low_u64(aw),
            }
        }
        OpCode::Sext => {
            let aw = cx.wid(n.a);
            let hi_mask = m & !low_u64(aw);
            let sign = aw - 1;
            let sz = if (a_kb[0].zero >> sign) & 1 == 1 {
                hi_mask
            } else {
                0
            };
            let so = if (a_kb[0].one >> sign) & 1 == 1 {
                hi_mask
            } else {
                0
            };
            Kb {
                zero: (a_kb[0].zero | sz) & m,
                one: (a_kb[0].one | so) & m,
            }
        }
        OpCode::Extract => {
            let lo = n.b;
            let aw = cx.wid(n.a);
            if aw == 0 || aw > 64 || lo >= u32::from(aw) {
                Kb::unknown(w)
            } else {
                Kb {
                    zero: (a_kb[0].zero >> lo) & m,
                    one: (a_kb[0].one >> lo) & m,
                }
            }
        }
        OpCode::Concat => {
            let lw = cx.wid(n.b);
            Kb {
                zero: ((a_kb[0].zero << lw) | a_kb[1].zero) & m,
                one: ((a_kb[0].one << lw) | a_kb[1].one) & m,
            }
        }
        OpCode::Pext => {
            if let Some(mask) = a_kb[1].as_const(w) {
                let mask = mask & m;
                let pop = mask.count_ones() as u16;
                let hi_zero = m & !low_u64(pop);
                Kb {
                    zero: (pext_u64(a_kb[0].zero, mask) | hi_zero) & m,
                    one: pext_u64(a_kb[0].one, mask) & m,
                }
            } else {
                Kb::unknown(w)
            }
        }
        OpCode::Pdep => {
            if let Some(mask) = a_kb[1].as_const(w) {
                let mask = mask & m;
                Kb {
                    zero: (pdep_u64(a_kb[0].zero, mask) | (!mask)) & m,
                    one: pdep_u64(a_kb[0].one, mask) & m,
                }
            } else {
                Kb::unknown(w)
            }
        }
        OpCode::Select => Kb {
            zero: (a_kb[1].zero & a_kb[2].zero) & m,
            one: (a_kb[1].one & a_kb[2].one) & m,
        },
        _ => Kb::unknown(w),
    }
}

#[inline]
fn kb_add(a: Kb, b: Kb, carry_in: bool, w: u16) -> Kb {
    let m = low_u64(w);
    let cin = u64::from(carry_in);
    let a_max = (!a.zero) & m;
    let b_max = (!b.zero) & m;
    let sum_min = a.one.wrapping_add(b.one).wrapping_add(cin);
    let sum_max = a_max.wrapping_add(b_max).wrapping_add(cin);
    let known_same = !(sum_min ^ sum_max);
    // Bits where inputs are known and carries cannot vary:
    let a_unk = !(a.zero | a.one) & m;
    let b_unk = !(b.zero | b.one) & m;
    let carry_var = (sum_min ^ a.one ^ b.one) ^ (sum_max ^ a_max ^ b_max);
    let known = known_same & !a_unk & !b_unk & !carry_var & m;
    Kb {
        zero: known & !sum_min,
        one: known & sum_min,
    }
}

fn kb_mul_const(a: Kb, c: u64, w: u16) -> Kb {
    let m = low_u64(w);
    let c = c & m;
    if c == 0 {
        return Kb::constant(0, w);
    }
    if c.is_power_of_two() {
        let s = c.trailing_zeros();
        return Kb {
            zero: ((a.zero << s) | low_u64(s as u16)) & m,
            one: (a.one << s) & m,
        };
    }
    if let Some(av) = a.as_const(w) {
        return Kb::constant(av.wrapping_mul(c), w);
    }
    let tz = (c.trailing_zeros() + a.zero.trailing_ones()).min(u32::from(w));
    Kb {
        zero: low_u64(tz as u16),
        one: 0,
    }
}

#[inline]
fn pext_u64(val: u64, mut mask: u64) -> u64 {
    let mut out = 0u64;
    let mut dst = 0u32;
    while mask != 0 {
        let bit = mask.trailing_zeros();
        mask &= mask - 1;
        if (val >> bit) & 1 != 0 {
            out |= 1u64 << dst;
        }
        dst += 1;
    }
    out
}

#[inline]
fn pdep_u64(val: u64, mut mask: u64) -> u64 {
    let mut out = 0u64;
    let mut src = 0u32;
    while mask != 0 {
        let bit = mask.trailing_zeros();
        mask &= mask - 1;
        if (val >> src) & 1 != 0 {
            out |= 1u64 << bit;
        }
        src += 1;
    }
    out
}

/// Splits a 64-bit mask into up to 8 contiguous 1-bit runs `(lo_bit, len)`, low bits first.
/// Returns `None` if `mask` has more than 8 disjoint runs.
fn mask_bit_runs(mut mask: u64) -> Option<([(u16, u16); 8], usize)> {
    let mut runs = [(0u16, 0u16); 8];
    let mut n = 0usize;
    while mask != 0 {
        if n >= 8 {
            return None;
        }
        let lo = mask.trailing_zeros() as u16;
        let len = (mask >> lo).trailing_ones() as u16;
        runs[n] = (lo, len);
        n += 1;
        mask &= !(low_u64(len) << lo);
    }
    Some((runs, n))
}

/// Checks if `a + k (mod 2^valid_bits)` is strictly bitwise (deterministic carry into every bit
/// `0..valid_bits`, with the top bit `valid_bits - 1` permitted to flip since its carry-out is
/// discarded). Returns `(keep, flip, set)` such that `(a + k) & m == ((a & keep) ^ flip) | set`.
fn add_const_bitwise(ka: Kb, k: u64, valid_bits: u16) -> Option<(u64, u64, u64)> {
    let (mut keep, mut flip, mut set) = (0u64, 0u64, 0u64);
    let mut carry = 0u8;
    for i in 0..valid_bits {
        let bit = 1u64 << i;
        let kb = ((k >> i) & 1) as u8;
        let a_is_0 = (ka.zero & bit) != 0;
        let a_is_1 = (ka.one & bit) != 0;
        if a_is_0 || a_is_1 {
            let ab = u8::from(a_is_1);
            let s = ab + kb + carry;
            if (s & 1) != 0 {
                set |= bit;
            }
            carry = s >> 1;
        } else {
            let kc = kb + carry;
            if i + 1 == valid_bits {
                keep |= bit;
                if (kc & 1) != 0 {
                    flip |= bit;
                }
                carry = 0;
            } else {
                match kc {
                    0 => {
                        keep |= bit;
                        carry = 0;
                    }
                    2 => {
                        keep |= bit;
                        carry = 1;
                    }
                    _ => return None,
                }
            }
        }
    }
    Some((keep, flip, set))
}

// ============================================================================
// Part 1: Bit-Position Constant Prover (`decide_linear_const`)
// ============================================================================

#[derive(Clone)]
enum Part {
    Const(u64),
    /// Per output bit `j`, the offset `d` such that bit `j` reads leaf bit `j + d`, or
    /// `POS_CONST` (constant) / `POS_MIXED` (mixes >= 2 leaf bit positions).
    Bitwise(Vec<i16>),
    /// Valid linear MBA on the low `.0` bits.
    Linear(u16),
    /// Free variable leaf.
    Leaf,
    /// Affine reparametrization base (`base = u - b0`).
    Base,
}

impl Part {
    fn local(&self) -> bool {
        match self {
            Part::Const(_) | Part::Leaf => true,
            Part::Bitwise(bits) => bits.iter().all(|&d| d == POS_CONST || d == 0),
            Part::Linear(_) | Part::Base => false,
        }
    }

    fn upward(&self) -> bool {
        match self {
            Part::Bitwise(bits) => bits.iter().all(|&d| d == POS_CONST || d <= 0),
            _ => true,
        }
    }

    fn bits(&self, w: u16) -> Option<Vec<i16>> {
        match self {
            Part::Const(_) => Some(vec![POS_CONST; usize::from(w)]),
            Part::Leaf => Some(vec![0; usize::from(w)]),
            Part::Bitwise(b) => Some(b.clone()),
            Part::Linear(_) | Part::Base => None,
        }
    }
}

#[derive(Copy, Clone)]
enum ProgOp {
    Const(u64),
    Leaf,
    Copy(usize),
    Not(usize),
    Neg(usize),
    And(usize, usize),
    Or(usize, usize),
    Xor(usize, usize),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Shl(usize, usize, u16),
    LShr(usize, usize, u16),
    AShr(usize, usize, u16),
    RotL(usize, usize, u16),
    RotR(usize, usize, u16),
    Bswap(usize, u16),
    BitRev(usize, u16),
    Zext(usize),
    Sext(usize, u16),
    Extract(usize, u32),
    Concat(usize, usize, u16),
    Pext(usize, usize),
    Pdep(usize, usize),
}

#[inline]
fn eval_prog(prog: &[(ProgOp, u64)], vals: &mut [u64]) -> u64 {
    for (slot, &(op, mask)) in prog.iter().enumerate() {
        let v = match op {
            ProgOp::Const(k) => k,
            ProgOp::Leaf => continue,
            ProgOp::Copy(a) => vals[a],
            ProgOp::Not(a) => !vals[a],
            ProgOp::Neg(a) => vals[a].wrapping_neg(),
            ProgOp::And(a, b) => vals[a] & vals[b],
            ProgOp::Or(a, b) => vals[a] | vals[b],
            ProgOp::Xor(a, b) => vals[a] ^ vals[b],
            ProgOp::Add(a, b) => vals[a].wrapping_add(vals[b]),
            ProgOp::Sub(a, b) => vals[a].wrapping_sub(vals[b]),
            ProgOp::Mul(a, b) => vals[a].wrapping_mul(vals[b]),
            ProgOp::Shl(a, b, w) => {
                let s = vals[b];
                if s >= u64::from(w) { 0 } else { vals[a] << s }
            }
            ProgOp::LShr(a, b, w) => {
                let s = vals[b];
                if s >= u64::from(w) { 0 } else { vals[a] >> s }
            }
            ProgOp::AShr(a, b, w) => {
                let s = vals[b];
                let sh = 64 - u32::from(w);
                let signed = ((vals[a] << sh) as i64) >> sh;
                let eff = s.min(u64::from(w - 1)) as u32;
                (signed >> eff) as u64
            }
            ProgOp::RotL(a, b, w) => {
                let r = (vals[b] % u64::from(w)) as u32;
                if r == 0 {
                    vals[a]
                } else {
                    (vals[a] << r) | (vals[a] >> (u32::from(w) - r))
                }
            }
            ProgOp::RotR(a, b, w) => {
                let r = (vals[b] % u64::from(w)) as u32;
                if r == 0 {
                    vals[a]
                } else {
                    (vals[a] >> r) | (vals[a] << (u32::from(w) - r))
                }
            }
            ProgOp::Bswap(a, w) => vals[a].swap_bytes() >> (64 - u32::from(w)),
            ProgOp::BitRev(a, w) => vals[a].reverse_bits() >> (64 - u32::from(w)),
            ProgOp::Zext(a) => vals[a],
            ProgOp::Sext(a, aw) => {
                let sh = 64 - u32::from(aw);
                (((vals[a] << sh) as i64) >> sh) as u64
            }
            ProgOp::Extract(a, lo) => {
                if lo >= 64 {
                    0
                } else {
                    vals[a] >> lo
                }
            }
            ProgOp::Concat(hi, lo, lw) => (vals[hi] << lw) | vals[lo],
            ProgOp::Pext(a, b) => pext_u64(vals[a], vals[b]),
            ProgOp::Pdep(a, b) => pdep_u64(vals[a], vals[b]),
        };
        vals[slot] = v & mask;
    }
    *vals.last().unwrap_or(&0)
}

struct Ask<'a> {
    ws: &'a mut LinearWorkspace,
    reserve: &'a mut dyn FnMut(u64) -> bool,
    stopped: bool,
    cfg: &'a LinearConfig,
    work: &'a mut u64,
    depth: u16,
    deepest: u16,
    cut: bool,
    cut_answers: IdMap<(u32, u16), (Option<u64>, u16)>,
}

impl Ask<'_> {
    fn charge(&mut self, units: u64) -> Option<()> {
        if units > self.cfg.max_work.saturating_sub(*self.work) {
            self.cut = true;
            return None;
        }
        if self.stopped || !(self.reserve)(units) {
            self.stopped = true;
            self.cut = true;
            return None;
        }
        *self.work += units;
        Some(())
    }

    fn own_size(&mut self, cx: &Context, n: u32) -> Option<usize> {
        if let Some(&size) = self.ws.size_memo.get(&n) {
            return Some(usize::from(size));
        }
        let limit = MAX_OWN_NODES.min(self.cfg.max_nodes as usize);
        let size = dag_size_with(cx, n, limit + 1, &mut || self.charge(1))?;
        if size > limit && limit < MAX_OWN_NODES {
            self.cut = true;
            return Some(MAX_OWN_NODES + 1);
        }
        self.ws.size_memo.insert(n, size as u16);
        Some(size)
    }

    fn constant(&mut self, cx: &Context, e: u32) -> Option<u64> {
        let w = cx.wid(e);
        if w == 0 || w > 64 {
            return None;
        }
        if let Some(k) = const_u64(cx, e) {
            return Some(k);
        }
        let max_depth = self.cfg.max_proof_depth;
        if let Some(&(r, height)) = self.ws.const_memo.get(&e)
            && self.depth.saturating_add(height) <= max_depth
        {
            self.deepest = self
                .deepest
                .max(self.depth.saturating_add(height).saturating_sub(1));
            return r;
        }
        if self.depth >= max_depth || *self.work >= self.cfg.max_work {
            self.cut = true;
            return None;
        }
        let at = self.depth;
        if let Some(&(r, deepest)) = self.cut_answers.get(&(e, at)) {
            self.cut = true;
            self.deepest = self.deepest.max(deepest);
            return r;
        }
        let outer_cut = core::mem::replace(&mut self.cut, false);
        let outer_deepest = core::mem::replace(&mut self.deepest, at);
        self.depth += 1;
        let r = linear_constant_new(cx, e, self);
        self.depth -= 1;
        if self.cut {
            self.cut_answers.insert((e, at), (r, self.deepest));
        } else {
            let h = self.deepest.saturating_sub(at).saturating_add(1);
            self.ws.const_memo.insert(e, (r, h));
        }
        self.cut |= outer_cut;
        self.deepest = self.deepest.max(outer_deepest);
        r
    }
}

pub(crate) fn prove_linear_constant_u64(
    cx: &Context,
    e: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Option<u64> {
    prove_linear_constant_with(cx, e, cfg, ws, work, &mut |_| true)
}

pub(crate) fn prove_linear_constant_with(
    cx: &Context,
    e: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
    reserve: &mut dyn FnMut(u64) -> bool,
) -> Option<u64> {
    let w = cx.wid(e);
    if w == 0 || w > 64 {
        return None;
    }
    if let Some(k) = const_u64(cx, e) {
        return Some(k);
    }
    ws.sync_context(cx);
    let mut ask = Ask {
        ws,
        reserve,
        stopped: false,
        cfg,
        work,
        depth: 0,
        deepest: 0,
        cut: false,
        cut_answers: IdMap::default(),
    };
    let result = ask.constant(cx, e);
    ask.ws.proof_cut |= ask.cut;
    result
}

pub(crate) fn decide_linear_const_id(
    cx: &mut Context,
    id: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Result<Option<BitVec>, Error> {
    let w = cx.wid(id);
    if w == 0 || w > 64 {
        return Ok(None);
    }
    let width = cx.width_of(id);
    if let Some(v) = prove_linear_constant_u64(cx, id, cfg, ws, work) {
        return Ok(Some(BitVec::wrapping_from_u64(width, v)));
    }
    if cfg.xorsum && *work < cfg.max_work {
        let cp = cx.checkpoint();
        let completed = complete_xorsum_id(cx, id, cfg, ws, work)?;
        let ans = completed.and_then(|c| prove_linear_constant_u64(cx, c, cfg, ws, work));
        cx.rollback(cp)?;
        ws.sync_context(cx);
        if let Some(v) = ans {
            return Ok(Some(BitVec::wrapping_from_u64(width, v)));
        }
    }
    Ok(None)
}

pub(crate) fn decide_linear_equal_id(
    cx: &mut Context,
    a: u32,
    b: u32,
    mask: Option<&BitVec>,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Result<bool, Error> {
    if a == b {
        return Ok(true);
    }
    let w = cx.wid(a);
    if w == 0 || w > 64 {
        return Ok(false);
    }
    let cp = cx.checkpoint();
    let res = (|| -> Result<bool, Error> {
        let diff = cx.c_bin(BinOp::Sub, a, b)?;
        let target = match mask {
            Some(m) => {
                let mc = cx.mk_const(m)?;
                cx.c_bin(BinOp::And, diff, mc)?
            }
            None => diff,
        };
        if let Some(v) = prove_linear_constant_u64(cx, target, cfg, ws, work) {
            return Ok(v == 0);
        }
        if cfg.xorsum
            && *work < cfg.max_work
            && let Some(c) = complete_xorsum_id(cx, target, cfg, ws, work)?
            && let Some(v) = prove_linear_constant_u64(cx, c, cfg, ws, work)
        {
            return Ok(v == 0);
        }
        if *work < cfg.max_work {
            let valid_bits = match mask {
                None => Some(w),
                Some(mv) => mv.to_u64().and_then(|mm| {
                    if mm == 0 {
                        None
                    } else if mm == low_u64(w) {
                        Some(w)
                    } else if mm.wrapping_add(1).is_power_of_two() {
                        Some(mm.count_ones() as u16)
                    } else {
                        None
                    }
                }),
            };
            if let Some(vb) = valid_bits
                && let Some(norm) = normalize_linear_mod_id(cx, diff, vb, cfg, ws, work)?
                && const_u64(cx, norm) == Some(0)
            {
                return Ok(true);
            }
        }
        Ok(false)
    })();
    cx.rollback(cp)?;
    ws.sync_context(cx);
    res
}

fn linear_constant_new(cx: &Context, e: u32, ask: &mut Ask<'_>) -> Option<u64> {
    if let Some(k) = const_u64(cx, e) {
        return Some(k);
    }
    let mut tried = None;
    for prove_masks in [true, false] {
        let (chain, core, need) = peel(cx, e, prove_masks, ask)?;
        if need == 0 {
            return apply_peel(cx, &chain, 0);
        }
        if tried == Some(core) {
            break;
        }
        if let Some(v) = core_constant(cx, core, need, ask) {
            return apply_peel(cx, &chain, v);
        }
        tried = Some(core);
    }
    None
}

fn core_constant(cx: &Context, core: u32, need: u64, ask: &mut Ask<'_>) -> Option<u64> {
    for strict in [false, true] {
        if ask.stopped || *ask.work >= ask.cfg.max_work {
            ask.cut = true;
            return None;
        }
        if let Some((order, parts)) = classify(cx, core, ask, (None, None), strict)
            && let Some(v) = test_constant(cx, core, need, &order, &parts, (None, None), ask)
        {
            return Some(v);
        }
    }
    // Both changes of variables discover their candidates at AND, OR or XOR sites.
    use crate::engine::dispatch::bit;
    if cx.meta[core as usize].ops & (bit(OpCode::And) | bit(OpCode::Or) | bit(OpCode::Xor)) == 0 {
        return None;
    }
    if !ask.stopped && *ask.work < ask.cfg.max_work {
        for r in find_reparams(cx, core, ask).unwrap_or_default() {
            for strict in [false, true] {
                if ask.stopped || *ask.work >= ask.cfg.max_work {
                    ask.cut = true;
                    return None;
                }
                if let Some((order, parts)) = classify(cx, core, ask, (Some(&r), None), strict)
                    && let Some(v) =
                        test_constant(cx, core, need, &order, &parts, (Some(&r), None), ask)
                {
                    return Some(v);
                }
            }
        }
    }
    if !ask.stopped
        && *ask.work < ask.cfg.max_work
        && let Some(sums) = find_masked_sums(cx, core, ask)
    {
        for strict in [false, true] {
            if ask.stopped || *ask.work >= ask.cfg.max_work {
                ask.cut = true;
                return None;
            }
            if let Some((order, parts)) = classify(cx, core, ask, (None, Some(&sums)), strict)
                && let Some(v) =
                    test_constant(cx, core, need, &order, &parts, (None, Some(&sums)), ask)
            {
                return Some(v);
            }
        }
    }
    None
}

type PeelChain = (Vec<(u32, u64)>, u32, u64);

fn peel(cx: &Context, e: u32, prove_masks: bool, ask: &mut Ask<'_>) -> Option<PeelChain> {
    let mut n = e;
    let w0 = cx.wid(n);
    if w0 == 0 || w0 > 64 {
        return None;
    }
    let mut need = low_u64(w0);
    let mut chain = Vec::new();
    loop {
        if chain.len() >= ask.cfg.max_nodes as usize {
            ask.cut = true;
            return None;
        }
        ask.charge(1)?;
        let node = cx.node(n);
        let w = node.width;
        if w == 0 || w > 64 {
            break;
        }
        let inner = match node.op {
            OpCode::Not => Some((node.a, need, low_u64(w))),
            OpCode::And | OpCode::Or | OpCode::Xor => {
                let (ka, kb) = (const_u64(cx, node.a), const_u64(cx, node.b));
                let mut either = match (ka, kb) {
                    (Some(c), None) => Some((node.b, c)),
                    (None, Some(c)) => Some((node.a, c)),
                    _ => None,
                };
                if either.is_none() && ka.is_none() && kb.is_none() && prove_masks {
                    let sa = ask.own_size(cx, node.a)?;
                    let sb = ask.own_size(cx, node.b)?;
                    let (first, second) = if sa <= sb {
                        ((node.a, sa), (node.b, sb))
                    } else {
                        ((node.b, sb), (node.a, sa))
                    };
                    if first.1 <= MAX_OWN_NODES
                        && let Some(c) = ask.constant(cx, first.0)
                    {
                        either = Some((second.0, c));
                    } else if second.1 <= MAX_OWN_NODES
                        && let Some(c) = ask.constant(cx, second.0)
                    {
                        either = Some((first.0, c));
                    }
                }
                either.map(|(other, c)| match node.op {
                    OpCode::And => (other, need & c, c),
                    OpCode::Or => (other, need & !c, c),
                    _ => (other, need, c),
                })
            }
            OpCode::LShr => const_u64(cx, node.b).and_then(|sh| {
                let aw = cx.wid(node.a);
                if aw == 0 || aw > 64 {
                    return None;
                }
                if sh >= u64::from(w) {
                    Some((node.a, 0, sh))
                } else {
                    Some((node.a, (need << sh) & low_u64(aw), sh))
                }
            }),
            OpCode::Extract => {
                let aw = cx.wid(node.a);
                let lo = node.b;
                if aw == 0 || aw > 64 || lo >= 64 {
                    None
                } else {
                    Some((node.a, (need << lo) & low_u64(aw), u64::from(lo)))
                }
            }
            OpCode::Zext => {
                let aw = cx.wid(node.a);
                if aw == 0 || aw > 64 {
                    None
                } else {
                    Some((node.a, need & low_u64(aw), 0))
                }
            }
            _ => None,
        };
        let Some((next, next_need, c)) = inner else {
            break;
        };
        chain.push((n, c));
        n = next;
        need = next_need;
        if need == 0 {
            break;
        }
    }
    Some((chain, n, need))
}

fn apply_peel(cx: &Context, chain: &[(u32, u64)], mut v: u64) -> Option<u64> {
    for &(n, c) in chain.iter().rev() {
        let node = cx.node(n);
        let w = node.width;
        if w == 0 || w > 64 {
            return None;
        }
        v = match node.op {
            OpCode::Not => !v,
            OpCode::And => v & c,
            OpCode::Or => v | c,
            OpCode::Xor => v ^ c,
            OpCode::LShr => {
                if c >= u64::from(w) {
                    0
                } else {
                    v >> c
                }
            }
            OpCode::Extract => {
                if c >= 64 {
                    0
                } else {
                    v >> c
                }
            }
            OpCode::Zext => v,
            _ => return None,
        } & low_u64(w);
    }
    Some(v)
}

struct Reparam {
    base: u32,
    b0: u64,
    forms: IdMap<u32, (u64, u64)>,
}

fn negated_of(cx: &Context, n: u32) -> Option<u32> {
    let node = cx.node(n);
    let w = node.width;
    if w == 0 || w > 64 {
        return None;
    }
    match node.op {
        OpCode::Neg => Some(node.a),
        OpCode::Mul => {
            let all = low_u64(w);
            if const_u64(cx, node.a) == Some(all) {
                Some(node.b)
            } else if const_u64(cx, node.b) == Some(all) {
                Some(node.a)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Recognizes `id` as `-(base << s)` (`0 <= s < w`) when `id` is `Mul(base, (-1) << s)` or
/// `Neg(y)` with `y` having `s` structural trailing zeros. Returns `Some((base, s))` where
/// `id == -(base << s) (mod 2^w)` (with `s == 0` for plain `-base`).
fn neg_shifted_of(cx: &Context, id: u32, w: u16) -> Option<(u32, u16)> {
    let m = low_u64(w);
    let n = cx.node(id);
    match n.op {
        OpCode::Neg => Some((n.a, 0)),
        OpCode::Mul => {
            for (val, k) in [(n.a, n.b), (n.b, n.a)] {
                if let Some(c) = const_u64(cx, k) {
                    let c = c & m;
                    if c == 0 {
                        continue;
                    }
                    let tz = c.trailing_zeros() as u16;
                    if tz < w && (c >> tz) == low_u64(w - tz) {
                        return Some((val, tz));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn is_sum_node(cx: &Context, mut n: u32) -> bool {
    loop {
        let node = cx.node(n);
        match node.op {
            OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Neg => return true,
            OpCode::Not => n = node.a,
            _ => return false,
        }
    }
}

#[allow(clippy::type_complexity)]
fn affine_forms(
    cx: &Context,
    core: u32,
    ask: &mut Ask<'_>,
) -> Option<(Vec<u32>, IdMap<u32, (Option<u32>, u64, u64)>)> {
    let w = cx.wid(core);
    if w == 0 || w > 64 {
        return None;
    }
    let mask = low_u64(w);
    let mut aff: IdMap<u32, (Option<u32>, u64, u64)> = IdMap::default();
    let mut order = Vec::new();
    let mut stack = vec![(core, false)];
    let mut discovered = 0;
    while let Some((n, expanded)) = stack.pop() {
        ask.charge(1)?;
        if aff.contains_key(&n) {
            continue;
        }
        if !expanded {
            discovered += 1;
            if discovered > ask.cfg.max_nodes {
                ask.cut = true;
                return None;
            }
        }
        if let Some(k) = const_u64(cx, n) {
            aff.insert(n, (None, 0, k & mask));
            continue;
        }
        let node = cx.node(n);
        let (kids_arr, kids_len) = node_kids(cx, n);
        let kids = &kids_arr[..kids_len];
        if kids.is_empty() {
            aff.insert(n, (Some(n), 1, 0));
            order.push(n);
            continue;
        }
        if !expanded {
            stack.push((n, true));
            for &c in kids {
                if !aff.contains_key(&c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let same = node.width == w && kids.iter().all(|&c| cx.wid(c) == w);
        let join = |p: (Option<u32>, u64, u64), q: (Option<u32>, u64, u64), sign: u64| {
            let t = match (p.0, q.0) {
                (Some(a), Some(b)) if a != b => return None,
                (a, b) => a.or(b),
            };
            Some((
                t,
                p.1.wrapping_add(q.1.wrapping_mul(sign)) & mask,
                p.2.wrapping_add(q.2.wrapping_mul(sign)) & mask,
            ))
        };
        let form = if !same {
            None
        } else {
            match node.op {
                OpCode::Add => join(*aff.get(&node.a)?, *aff.get(&node.b)?, 1),
                OpCode::Sub => join(*aff.get(&node.a)?, *aff.get(&node.b)?, u64::MAX),
                OpCode::Neg => aff
                    .get(&node.a)
                    .map(|&(t, a, b)| (t, a.wrapping_neg() & mask, b.wrapping_neg() & mask)),
                OpCode::Not => aff.get(&node.a).map(|&(t, a, b)| {
                    (
                        t,
                        a.wrapping_neg() & mask,
                        b.wrapping_neg().wrapping_sub(1) & mask,
                    )
                }),
                OpCode::Mul => match (const_u64(cx, node.a), const_u64(cx, node.b)) {
                    (Some(c), _) => aff
                        .get(&node.b)
                        .map(|&(t, a, b)| (t, a.wrapping_mul(c) & mask, b.wrapping_mul(c) & mask)),
                    (_, Some(c)) => aff
                        .get(&node.a)
                        .map(|&(t, a, b)| (t, a.wrapping_mul(c) & mask, b.wrapping_mul(c) & mask)),
                    _ => None,
                },
                _ => None,
            }
        };
        aff.insert(n, form.unwrap_or((Some(n), 1, 0)));
        order.push(n);
    }
    Some((order, aff))
}

fn find_reparams(cx: &Context, core: u32, ask: &mut Ask<'_>) -> Option<Vec<Reparam>> {
    let w = cx.wid(core);
    if w == 0 || w > 64 {
        return None;
    }
    let mask = low_u64(w);
    let (order, aff) = affine_forms(cx, core, ask)?;
    let mut seen: Vec<(u32, u64)> = Vec::new();
    let minus = mask;
    for &n in &order {
        ask.charge(1)?;
        let node = cx.node(n);
        if !matches!(node.op, OpCode::And | OpCode::Or | OpCode::Xor) {
            continue;
        }
        for a in [node.a, node.b] {
            let Some(&(Some(t), ca, cb)) = aff.get(&a) else {
                continue;
            };
            if !is_sum_node(cx, a) {
                continue;
            }
            let this = if ca == 1 {
                cb
            } else if ca == minus {
                cb.wrapping_neg().wrapping_sub(1) & mask
            } else {
                continue;
            };
            if seen.len() < MAX_REPARAMS && !seen.contains(&(t, this)) {
                seen.push((t, this));
            }
        }
    }
    ask.charge((aff.len() as u64).saturating_mul(seen.len() as u64))?;
    let out: Vec<Reparam> = seen
        .into_iter()
        .map(|(base, b0)| Reparam {
            base,
            b0,
            forms: aff
                .iter()
                .filter_map(|(&n, &(t, a, b))| {
                    (t == Some(base) && n != base).then_some((n, (a, b)))
                })
                .collect(),
        })
        .collect();
    (!out.is_empty()).then_some(out)
}

struct MaskedSums {
    leaves: Vec<u32>,
    /// `sum_node -> (canonical_leaf, is_complement)`.
    of: IdMap<u32, (u32, bool)>,
}

/// `(base_node, cleared_low_bits, canonical_xor_const)`.
/// `canonical_xor_const` is zero outside `cleared_low_bits..w-1` and has bit `cleared_low_bits` = 0.
type ClearedTerm = (u32, u8, u64);
type SumForm = (Option<ClearedTerm>, u64, u64);

fn peel_xor_const(cx: &Context, mut id: u32, w: u16) -> (u32, u64) {
    let mask = low_u64(w);
    let mut xk = 0u64;
    for _ in 0..6 {
        let n = cx.node(id);
        match n.op {
            OpCode::Not => {
                xk ^= mask;
                id = n.a;
            }
            OpCode::Xor => {
                if let Some(c) = const_u64(cx, n.b) {
                    xk ^= c & mask;
                    id = n.a;
                } else if let Some(c) = const_u64(cx, n.a) {
                    xk ^= c & mask;
                    id = n.b;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    (id, xk & mask)
}

/// Canonicalizes `((base & hi_mask) ^ (k & hi_mask))` modulo `2^w` where
/// `hi_mask = low_u64(w) & !low_u64(cleared)`, using the exact modular identities
/// `x ^ top == x + top` and `(x ^ c) + (x ^ (c ^ (hi_mask ^ top))) == hi_mask ^ top`.
fn canonical_xor_form(base: u32, cleared: u8, k: u64, w: u16) -> SumForm {
    let mask = low_u64(w);
    let hi_mask = mask & !low_u64(u16::from(cleared));
    let k = k & hi_mask;
    if k == 0 {
        return (Some((base, cleared, 0)), 1, 0);
    }
    let top = 1u64 << (w - 1);
    let lsb = 1u64 << cleared;
    if lsb == top {
        return (Some((base, cleared, 0)), 1, k & top);
    }
    let top_add = k & top;
    let lo_active = hi_mask ^ top;
    let k_lo = k & lo_active;
    if (k_lo & lsb) == 0 {
        (Some((base, cleared, k_lo)), 1, top_add)
    } else {
        let k_canon = k_lo ^ lo_active;
        let b = lo_active.wrapping_add(top_add) & mask;
        (Some((base, cleared, k_canon)), mask, b)
    }
}

fn cleared_term(cx: &Context, form: SumForm, w: u16) -> SumForm {
    let (Some((n, 0, 0)), a, b) = form else {
        return form;
    };
    let node = cx.node(n);
    if !matches!(node.op, OpCode::LShr | OpCode::RotR | OpCode::RotL) {
        return form;
    }
    let Some(by) = const_u64(cx, node.b) else {
        return form;
    };
    let w64 = u64::from(w);
    let k = match node.op {
        OpCode::LShr | OpCode::RotR if by < w64 => by,
        OpCode::RotL if by < w64 => (w64 - by) % w64,
        _ => return form,
    };
    if k == 0 || k >= 64 || cx.wid(node.a) != w || a & low_u64(k as u16) != 0 {
        return form;
    }
    let sh = 64 - u32::from(w);
    let shifted = ((((a << sh) as i64) >> sh) >> (k as u32)) as u64 & low_u64(w);
    (Some((node.a, k as u8, 0)), shifted, b)
}

fn sum_form(cx: &Context, n: u32, w: u16, depth: u32) -> SumForm {
    sum_form_mod_with(cx, n, w, w, depth, &mut || Some(())).unwrap()
}

fn sum_form_mod(cx: &Context, n: u32, node_w: u16, mod_w: u16, depth: u32) -> SumForm {
    sum_form_mod_with(cx, n, node_w, mod_w, depth, &mut || Some(())).unwrap()
}

fn sum_form_with(
    cx: &Context,
    n: u32,
    w: u16,
    depth: u32,
    visit: &mut impl FnMut() -> Option<()>,
) -> Option<SumForm> {
    sum_form_mod_with(cx, n, w, w, depth, visit)
}

fn sum_form_mod_with(
    cx: &Context,
    n: u32,
    node_w: u16,
    mod_w: u16,
    depth: u32,
    visit: &mut impl FnMut() -> Option<()>,
) -> Option<SumForm> {
    visit()?;
    let mask = low_u64(mod_w);
    if let Some(k) = const_u64(cx, n) {
        return Some((None, 0, k & mask));
    }
    let own = (Some((n, 0, 0)), 1, 0);
    let node = cx.node(n);
    let (kids_arr, kids_len) = node_kids(cx, n);
    let kids = &kids_arr[..kids_len];
    if depth == 0 || kids.is_empty() || !kids.iter().all(|&c| cx.wid(c) == node_w) {
        return Some(own);
    }
    if node.op == OpCode::And
        && let Some((v, m)) = match (const_u64(cx, node.a), const_u64(cx, node.b)) {
            (Some(m), None) => Some((node.b, m & mask)),
            (None, Some(m)) => Some((node.a, m & mask)),
            _ => None,
        }
        && let k = (!m & mask).trailing_ones() as u16
        && (1..mod_w).contains(&k)
        && m == mask & !low_u64(k)
    {
        let (base, xk) = peel_xor_const(cx, v, mod_w);
        return Some(canonical_xor_form(base, k as u8, xk, mod_w));
    }
    if node.op == OpCode::Xor
        && (const_u64(cx, node.a).is_some() || const_u64(cx, node.b).is_some())
    {
        let (base, xk) = peel_xor_const(cx, n, mod_w);
        return Some(canonical_xor_form(base, 0, xk, mod_w));
    }
    let scaled = |(t, a, b): SumForm, c: u64| -> SumForm {
        (t, a.wrapping_mul(c) & mask, b.wrapping_mul(c) & mask)
    };
    let join = |p: SumForm, q: SumForm| -> Option<SumForm> {
        match (p.0, q.0) {
            (Some(s), Some(t)) if s != t => None,
            (s, t) => Some((
                s.or(t),
                p.1.wrapping_add(q.1) & mask,
                p.2.wrapping_add(q.2) & mask,
            )),
        }
    };
    let form = match node.op {
        OpCode::Add => join(
            sum_form_mod_with(cx, node.a, node_w, mod_w, depth - 1, visit)?,
            sum_form_mod_with(cx, node.b, node_w, mod_w, depth - 1, visit)?,
        ),
        OpCode::Sub => join(
            sum_form_mod_with(cx, node.a, node_w, mod_w, depth - 1, visit)?,
            scaled(
                sum_form_mod_with(cx, node.b, node_w, mod_w, depth - 1, visit)?,
                u64::MAX,
            ),
        ),
        OpCode::Neg => Some(scaled(
            sum_form_mod_with(cx, node.a, node_w, mod_w, depth - 1, visit)?,
            u64::MAX,
        )),
        OpCode::Not => {
            let (t, a, b) = scaled(
                sum_form_mod_with(cx, node.a, node_w, mod_w, depth - 1, visit)?,
                u64::MAX,
            );
            Some((t, a, b.wrapping_sub(1) & mask))
        }
        OpCode::Mul => match (const_u64(cx, node.a), const_u64(cx, node.b)) {
            (Some(c), _) => {
                let s = scaled(
                    sum_form_mod_with(cx, node.b, node_w, mod_w, depth - 1, visit)?,
                    c,
                );
                Some(if mod_w == node_w {
                    cleared_term(cx, s, mod_w)
                } else {
                    s
                })
            }
            (_, Some(c)) => {
                let s = scaled(
                    sum_form_mod_with(cx, node.a, node_w, mod_w, depth - 1, visit)?,
                    c,
                );
                Some(if mod_w == node_w {
                    cleared_term(cx, s, mod_w)
                } else {
                    s
                })
            }
            _ => None,
        },
        _ => None,
    };
    Some(form.unwrap_or(own))
}

fn find_masked_sums(cx: &Context, core: u32, ask: &mut Ask<'_>) -> Option<MaskedSums> {
    let max_leaves = usize::from(ask.cfg.max_proof_leaves.clamp(1, HARD_MAX_VARS));
    let mut candidates = IdSet::default();
    let mut seen: IdSet<u32> = IdSet::default();
    let mut stack = vec![core];
    while let Some(n) = stack.pop() {
        ask.charge(1)?;
        if !seen.insert(n) {
            continue;
        }
        if seen.len() > ask.cfg.max_nodes as usize {
            ask.cut = true;
            return None;
        }
        let node = cx.node(n);
        for c in node.children() {
            if !seen.contains(&c) {
                stack.push(c);
            }
        }
        if !matches!(node.op, OpCode::And | OpCode::Or | OpCode::Xor) {
            continue;
        }
        for a in [node.a, node.b] {
            let w = cx.wid(a);
            if w == 0 || w > 64 {
                continue;
            }
            if matches!(
                cx.node(a).op,
                OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Neg
            ) {
                candidates.insert(a);
            }
        }
    }
    // Only expand candidate sums after the whole cone has passed the structural node limit.
    if candidates.is_empty() {
        return None;
    }
    ask.charge(candidates.len() as u64)?;
    let mut candidates: Vec<_> = candidates.into_iter().collect();
    candidates.sort_unstable();
    let mut sums = Vec::new();
    for a in candidates {
        let w = cx.wid(a);
        if let (Some(t), ca, cb) = sum_form_with(cx, a, w, SUM_DEPTH, &mut || ask.charge(1))?
            && t != (a, 0, 0)
        {
            sums.push((a, w, (t, ca, cb)));
        }
    }
    if sums.is_empty() {
        return None;
    }
    let mut out = MaskedSums {
        leaves: Vec::new(),
        of: IdMap::default(),
    };
    let mut kept: Vec<(u32, u16, (ClearedTerm, u64, u64))> = Vec::new();
    for &(q, w, (t, a, b)) in &sums {
        ask.charge(1)?;
        let mask = low_u64(w);
        let of = kept.iter().find_map(|&(p, pw, (pt, pa, pb))| {
            if pw != w || pt != t {
                None
            } else if (pa, pb) == (a, b) {
                Some((p, false))
            } else if pa.wrapping_neg() & mask == a && pb.wrapping_neg().wrapping_sub(1) & mask == b
            {
                Some((p, true))
            } else {
                None
            }
        });
        match of {
            Some(of) => {
                out.of.insert(q, of);
            }
            None => {
                if kept.len() == max_leaves {
                    return None;
                }
                kept.push((q, w, (t, a, b)));
                out.leaves.push(q);
            }
        }
    }
    for &(_, _, ((t, cleared, xk), ..)) in &kept {
        if cleared == 0
            && xk == 0
            && cx.node(t).children().next().is_some()
            && !out.leaves.contains(&t)
        {
            out.leaves.push(t);
        }
    }
    ask.charge(seen.len() as u64)?;
    let mut seen_sorted: Vec<u32> = seen.into_iter().collect();
    seen_sorted.sort_unstable();
    for n in seen_sorted {
        ask.charge(1)?;
        let node = cx.node(n);
        if !matches!(node.op, OpCode::LShr | OpCode::RotR | OpCode::RotL) {
            continue;
        }
        let w = node.width;
        if w == 0 || w > 64 {
            continue;
        }
        let Some(by) = const_u64(cx, node.b) else {
            continue;
        };
        let k = match node.op {
            OpCode::LShr | OpCode::RotR => by,
            OpCode::RotL if by <= u64::from(w) => u64::from(w) - by,
            _ => continue,
        };
        if kept.iter().any(|&(_, kw, ((t, cleared, xk), ..))| {
            kw == w && t == node.a && u64::from(cleared) == k && xk == 0
        }) && !out.leaves.contains(&n)
        {
            out.leaves.push(n);
        }
    }
    out.leaves.sort_unstable();
    (!out.leaves.is_empty() && out.leaves.len() <= max_leaves).then_some(out)
}

fn is_supported_linear_op(op: OpCode) -> bool {
    matches!(
        op,
        OpCode::And
            | OpCode::Or
            | OpCode::Xor
            | OpCode::Not
            | OpCode::Add
            | OpCode::Sub
            | OpCode::Neg
            | OpCode::Mul
            | OpCode::Shl
            | OpCode::LShr
            | OpCode::AShr
            | OpCode::RotL
            | OpCode::RotR
            | OpCode::Bswap
            | OpCode::BitRev
            | OpCode::Zext
            | OpCode::Sext
            | OpCode::Extract
            | OpCode::Concat
            | OpCode::Pext
            | OpCode::Pdep
    )
}

fn classify(
    cx: &Context,
    e: u32,
    ask: &mut Ask<'_>,
    (r, sums): (Option<&Reparam>, Option<&MaskedSums>),
    strict: bool,
) -> Option<(Vec<u32>, IdMap<u32, Part>)> {
    let root_w = cx.wid(e);
    if root_w == 0 || root_w > 64 {
        return None;
    }
    let root = strict.then_some(root_w);
    let mut discovered = 0;
    let mut parts: IdMap<u32, Part> = IdMap::default();
    let mut abs: IdMap<u32, Kb> = IdMap::default();
    let mut order = Vec::new();
    let mut leaves = 0usize;
    let mut stack = vec![(e, false)];
    while let Some((n, expanded)) = stack.pop() {
        ask.charge(1)?;
        if parts.contains_key(&n) {
            continue;
        }
        if !expanded {
            discovered += 1;
            if discovered > ask.cfg.max_nodes {
                ask.cut = true;
                return None;
            }
        }
        let w = cx.wid(n);
        if w == 0 || w > 64 {
            return None;
        }
        if let Some(k) = const_u64(cx, n) {
            parts.insert(n, Part::Const(k));
            abs.insert(n, Kb::constant(k, w));
            order.push(n);
            continue;
        }
        if r.is_some_and(|r| r.base == n) {
            parts.insert(n, Part::Base);
            abs.insert(n, Kb::unknown(w));
            order.push(n);
            continue;
        }
        if sums.is_some_and(|m| m.leaves.contains(&n)) {
            parts.insert(n, Part::Leaf);
            abs.insert(n, Kb::unknown(w));
            order.push(n);
            leaves += 1;
            continue;
        }
        if let Some(&(of, _)) = sums.and_then(|m| m.of.get(&n)) {
            if !parts.contains_key(&of) {
                stack.push((n, true));
                stack.push((of, false));
                continue;
            }
            parts.insert(n, Part::Bitwise(vec![0; usize::from(w)]));
            abs.insert(n, Kb::unknown(w));
            order.push(n);
            continue;
        }
        let node = cx.node(n);
        let (kids_arr, kids_len) = node_kids(cx, n);
        let kids = &kids_arr[..kids_len];
        if kids.is_empty() {
            parts.insert(n, Part::Leaf);
            abs.insert(n, Kb::unknown(w));
            order.push(n);
            leaves += 1;
            if leaves > MAX_SEEN_LEAVES {
                return None;
            }
            continue;
        }
        let supported = is_supported_linear_op(node.op)
            && kids.iter().all(|&c| {
                let cw = cx.wid(c);
                cw > 0 && cw <= 64
            });
        if supported && !expanded {
            stack.push((n, true));
            for &c in kids {
                if !parts.contains_key(&c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let affine = r.and_then(|r| r.forms.get(&n).map(|&f| (r, f)));
        let part = match affine {
            Some((r, (a, b))) if a == 1 && b == (r.b0 & low_u64(w)) => {
                Some(Part::Bitwise(vec![0; usize::from(w)]))
            }
            Some((r, (a, b)))
                if a == low_u64(w) && b == (r.b0.wrapping_neg().wrapping_sub(1) & low_u64(w)) =>
            {
                Some(Part::Bitwise(vec![0; usize::from(w)]))
            }
            Some(_) => Some(Part::Linear(w)),
            None if supported => part_of(cx, n, w, &parts, &abs, root).or_else(|| {
                let mut changed = false;
                for &c in kids {
                    if matches!(parts.get(&c), Some(Part::Linear(_)))
                        && ask.own_size(cx, c)? <= MAX_OWN_NODES
                        && let Some(k) = ask.constant(cx, c)
                    {
                        let cw = cx.wid(c);
                        parts.insert(c, Part::Const(k & low_u64(cw)));
                        abs.insert(c, Kb::constant(k & low_u64(cw), cw));
                        changed = true;
                    }
                }
                changed
                    .then(|| part_of(cx, n, w, &parts, &abs, root))
                    .flatten()
            }),
            None => None,
        };

        let part = match part {
            Some(p) => p,
            None => match (supported && n != e && ask.own_size(cx, n)? <= MAX_OWN_NODES)
                .then(|| ask.constant(cx, n))
                .flatten()
            {
                Some(k) => Part::Const(k & low_u64(w)),
                None => {
                    leaves += 1;
                    if leaves > MAX_SEEN_LEAVES {
                        return None;
                    }
                    Part::Leaf
                }
            },
        };
        let kb = match &part {
            Part::Const(k) => Kb::constant(*k, w),
            Part::Leaf | Part::Base => Kb::unknown(w),
            _ => {
                let mut ck = [Kb::unknown(w); 3];
                let mut ok = true;
                for (i, &c) in kids.iter().enumerate() {
                    if let Some(&k) = abs.get(&c) {
                        ck[i] = k;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    kb_transfer(cx, n, &ck[..kids.len()])
                } else {
                    Kb::unknown(w)
                }
            }
        };
        let part = match (kb.as_const(w), part) {
            (Some(v), Part::Bitwise(_) | Part::Linear(_)) => Part::Const(v),
            (_, p) => p,
        };
        parts.insert(n, part);
        abs.insert(n, kb);
        order.push(n);
    }
    let mut live: IdSet<u32> = IdSet::default();
    let mut todo = vec![e];
    while let Some(n) = todo.pop() {
        ask.charge(1)?;
        if !live.insert(n) {
            continue;
        }
        if let Some(&(of, _)) = sums.and_then(|m| m.of.get(&n)) {
            todo.push(of);
            continue;
        }
        if matches!(parts.get(&n), Some(Part::Bitwise(_) | Part::Linear(_))) {
            for c in cx.node(n).children() {
                todo.push(c);
            }
        }
    }
    order.retain(|n| live.contains(n));
    Some((order, parts))
}

fn part_of(
    cx: &Context,
    n: u32,
    w: u16,
    parts: &IdMap<u32, Part>,
    abs: &IdMap<u32, Kb>,
    strict: Option<u16>,
) -> Option<Part> {
    let node = cx.node(n);
    let at_root = strict.is_none_or(|root| w == root);
    let p = |id: u32| parts.get(&id);
    let k = |id: u32| match p(id) {
        Some(Part::Const(v)) => Some(*v),
        _ => None,
    };
    let linear_ok = |id: u32| match (p(id)?, strict) {
        (Part::Linear(v), _) => Some(*v),
        (Part::Base, _) => Some(w),
        (part, Some(root)) => (part.local() && cx.wid(id) == root).then_some(w),
        (Part::Bitwise(bits), None) if bits.contains(&POS_MIXED) => None,
        _ => Some(w),
    };
    let known = |id: u32, m: u64| abs.get(&id).is_some_and(|a| a.known(w) & m == m);
    let wu = usize::from(w);
    match node.op {
        OpCode::And | OpCode::Or | OpCode::Xor => {
            let (pa, pb) = (p(node.a)?, p(node.b)?);
            if let (Some(av), Some(bv)) = (pa.bits(w), pb.bits(w)) {
                let (ka, kb) = (k(node.a), k(node.b));
                let bits = (0..wu)
                    .map(|j| {
                        let fixed = |kv: Option<u64>| {
                            kv.is_some_and(|v| match node.op {
                                OpCode::And => (v >> j) & 1 == 0,
                                OpCode::Or => (v >> j) & 1 == 1,
                                _ => false,
                            })
                        };
                        if fixed(ka) || fixed(kb) {
                            return POS_CONST;
                        }
                        match (av[j], bv[j]) {
                            (POS_CONST, d) | (d, POS_CONST) => d,
                            (d, e) if d == e => d,
                            _ => POS_MIXED,
                        }
                    })
                    .collect();
                return Some(Part::Bitwise(bits));
            }
            if !at_root {
                return None;
            }
            let (other, m) = match (k(node.a), k(node.b)) {
                (Some(v), None) => (node.b, v),
                (None, Some(v)) => (node.a, v),
                _ => return None,
            };
            let touched = match node.op {
                OpCode::And => !m & low_u64(w),
                _ => m & low_u64(w),
            };
            match p(other) {
                Some(Part::Linear(v)) if known(other, touched) => Some(Part::Linear(*v)),
                _ => None,
            }
        }
        OpCode::Not => match p(node.a)? {
            Part::Linear(v) if at_root => Some(Part::Linear(*v)),
            part => Some(Part::Bitwise(part.bits(w)?)),
        },
        OpCode::Add | OpCode::Sub
            if let (Some(av), Some(bv)) = (p(node.a)?.bits(w), p(node.b)?.bits(w))
                && {
                    let ones = |id: u32| abs.get(&id).map_or(low_u64(w), |a| a.may_one(w));
                    match node.op {
                        OpCode::Add => ones(node.a) & ones(node.b) == 0,
                        _ => k(node.a).is_some_and(|c| ones(node.b) & !c == 0),
                    }
                } =>
        {
            Some(Part::Bitwise(
                av.iter()
                    .zip(&bv)
                    .map(|(&d, &e)| match (d, e) {
                        (POS_CONST, x) | (x, POS_CONST) => x,
                        (x, y) if x == y => x,
                        _ => POS_MIXED,
                    })
                    .collect(),
            ))
        }
        OpCode::Add
            if let Some((c, y)) = match (k(node.a), k(node.b)) {
                (Some(c), None) => negated_of(cx, node.b).map(|y| (c, y)),
                (None, Some(c)) => negated_of(cx, node.a).map(|y| (c, y)),
                _ => None,
            } && let Some(bits) = parts.get(&y).and_then(|p| p.bits(w))
                && abs.get(&y).is_some_and(|a| a.may_one(w) & !c == 0) =>
        {
            Some(Part::Bitwise(bits))
        }
        // Carry-free `a + K` / `a - K` via deterministic carry analysis (`(b | 6) - 6 == b & !6`).
        OpCode::Add | OpCode::Sub
            if let Some((base, kv)) = match node.op {
                OpCode::Add => match (k(node.a), k(node.b)) {
                    (None, Some(c)) => Some((node.a, c)),
                    (Some(c), None) => Some((node.b, c)),
                    _ => None,
                },
                OpCode::Sub => k(node.b).map(|c| (node.a, c.wrapping_neg())),
                _ => None,
            } && let Some(kb_base) = abs.get(&base).copied()
                && let Some((keep, _, _)) = add_const_bitwise(kb_base, kv, w)
                && let Some(bits) = p(base).and_then(|pb| pb.bits(w)) =>
        {
            Some(Part::Bitwise(
                bits.into_iter()
                    .enumerate()
                    .map(|(j, d)| if (keep >> j) & 1 != 0 { d } else { POS_CONST })
                    .collect(),
            ))
        }
        OpCode::Add | OpCode::Sub if at_root => {
            Some(Part::Linear(linear_ok(node.a)?.min(linear_ok(node.b)?)))
        }
        OpCode::Neg if at_root => Some(Part::Linear(linear_ok(node.a)?)),
        OpCode::Mul if at_root => match (k(node.a), k(node.b)) {
            (Some(_), _) => Some(Part::Linear(linear_ok(node.b)?)),
            (_, Some(_)) => Some(Part::Linear(linear_ok(node.a)?)),
            _ => None,
        },
        OpCode::Zext if strict.is_none() && matches!(p(node.a), Some(Part::Linear(_))) => {
            let Some(Part::Linear(v)) = p(node.a) else {
                unreachable!()
            };
            Some(Part::Linear((*v).min(w)))
        }
        OpCode::Extract
            if strict.is_none() && node.b == 0 && matches!(p(node.a), Some(Part::Linear(_))) =>
        {
            let Some(Part::Linear(v)) = p(node.a) else {
                unreachable!()
            };
            Some(Part::Linear((*v).min(w)))
        }
        OpCode::Shl
            if strict.is_none()
                && matches!(p(node.a), Some(Part::Linear(_)))
                && let Some(c) = k(node.b).filter(|&c| c < u64::from(w)) =>
        {
            let Some(Part::Linear(v)) = p(node.a) else {
                unreachable!()
            };
            Some(Part::Linear(v.saturating_add(c as u16).min(w)))
        }
        OpCode::Zext => {
            let aw = cx.wid(node.a);
            let mut bits = p(node.a)?.bits(aw)?;
            bits.resize(wu, POS_CONST);
            Some(Part::Bitwise(bits))
        }
        OpCode::Sext => {
            let aw = cx.wid(node.a);
            let awu = usize::from(aw);
            let bits = p(node.a)?.bits(aw)?;
            let sign_d = bits[awu - 1];
            let mut out = Vec::with_capacity(wu);
            out.extend_from_slice(&bits);
            for j in awu..wu {
                let d = if sign_d == POS_CONST || sign_d == POS_MIXED {
                    sign_d
                } else {
                    (awu - 1) as i16 + sign_d - j as i16
                };
                out.push(d);
            }
            Some(Part::Bitwise(out))
        }
        OpCode::Extract => {
            let off = node.b as usize;
            let aw = cx.wid(node.a);
            let bits = p(node.a)?.bits(aw)?;
            Some(Part::Bitwise(
                (0..wu)
                    .map(|j| match bits.get(j + off) {
                        Some(&d) if d != POS_CONST && d != POS_MIXED => d + off as i16,
                        Some(&d) => d,
                        None => POS_CONST,
                    })
                    .collect(),
            ))
        }
        OpCode::Concat => {
            let hw = cx.wid(node.a);
            let lw = cx.wid(node.b);
            let hbits = p(node.a)?.bits(hw)?;
            let lbits = p(node.b)?.bits(lw)?;
            let mut out = Vec::with_capacity(wu);
            out.extend_from_slice(&lbits);
            for &d in &hbits {
                out.push(if d == POS_CONST || d == POS_MIXED {
                    d
                } else {
                    d - lw as i16
                });
            }
            Some(Part::Bitwise(out))
        }
        OpCode::Shl | OpCode::LShr => {
            let s = usize::try_from(k(node.b)?).ok().filter(|&s| s < wu)?;
            let bits = p(node.a)?.bits(w)?;
            Some(Part::Bitwise(
                (0..wu)
                    .map(|j| {
                        let from = if node.op == OpCode::Shl {
                            j.checked_sub(s)
                        } else {
                            Some(j + s)
                        };
                        match from.and_then(|f| bits.get(f)) {
                            Some(&d) if d != POS_CONST && d != POS_MIXED => {
                                d + if node.op == OpCode::Shl {
                                    -(s as i16)
                                } else {
                                    s as i16
                                }
                            }
                            Some(&d) => d,
                            None => POS_CONST,
                        }
                    })
                    .collect(),
            ))
        }
        OpCode::AShr => {
            let s = usize::try_from(k(node.b)?).ok()?;
            let bits = p(node.a)?.bits(w)?;
            let eff = s.min(wu - 1);
            Some(Part::Bitwise(
                (0..wu)
                    .map(|j| {
                        let src = (j + eff).min(wu - 1);
                        let d = bits[src];
                        if d == POS_CONST || d == POS_MIXED {
                            d
                        } else {
                            src as i16 + d - j as i16
                        }
                    })
                    .collect(),
            ))
        }
        OpCode::RotL | OpCode::RotR => {
            let r = (k(node.b)? % u64::from(w)) as usize;
            let bits = p(node.a)?.bits(w)?;
            Some(Part::Bitwise(
                (0..wu)
                    .map(|j| {
                        let src = if node.op == OpCode::RotL {
                            (j + wu - r) % wu
                        } else {
                            (j + r) % wu
                        };
                        let d = bits[src];
                        if d == POS_CONST || d == POS_MIXED {
                            d
                        } else {
                            src as i16 + d - j as i16
                        }
                    })
                    .collect(),
            ))
        }
        OpCode::Bswap if w.is_multiple_of(8) => {
            let bits = p(node.a)?.bits(w)?;
            let bytes = wu / 8;
            Some(Part::Bitwise(
                (0..wu)
                    .map(|j| {
                        let src = (bytes - 1 - j / 8) * 8 + (j % 8);
                        let d = bits[src];
                        if d == POS_CONST || d == POS_MIXED {
                            d
                        } else {
                            src as i16 + d - j as i16
                        }
                    })
                    .collect(),
            ))
        }
        OpCode::BitRev => {
            let bits = p(node.a)?.bits(w)?;
            Some(Part::Bitwise(
                (0..wu)
                    .map(|j| {
                        let src = wu - 1 - j;
                        let d = bits[src];
                        if d == POS_CONST || d == POS_MIXED {
                            d
                        } else {
                            src as i16 + d - j as i16
                        }
                    })
                    .collect(),
            ))
        }
        OpCode::Pext => {
            let mask = k(node.b)? & low_u64(w);
            let bits = p(node.a)?.bits(w)?;
            let mut out = vec![POS_CONST; wu];
            let mut rem = mask;
            let mut dst = 0usize;
            while rem != 0 && dst < wu {
                let src = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                let d = bits[src];
                out[dst] = if d == POS_CONST || d == POS_MIXED {
                    d
                } else {
                    src as i16 + d - dst as i16
                };
                dst += 1;
            }
            Some(Part::Bitwise(out))
        }
        OpCode::Pdep => {
            let mask = k(node.b)? & low_u64(w);
            let bits = p(node.a)?.bits(w)?;
            let mut out = vec![POS_CONST; wu];
            let mut rem = mask;
            let mut src = 0usize;
            while rem != 0 && src < wu {
                let dst = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                let d = bits[src];
                out[dst] = if d == POS_CONST || d == POS_MIXED {
                    d
                } else {
                    src as i16 + d - dst as i16
                };
                src += 1;
            }
            Some(Part::Bitwise(out))
        }
        _ => None,
    }
}

fn compile_prog_op(cx: &Context, id: u32, idx: &IdMap<u32, usize>) -> Option<ProgOp> {
    let n = cx.node(id);
    let w = n.width;
    match n.op {
        OpCode::Not => Some(ProgOp::Not(*idx.get(&n.a)?)),
        OpCode::Neg => Some(ProgOp::Neg(*idx.get(&n.a)?)),
        OpCode::And => Some(ProgOp::And(*idx.get(&n.a)?, *idx.get(&n.b)?)),
        OpCode::Or => Some(ProgOp::Or(*idx.get(&n.a)?, *idx.get(&n.b)?)),
        OpCode::Xor => Some(ProgOp::Xor(*idx.get(&n.a)?, *idx.get(&n.b)?)),
        OpCode::Add => Some(ProgOp::Add(*idx.get(&n.a)?, *idx.get(&n.b)?)),
        OpCode::Sub => Some(ProgOp::Sub(*idx.get(&n.a)?, *idx.get(&n.b)?)),
        OpCode::Mul => Some(ProgOp::Mul(*idx.get(&n.a)?, *idx.get(&n.b)?)),
        OpCode::Shl => Some(ProgOp::Shl(*idx.get(&n.a)?, *idx.get(&n.b)?, w)),
        OpCode::LShr => Some(ProgOp::LShr(*idx.get(&n.a)?, *idx.get(&n.b)?, w)),
        OpCode::AShr => Some(ProgOp::AShr(*idx.get(&n.a)?, *idx.get(&n.b)?, w)),
        OpCode::RotL => Some(ProgOp::RotL(*idx.get(&n.a)?, *idx.get(&n.b)?, w)),
        OpCode::RotR => Some(ProgOp::RotR(*idx.get(&n.a)?, *idx.get(&n.b)?, w)),
        OpCode::Bswap if w.is_multiple_of(8) => Some(ProgOp::Bswap(*idx.get(&n.a)?, w)),
        OpCode::BitRev => Some(ProgOp::BitRev(*idx.get(&n.a)?, w)),
        OpCode::Zext => Some(ProgOp::Zext(*idx.get(&n.a)?)),
        OpCode::Sext => Some(ProgOp::Sext(*idx.get(&n.a)?, cx.wid(n.a))),
        OpCode::Extract => Some(ProgOp::Extract(*idx.get(&n.a)?, n.b)),
        OpCode::Concat => Some(ProgOp::Concat(
            *idx.get(&n.a)?,
            *idx.get(&n.b)?,
            cx.wid(n.b),
        )),
        OpCode::Pext => Some(ProgOp::Pext(*idx.get(&n.a)?, *idx.get(&n.b)?)),
        OpCode::Pdep => Some(ProgOp::Pdep(*idx.get(&n.a)?, *idx.get(&n.b)?)),
        _ => None,
    }
}

fn test_constant(
    cx: &Context,
    core: u32,
    need: u64,
    order: &[u32],
    parts: &IdMap<u32, Part>,
    (r, sums): (Option<&Reparam>, Option<&MaskedSums>),
    ask: &mut Ask<'_>,
) -> Option<u64> {
    let top = (64 - need.leading_zeros()) as u16;
    match &parts[&core] {
        Part::Const(k) => return Some(*k),
        Part::Linear(v) if top <= *v => {}
        part @ Part::Bitwise(_) if part.local() => {}
        _ => return None,
    }
    ask.charge(order.len() as u64)?;
    let vars: Vec<(usize, bool)> = order
        .iter()
        .enumerate()
        .filter_map(|(i, n)| match parts[n] {
            Part::Leaf => Some((i, false)),
            Part::Base => Some((i, true)),
            _ => None,
        })
        .collect();
    let n = vars.len();
    let max_leaves = usize::from(ask.cfg.max_proof_leaves.clamp(1, HARD_MAX_VARS));
    if n == 0 || n > max_leaves {
        return None;
    }
    let mut index: IdMap<u32, usize> = IdMap::default();
    for (i, &id) in order.iter().enumerate() {
        index.insert(id, i);
    }
    let mut prog: Vec<(ProgOp, u64)> = Vec::with_capacity(order.len());
    for &id in order {
        let w = cx.wid(id);
        let m = low_u64(w);
        let op = match &parts[&id] {
            Part::Const(k) => ProgOp::Const(*k & m),
            Part::Leaf | Part::Base => ProgOp::Leaf,
            _ if sums.is_some_and(|ms| ms.of.contains_key(&id)) => {
                let (of, complement) = sums?.of[&id];
                let slot = *index.get(&of)?;
                if complement {
                    ProgOp::Not(slot)
                } else {
                    ProgOp::Copy(slot)
                }
            }
            _ => compile_prog_op(cx, id, &index)?,
        };
        prog.push((op, m));
    }
    let masks: Vec<u64> = vars
        .iter()
        .map(|&(i, _)| low_u64(cx.wid(order[i])))
        .collect();
    let span = if order.iter().all(|id| parts[id].upward()) {
        top.min(cx.wid(core))
    } else {
        (64 - masks.iter().fold(0u64, |a, &m| a | m).leading_zeros()) as u16
    };
    let evals = (u64::from(span))
        .saturating_mul((1u64 << n) - 1)
        .saturating_add(1);
    ask.charge(evals)?;

    let b0 = r.map_or(0, |r| r.b0);
    let vals = &mut ask.ws.eval_vals;
    vals.clear();
    vals.resize(order.len(), 0);
    for (k, &(slot, is_base)) in vars.iter().enumerate() {
        vals[slot] = if is_base { 0u64.wrapping_sub(b0) } else { 0 } & masks[k];
    }
    let first = eval_prog(&prog, vals);
    let below = low_u64(top);
    let mut flips = 0u64;
    let (mut up, mut down) = (0u64, 0u64);
    for j in 0..span {
        let bit = 1u64 << j;
        for b in 1u32..(1u32 << n) {
            for (k, &(slot, is_base)) in vars.iter().enumerate() {
                let v = u64::from((b >> k) & 1) << j;
                vals[slot] = if is_base { v.wrapping_sub(b0) } else { v } & masks[k];
            }
            let d = eval_prog(&prog, vals).wrapping_sub(first) & below;
            if d == 0 {
                continue;
            }
            if d == bit && (first & bit) == 0 {
                up |= bit;
            } else if d == (bit.wrapping_neg() & below) && (first & bit) != 0 {
                down |= bit;
            } else {
                return None;
            }
            flips |= bit;
        }
    }
    (up & down == 0 && flips & need == 0).then_some(first)
}

// ============================================================================
// Part 2: Hidden-Operand XOR Completion (`complete_xorsum`)
// ============================================================================

fn flatten_xor(cx: &Context, id: u32, out: &mut Vec<u32>) {
    let mut stack = vec![id];
    while let Some(n) = stack.pop() {
        let node = cx.node(n);
        if node.op == OpCode::Xor {
            stack.push(node.b);
            stack.push(node.a);
        } else {
            out.push(n);
        }
    }
}

fn may_set_u64(cx: &mut Context, id: u32) -> Option<u64> {
    let w = cx.wid(id);
    if w == 0 || w > 64 {
        return None;
    }
    let f = cx.facts(cx.handle(id)).ok()?;
    let z = f.known().known_zero().to_u64()?;
    Some((!z) & low_u64(w))
}

fn xorsum_sample_env(
    cx: &mut Context,
    roots: &[u32],
    seed: u64,
) -> Vec<(crate::SymbolKey, BitVec)> {
    let handles: Vec<Expr> = roots.iter().map(|&r| cx.handle(r)).collect();
    let Ok(syms) = cx.symbols_in(&handles) else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(syms.len());
    for sym in syms {
        let (Some(k), Some(w)) = (cx.symbol_key(sym).cloned(), cx.symbol_width(sym)) else {
            continue;
        };
        let h = k.structural_hash() ^ seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let limbs: [u64; 8] = core::array::from_fn(|limb| {
            crate::hash::mix64(h ^ (limb as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9))
        });
        let mut v = BitVec::wrapping_from_limbs(w, &limbs);
        if let Some(sh) = cx.find_symbol(&k)
            && let Ok(Some(kb)) = cx.declared_known(sh)
        {
            v = kb.fit(&v);
        }
        out.push((k, v));
    }
    out
}

pub(crate) fn complete_xorsum_id(
    cx: &mut Context,
    e: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Result<Option<u32>, Error> {
    complete_xorsum_inner(cx, e, cfg, ws, work, true)
}

pub(crate) fn complete_xorsum_engine(
    cx: &mut Context,
    e: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Result<Option<u32>, Error> {
    complete_xorsum_inner(cx, e, cfg, ws, work, false)
}

fn complete_xorsum_inner(
    cx: &mut Context,
    e: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
    allow_rollback: bool,
) -> Result<Option<u32>, Error> {
    if *work >= cfg.max_work {
        return Ok(None);
    }
    let max_nodes = cfg.max_nodes as usize;
    if dag_size_u32(cx, e, max_nodes + 1) > max_nodes {
        return Ok(None);
    }
    let mut ands: Vec<u32> = Vec::new();
    let mut xors: Vec<u32> = Vec::new();
    let mut seen: IdSet<u32> = IdSet::default();
    let mut stack = vec![e];
    while let Some(n) = stack.pop() {
        if !seen.insert(n) {
            continue;
        }
        let node = cx.node(n);
        if node.op.as_cmp().is_some() {
            continue;
        }
        match node.op {
            OpCode::And => ands.push(n),
            OpCode::Xor => xors.push(n),
            OpCode::Select => {
                // Only inspect value arms of `Select`; never rewrite inside its 1-bit guard.
                for c in [node.b, node.c] {
                    if !seen.contains(&c) {
                        stack.push(c);
                    }
                }
                continue;
            }
            _ => {}
        }
        for c in node.children() {
            if !seen.contains(&c) {
                stack.push(c);
            }
        }
    }
    if ands.is_empty()
        || xors.is_empty()
        || ands.len() > XORSUM_MAX_CANDIDATES
        || xors.len() > XORSUM_MAX_CANDIDATES
    {
        return Ok(None);
    }
    ands.sort_unstable();
    xors.sort_unstable();

    let mut map: IdMap<u32, u32> = IdMap::default();
    let mut replaced: Vec<u32> = Vec::new();
    for &n in &ands {
        if *work >= cfg.max_work {
            break;
        }
        let node = cx.node(n);
        let w = node.width;
        if w == 0 || w > 64 {
            continue;
        }
        let (a, b) = (node.a, node.b);
        'sides: for (q, s_orig) in [(a, b), (b, a)] {
            if cx.is_const(q) || cx.is_const(s_orig) {
                continue;
            }
            let Some(m) = may_set_u64(cx, q).filter(|&m| m != 0 && (m.wrapping_add(1) & m) == 0)
            else {
                continue;
            };
            // Cycle guard: skip if `s` is already an XOR chain containing `q`.
            let mut held = Vec::new();
            flatten_xor(cx, s_orig, &mut held);
            if held.len() >= 2 && held.contains(&q) {
                continue;
            }
            for &t in &xors {
                if cx.wid(t) != w {
                    continue;
                }
                let mut terms = Vec::new();
                flatten_xor(cx, t, &mut terms);
                if terms.len() < 2 || terms.iter().filter(|&&o| o == q).count() != 1 {
                    continue;
                }
                let rest: Vec<u32> = terms.into_iter().filter(|&o| o != q).collect();
                // Skip trivial `p & q -> ~(p ^ q) & q` and `~p & q -> (p ^ q) & q` rewrites:
                // those increase DAG size and ping-pong with the `bitwise` pass.
                if rest.len() == 1 {
                    let p0 = rest[0];
                    let sn = cx.node(s_orig);
                    if p0 == s_orig
                        || (sn.op == OpCode::Not && sn.a == p0)
                        || (cx.node(p0).op == OpCode::Not && cx.node(p0).a == s_orig)
                    {
                        continue;
                    }
                }
                // Zero-allocation sample filter checking both `S == ~p` (neg) and `S == p` (pos).
                let mut neg_ok = true;
                let mut pos_ok = true;
                let mut eval_roots = Vec::with_capacity(1 + rest.len());
                eval_roots.push(cx.handle(s_orig));
                for &o in &rest {
                    eval_roots.push(cx.handle(o));
                }
                let mut raw_roots = Vec::with_capacity(1 + rest.len());
                raw_roots.push(s_orig);
                raw_roots.extend_from_slice(&rest);
                for sample_i in 0..XORSUM_SAMPLES {
                    let env = xorsum_sample_env(cx, &raw_roots, sample_i + 1);
                    let Ok(vals) = cx.eval(&eval_roots, &env[..]) else {
                        neg_ok = false;
                        pos_ok = false;
                        break;
                    };
                    let Some(vs) = vals[0].to_u64() else {
                        neg_ok = false;
                        pos_ok = false;
                        break;
                    };
                    let mut vp = 0u64;
                    let mut ok = true;
                    for bv in &vals[1..] {
                        if let Some(v) = bv.to_u64() {
                            vp ^= v;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        neg_ok = false;
                        pos_ok = false;
                        break;
                    }
                    if vs.wrapping_add(vp).wrapping_add(1) & m != 0 {
                        neg_ok = false;
                    }
                    if vs.wrapping_sub(vp) & m != 0 {
                        pos_ok = false;
                    }
                    if !neg_ok && !pos_ok {
                        break;
                    }
                }
                if !neg_ok && !pos_ok {
                    continue;
                }
                // Strip outer masks `s = inner & K` where `K & m == m`.
                let mut s = s_orig;
                while cx.node(s).op == OpCode::And {
                    let sn = cx.node(s);
                    if let Some(k) = const_u64(cx, sn.b)
                        && (k & m) == m
                    {
                        s = sn.a;
                    } else if let Some(k) = const_u64(cx, sn.a)
                        && (k & m) == m
                    {
                        s = sn.b;
                    } else {
                        break;
                    }
                }
                // Also skip if stripping outer masks leaves `s` trivially equal to `p` or `~p`.
                if rest.len() == 1 {
                    let p0 = rest[0];
                    let sn = cx.node(s);
                    if p0 == s
                        || (sn.op == OpCode::Not && sn.a == p0)
                        || (cx.node(p0).op == OpCode::Not && cx.node(p0).a == s)
                    {
                        continue;
                    }
                }
                for (is_neg, ok_flag) in [(true, neg_ok), (false, pos_ok)] {
                    if !ok_flag {
                        continue;
                    }
                    let cp = allow_rollback.then(|| cx.checkpoint());
                    let proved = (|| -> Result<bool, Error> {
                        let mut p = rest[0];
                        for &o in &rest[1..] {
                            p = cx.c_bin(BinOp::Xor, p, o)?;
                        }
                        let diff = if is_neg {
                            let sum = cx.c_bin(BinOp::Add, s, p)?;
                            let one = cx.mk_const_u64(w, 1)?;
                            cx.c_bin(BinOp::Add, sum, one)?
                        } else {
                            cx.c_bin(BinOp::Sub, s, p)?
                        };
                        let mk = cx.mk_const_u64(w, m)?;
                        let question = cx.c_bin(BinOp::And, diff, mk)?;
                        Ok(prove_linear_constant_u64(cx, question, cfg, ws, work) == Some(0))
                    })()?;
                    if let Some(cp) = cp {
                        cx.rollback(cp)?;
                        ws.sync_context(cx);
                    }
                    if proved {
                        let replacement = if is_neg {
                            cx.c_bin(BinOp::And, t, q)?
                        } else {
                            let nt = cx.c_un(UnOp::Not, t)?;
                            cx.c_bin(BinOp::And, nt, q)?
                        };
                        map.insert(n, replacement);
                        if !replaced.contains(&q) {
                            replaced.push(q);
                        }
                        break 'sides;
                    }
                }
            }
        }
    }
    if map.is_empty() {
        return Ok(None);
    }
    // Companion rewrite: `~q & K -> K - q` where `K` covers `may_set(q)` for each completed `q`.
    for &n in &ands {
        if map.contains_key(&n) {
            continue;
        }
        let node = cx.node(n);
        let w = node.width;
        if w == 0 || w > 64 {
            continue;
        }
        for (nq, k_id) in [(node.a, node.b), (node.b, node.a)] {
            let Some(k) = const_u64(cx, k_id) else {
                continue;
            };
            let nqn = cx.node(nq);
            if nqn.op != OpCode::Not {
                continue;
            }
            let q = nqn.a;
            if !replaced.contains(&q) || may_set_u64(cx, q).is_none_or(|m| (m & !k) != 0) {
                continue;
            }
            let sub = cx.c_bin(BinOp::Sub, k_id, q)?;
            map.insert(n, sub);
            break;
        }
    }
    // Bottom-up rebuild substituting `map`, normalizing any `Add`/`Sub` ancestor whose operand
    // changed so newly exposed `t + q - 2 * (t & q)` sums collapse immediately to `t ^ q`.
    let mut order: Vec<u32> = Vec::new();
    let mut visited: IdMap<u32, u8> = IdMap::default();
    let mut bstack = vec![(e, false)];
    while let Some((n, done)) = bstack.pop() {
        if done {
            if visited.get(&n) == Some(&1) {
                visited.insert(n, 2);
                order.push(n);
            }
            continue;
        }
        if visited.contains_key(&n) {
            continue;
        }
        if map.contains_key(&n) {
            visited.insert(n, 2);
            continue;
        }
        visited.insert(n, 1);
        bstack.push((n, true));
        for c in cx.node(n).children() {
            if !visited.contains_key(&c) {
                bstack.push((c, false));
            }
        }
    }
    let mut cur = map;
    for n in order {
        let node = cx.node(n);
        let (kids_arr, kids_len) = node_kids(cx, n);
        let kids = &kids_arr[..kids_len];
        if !kids.iter().any(|k| cur.get(k).is_some_and(|&v| v != *k)) {
            continue;
        }
        let m = |id: u32| cur.get(&id).copied().unwrap_or(id);
        let mut rebuilt = match node.op {
            OpCode::Not => cx.c_un(UnOp::Not, m(node.a))?,
            OpCode::Neg => cx.c_un(UnOp::Neg, m(node.a))?,
            OpCode::Bswap => cx.c_un(UnOp::Bswap, m(node.a))?,
            OpCode::BitRev => cx.c_un(UnOp::BitRev, m(node.a))?,
            OpCode::Popcnt => cx.c_un(UnOp::Popcnt, m(node.a))?,
            OpCode::Clz => cx.c_un(UnOp::Clz, m(node.a))?,
            OpCode::Ctz => cx.c_un(UnOp::Ctz, m(node.a))?,
            OpCode::Add => cx.c_bin(BinOp::Add, m(node.a), m(node.b))?,
            OpCode::Sub => cx.c_bin(BinOp::Sub, m(node.a), m(node.b))?,
            OpCode::Mul => cx.c_bin(BinOp::Mul, m(node.a), m(node.b))?,
            OpCode::And => cx.c_bin(BinOp::And, m(node.a), m(node.b))?,
            OpCode::Or => cx.c_bin(BinOp::Or, m(node.a), m(node.b))?,
            OpCode::Xor => cx.c_bin(BinOp::Xor, m(node.a), m(node.b))?,
            OpCode::Shl => cx.c_bin(BinOp::Shl, m(node.a), m(node.b))?,
            OpCode::LShr => cx.c_bin(BinOp::LShr, m(node.a), m(node.b))?,
            OpCode::AShr => cx.c_bin(BinOp::AShr, m(node.a), m(node.b))?,
            OpCode::RotL => cx.c_bin(BinOp::RotL, m(node.a), m(node.b))?,
            OpCode::RotR => cx.c_bin(BinOp::RotR, m(node.a), m(node.b))?,
            OpCode::UDiv => cx.c_bin(BinOp::UDiv, m(node.a), m(node.b))?,
            OpCode::URem => cx.c_bin(BinOp::URem, m(node.a), m(node.b))?,
            OpCode::SDiv => cx.c_bin(BinOp::SDiv, m(node.a), m(node.b))?,
            OpCode::SRem => cx.c_bin(BinOp::SRem, m(node.a), m(node.b))?,
            OpCode::UMulHi => cx.c_bin(BinOp::UMulHi, m(node.a), m(node.b))?,
            OpCode::SMulHi => cx.c_bin(BinOp::SMulHi, m(node.a), m(node.b))?,
            OpCode::Pdep => cx.c_bin(BinOp::Pdep, m(node.a), m(node.b))?,
            OpCode::Pext => cx.c_bin(BinOp::Pext, m(node.a), m(node.b))?,
            OpCode::Eq => cx.c_cmp(crate::CmpOp::Eq, m(node.a), m(node.b))?,
            OpCode::Ne => cx.c_cmp(crate::CmpOp::Ne, m(node.a), m(node.b))?,
            OpCode::Ult => cx.c_cmp(crate::CmpOp::Ult, m(node.a), m(node.b))?,
            OpCode::Ule => cx.c_cmp(crate::CmpOp::Ule, m(node.a), m(node.b))?,
            OpCode::Slt => cx.c_cmp(crate::CmpOp::Slt, m(node.a), m(node.b))?,
            OpCode::Sle => cx.c_cmp(crate::CmpOp::Sle, m(node.a), m(node.b))?,
            OpCode::Zext => cx.c_zext(m(node.a), node.width)?,
            OpCode::Sext => cx.c_sext(m(node.a), node.width)?,
            OpCode::Extract => cx.c_extract(m(node.a), node.b as u16, node.width)?,
            OpCode::Concat => cx.c_concat(m(node.a), m(node.b))?,
            OpCode::Select => cx.c_select(m(node.a), m(node.b), m(node.c))?,
            _ => {
                // Fall back to `Context::substitute` for Fp / Ext / Array ops.
                let pairs: Vec<(Expr, Expr)> = cur
                    .iter()
                    .map(|(&k, &v)| (cx.handle(k), cx.handle(v)))
                    .collect();
                let out = cx.substitute(&[cx.handle(e)], &pairs)?[0];
                let out_id = cx.id(out)?;
                return Ok((out_id != e).then_some(out_id));
            }
        };
        if matches!(cx.node(rebuilt).op, OpCode::Add | OpCode::Sub)
            && *work < cfg.max_work
            && let Some(folded) = normalize_linear_mod_inner(
                cx,
                rebuilt,
                cx.wid(rebuilt),
                cfg,
                ws,
                work,
                allow_rollback,
            )?
        {
            rebuilt = folded;
        }
        cur.insert(n, rebuilt);
    }
    let out_id = cur.get(&e).copied().unwrap_or(e);
    Ok((out_id != e).then_some(out_id))
}

// ============================================================================
// Part 3: Bit-Parallel Arbitrary-Mask Linear MBA Normalizer
// ============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum BpVar {
    Word(u32),
    Cond(u32),
}

#[derive(Clone, Debug, PartialEq)]
struct BpSlot {
    members: Vec<(BpVar, u64)>,
    used: u64,
}

impl BpSlot {
    fn single(var: BpVar, live: u64) -> Self {
        BpSlot {
            members: vec![(var, live)],
            used: live,
        }
    }
}

/// Bit-sliced truth table supporting up to 8 slots (`<= 256` entries), stack-inline for `<= 5`
/// slots (`32` entries) and `Vec`-backed only when `max_vars > 5`.
#[allow(clippy::large_enum_variant)]
#[derive(Clone)]
enum BpTable {
    Small([u64; STACK_SLOTS]),
    Wide(Vec<u64>),
}

impl BpTable {
    fn zeros(cap_slots: usize) -> Self {
        if cap_slots <= STACK_SLOTS {
            BpTable::Small([0u64; STACK_SLOTS])
        } else {
            BpTable::Wide(vec![0u64; cap_slots])
        }
    }

    fn splat(v: u64, cap_slots: usize) -> Self {
        if cap_slots <= STACK_SLOTS {
            BpTable::Small([v; STACK_SLOTS])
        } else {
            BpTable::Wide(vec![v; cap_slots])
        }
    }

    fn var_table(var_idx: usize, live_mask: u64, cap_slots: usize) -> Self {
        let mut t = Self::zeros(cap_slots);
        let bit = 1usize << var_idx;
        let sl = t.as_mut_slice();
        for (i, slot) in sl.iter_mut().enumerate() {
            if (i & bit) != 0 {
                *slot = live_mask;
            }
        }
        t
    }

    #[inline]
    fn as_slice(&self) -> &[u64] {
        match self {
            BpTable::Small(a) => a,
            BpTable::Wide(v) => v,
        }
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [u64] {
        match self {
            BpTable::Small(a) => a,
            BpTable::Wide(v) => v,
        }
    }
}

/// Conservative structural mask of bits of `e` that may be non-zero using ONLY widths, constants,
/// shifts, masks, and trailing-zero scales (never external `declared_known` or `Assumptions`).
fn structural_live_bits(cx: &Context, id: u32, depth: u8) -> u64 {
    let w = cx.wid(id);
    if w == 0 || w > 64 {
        return u64::MAX;
    }
    let m = low_u64(w);
    if depth == 0 {
        return m;
    }
    if let Some(v) = const_u64(cx, id) {
        return v;
    }
    let n = cx.node(id);
    match n.op {
        OpCode::Zext => structural_live_bits(cx, n.a, depth - 1) & low_u64(cx.wid(n.a)) & m,
        OpCode::Extract => {
            let aw = cx.wid(n.a);
            if aw == 0 || aw > 64 || n.b >= u32::from(aw) {
                m
            } else {
                (structural_live_bits(cx, n.a, depth - 1) >> n.b) & m
            }
        }
        OpCode::Concat => {
            let lw = cx.wid(n.b);
            let lo = structural_live_bits(cx, n.b, depth - 1) & low_u64(lw);
            let hi = structural_live_bits(cx, n.a, depth - 1) & low_u64(cx.wid(n.a));
            ((hi << lw) | lo) & m
        }
        OpCode::Shl => const_u64(cx, n.b).map_or(m, |sh| {
            if sh >= u64::from(w) {
                0
            } else {
                (structural_live_bits(cx, n.a, depth - 1) << sh) & m
            }
        }),
        OpCode::LShr => const_u64(cx, n.b).map_or(m, |sh| {
            if sh >= u64::from(w) {
                0
            } else {
                (structural_live_bits(cx, n.a, depth - 1) >> sh) & m
            }
        }),
        OpCode::Pext => const_u64(cx, n.b).map_or(m, |mask| {
            pext_u64(structural_live_bits(cx, n.a, depth - 1), mask & m) & m
        }),
        OpCode::Pdep => const_u64(cx, n.b).map_or(m, |mask| {
            pdep_u64(structural_live_bits(cx, n.a, depth - 1), mask & m) & m
        }),
        OpCode::Mul => {
            for (val, k) in [(n.a, n.b), (n.b, n.a)] {
                if let Some(c) = const_u64(cx, k) {
                    if c == 0 {
                        return 0;
                    }
                    if c.is_power_of_two() {
                        let sh = c.trailing_zeros();
                        return (structural_live_bits(cx, val, depth - 1) << sh) & m;
                    }
                    let tz = c.trailing_zeros()
                        + structural_live_bits(cx, val, depth - 1).trailing_zeros();
                    return if tz >= u32::from(w) {
                        0
                    } else {
                        (!low_u64(tz as u16)) & m
                    };
                }
            }
            let tz = structural_live_bits(cx, n.a, depth - 1).trailing_zeros()
                + structural_live_bits(cx, n.b, depth - 1).trailing_zeros();
            if tz >= u32::from(w) {
                0
            } else {
                (!low_u64(tz as u16)) & m
            }
        }
        OpCode::Add => {
            let la = structural_live_bits(cx, n.a, depth - 1) & m;
            let lb = structural_live_bits(cx, n.b, depth - 1) & m;
            let tz = la.trailing_zeros().min(lb.trailing_zeros());
            if tz >= u32::from(w) {
                0
            } else {
                let max_sum = u128::from(la) + u128::from(lb);
                let hi_live = if max_sum == 0 {
                    0
                } else if max_sum >= (1u128 << w) {
                    m
                } else {
                    low_u64((128 - max_sum.leading_zeros()) as u16)
                };
                hi_live & (!low_u64(tz as u16)) & m
            }
        }
        OpCode::Sub => {
            let tz = structural_live_bits(cx, n.a, depth - 1)
                .trailing_zeros()
                .min(structural_live_bits(cx, n.b, depth - 1).trailing_zeros());
            if tz >= u32::from(w) {
                0
            } else {
                (!low_u64(tz as u16)) & m
            }
        }
        OpCode::And => {
            structural_live_bits(cx, n.a, depth - 1) & structural_live_bits(cx, n.b, depth - 1) & m
        }
        OpCode::Or | OpCode::Xor => {
            (structural_live_bits(cx, n.a, depth - 1) | structural_live_bits(cx, n.b, depth - 1))
                & m
        }
        OpCode::Select => {
            (structural_live_bits(cx, n.b, depth - 1) | structural_live_bits(cx, n.c, depth - 1))
                & m
        }
        _ => m,
    }
}

/// Pure structural `Kb` up to small depth (never reads external `declared_known` / `Assumptions`).
fn structural_kb(cx: &Context, id: u32, depth: u8) -> Kb {
    let w = cx.wid(id);
    if w == 0 || w > 64 {
        return Kb::unknown(64);
    }
    if let Some(v) = const_u64(cx, id) {
        return Kb::constant(v, w);
    }
    if depth == 0 {
        return Kb::unknown(w);
    }
    let (kids_arr, kids_len) = node_kids(cx, id);
    let kids = &kids_arr[..kids_len];
    if kids.is_empty() {
        return Kb::unknown(w);
    }
    let mut ck = [Kb::unknown(w); 3];
    for (i, &c) in kids.iter().enumerate() {
        let cw = cx.wid(c);
        if cw == 0 || cw > 64 {
            return Kb::unknown(w);
        }
        ck[i] = structural_kb(cx, c, depth - 1);
    }
    kb_transfer(cx, id, &ck[..kids.len()])
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum SumRel {
    /// `a == b` on every bit in the returned mask.
    Equal(u64),
    /// `a == ~b` on every bit in the returned mask.
    Complement(u64),
}

/// Projects a 1-variable `SumForm` onto the upper bits `c..w` (`c >= k_clear`) when there is
/// provably zero carry from bits `0..c` into bit `c`.
fn project_sum_form_hi(form: SumForm, c: u8, w: u16) -> Option<(ClearedTerm, u64, u64)> {
    let (Some((v, k_clear, xk)), a, b) = form else {
        return None;
    };
    let mask = low_u64(w);
    let hi_mask = mask & !low_u64(u16::from(c));
    if k_clear == c {
        return Some(((v, c, xk), a, b & hi_mask));
    }
    if k_clear > c || u16::from(c) >= w {
        return None;
    }
    let lo_mask = low_u64(u16::from(c));
    let b_hi = b & hi_mask;
    if a == 1 && (b & lo_mask) == 0 {
        // `((v & !low(k_clear)) ^ xk) + b_hi` has zero carry from bits `< c` into bit `c`.
        let (Some(ct), ca, cb) = canonical_xor_form(v, c, xk, w) else {
            return None;
        };
        return Some((ct, ca, cb.wrapping_add(b_hi) & mask));
    }
    if a == mask && (b & lo_mask) == lo_mask {
        // `-u + (b_hi + lo_mask) == (~u + 1) + b_hi + (1<<c) - 1 == ~u + b_hi + (1<<c)`:
        // bits `< c` produce zero carry into bit `c`, and on `c..w` equals `-u_hi + b_hi`.
        let (Some(ct), ca, cb) = canonical_xor_form(v, c, xk, w) else {
            return None;
        };
        return Some((ct, ca.wrapping_neg() & mask, b_hi.wrapping_sub(cb) & mask));
    }
    None
}

fn sum_form_relation_at(cx: &Context, a: u32, b: u32, node_w: u16, mod_w: u16) -> Option<SumRel> {
    let fa = sum_form_mod(cx, a, node_w, mod_w, 6);
    let fb = sum_form_mod(cx, b, node_w, mod_w, 6);
    let mask = low_u64(mod_w);
    let ((Some(ta), aa, ba), (Some(tb), ab, bb)) = (fa, fb) else {
        return None;
    };
    if ta == tb {
        let hi_mask = mask & !low_u64(u16::from(ta.1));
        if aa == ab {
            if ba == bb {
                return Some(SumRel::Equal(mask));
            }
            if (ba & hi_mask) == (bb & hi_mask) {
                return Some(SumRel::Equal(hi_mask));
            }
        }
        if aa.wrapping_add(ab) & mask == 0 {
            if ta.1 == 0 && ba.wrapping_add(bb) & mask == mask {
                return Some(SumRel::Complement(mask));
            }
            if (ba & hi_mask).wrapping_add(bb & hi_mask) & mask == hi_mask {
                return Some(SumRel::Complement(hi_mask));
            }
        }
    }
    // Cross-projection when one side cleared low bits `c` and the other is carry-free below `c`
    // (e.g. `0xb0<<56 - ((v ^ 0xc<<56) & 0xff<<56)` vs `(v ^ 0xc<<56) + 0x4f<<56`).
    if ta.0 == tb.0 && ta.1 != tb.1 {
        let c = ta.1.max(tb.1);
        let hi_mask = mask & !low_u64(u16::from(c));
        if let (Some((pa, paa, pba)), Some((pb, pab, pbb))) = (
            project_sum_form_hi(fa, c, mod_w),
            project_sum_form_hi(fb, c, mod_w),
        ) && pa == pb
        {
            if paa == pab && (pba & hi_mask) == (pbb & hi_mask) {
                return Some(SumRel::Equal(hi_mask));
            }
            if paa.wrapping_add(pab) & mask == 0
                && (pba & hi_mask).wrapping_add(pbb & hi_mask) & mask == hi_mask
            {
                return Some(SumRel::Complement(hi_mask));
            }
        }
    }
    None
}

/// Checks whether two `w`-bit expressions are equal or bitwise complements on a mask covering
/// `rem` (at full width `w`, or modulo `2^hi_bit` when `rem` only inspects bits `< hi_bit`).
fn sum_form_relation(cx: &Context, a: u32, b: u32, w: u16, rem: u64) -> Option<SumRel> {
    if a == b || cx.wid(a) != w || cx.wid(b) != w {
        return None;
    }
    if let Some(rel) = sum_form_relation_at(cx, a, b, w, w) {
        return Some(rel);
    }
    if rem != 0 {
        let hi_bit = (64 - rem.leading_zeros()) as u16;
        if hi_bit >= 2 && hi_bit < w {
            return sum_form_relation_at(cx, a, b, w, hi_bit);
        }
    }
    None
}

/// Peels bit-position-local operations (`And` with known 1s on `hi_m`, `Or`/`Xor` with known 0s
/// on `hi_m`, `Not`) that are identity on `hi_m`, returning `Some((base, inverted))` only if at
/// least one `And`/`Or`/`Xor` was actually stripped.
fn peel_high_mask(cx: &Context, mut id: u32, hi_m: u64, max_depth: u8) -> Option<(u32, bool)> {
    let mut inv = false;
    let mut stripped = false;
    for _ in 0..max_depth {
        let n = cx.node(id);
        match n.op {
            OpCode::Not => {
                inv = !inv;
                id = n.a;
            }
            OpCode::And => {
                if (structural_kb(cx, n.b, 6).one & hi_m) == hi_m {
                    id = n.a;
                    stripped = true;
                } else if (structural_kb(cx, n.a, 6).one & hi_m) == hi_m {
                    id = n.b;
                    stripped = true;
                } else {
                    break;
                }
            }
            OpCode::Or | OpCode::Xor => {
                if (structural_live_bits(cx, n.b, 6) & hi_m) == 0 {
                    id = n.a;
                    stripped = true;
                } else if (structural_live_bits(cx, n.a, 6) & hi_m) == 0 {
                    id = n.b;
                    stripped = true;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    stripped.then_some((id, inv))
}

/// Strips outer `And(_, const_mask)`, `Xor(_, const)`, `Not`, `Zext`, low `Extract(_, 0)`,
/// and `Xor(Select(c, k1, k2), x)` (when `k1` and `k2` agree on `chunk_m`) to represent
/// `id` on `chunk_m` as `((base & kept_mask) ^ pre_xor) & chunk_m`.
fn peel_masked_base_on(cx: &Context, mut id: u32, chunk_m: u64) -> (u32, u64, u64) {
    let mut kept = chunk_m;
    let mut pre_xor = 0u64;
    for _ in 0..8 {
        let n = cx.node(id);
        match n.op {
            OpCode::Not => {
                // `((~a) & kept) ^ pre_xor == (a & kept) ^ (pre_xor ^ kept)`
                pre_xor ^= kept;
                id = n.a;
            }
            OpCode::Xor => {
                if let Some(k) = const_u64(cx, n.b) {
                    pre_xor ^= k & kept;
                    id = n.a;
                } else if let Some(k) = const_u64(cx, n.a) {
                    pre_xor ^= k & kept;
                    id = n.b;
                } else {
                    // Check `Xor(Select(c, k1, k2), x)` (including `Zext`/`And(_, mask)` wrappers
                    // that preserve `kept`) where `k1` and `k2` agree on `kept`.
                    let sel_const = [(n.a, n.b), (n.b, n.a)].into_iter().find_map(|(s, other)| {
                        let mut cur = s;
                        for _ in 0..4 {
                            let cn = cx.node(cur);
                            match cn.op {
                                OpCode::Zext if cx.wid(cn.a) <= 64 => cur = cn.a,
                                OpCode::And
                                    if const_u64(cx, cn.b)
                                        .is_some_and(|km| (km & kept) == kept) =>
                                {
                                    cur = cn.a;
                                }
                                OpCode::And
                                    if const_u64(cx, cn.a)
                                        .is_some_and(|km| (km & kept) == kept) =>
                                {
                                    cur = cn.b;
                                }
                                _ => break,
                            }
                        }
                        let sn = cx.node(cur);
                        if sn.op == OpCode::Select
                            && let (Some(k1), Some(k2)) = (const_u64(cx, sn.b), const_u64(cx, sn.c))
                            && ((k1 ^ k2) & kept) == 0
                        {
                            Some((other, k1 & kept))
                        } else {
                            None
                        }
                    });
                    if let Some((other, kc)) = sel_const {
                        pre_xor ^= kc;
                        id = other;
                    } else if (structural_live_bits(cx, n.b, 4) & kept) == 0 {
                        id = n.a;
                    } else if (structural_live_bits(cx, n.a, 4) & kept) == 0 {
                        id = n.b;
                    } else {
                        break;
                    }
                }
            }
            OpCode::And => {
                // `((a & k) & kept) ^ pre_xor == (a & (kept & k)) ^ pre_xor` (`pre_xor` is outside `& k`!)
                if let Some(k) = const_u64(cx, n.b) {
                    kept &= k;
                    id = n.a;
                } else if let Some(k) = const_u64(cx, n.a) {
                    kept &= k;
                    id = n.b;
                } else {
                    break;
                }
            }
            OpCode::Zext => {
                kept &= low_u64(cx.wid(n.a));
                id = n.a;
            }
            OpCode::Extract if n.b == 0 && cx.wid(n.a) <= 64 => {
                kept &= low_u64(n.width);
                id = n.a;
            }
            _ => break,
        }
    }
    (id, kept, pre_xor)
}

/// Strips `Zext`, `Extract(_, 0)`, and redundant `And(_, K)` wrappers that preserve every bit
/// in `mask`.
fn strip_low_cast_on(cx: &Context, mut id: u32, mask: u64) -> u32 {
    if mask == 0 {
        return id;
    }
    let hi_bit = (64 - mask.leading_zeros()) as u16;
    for _ in 0..6 {
        let n = cx.node(id);
        match n.op {
            OpCode::Zext if cx.wid(n.a) >= hi_bit => id = n.a,
            OpCode::Extract if n.b == 0 && n.width >= hi_bit && cx.wid(n.a) <= 64 => id = n.a,
            OpCode::And if const_u64(cx, n.b).is_some_and(|km| (km & mask) == mask) => id = n.a,
            OpCode::And if const_u64(cx, n.a).is_some_and(|km| (km & mask) == mask) => id = n.b,
            _ => break,
        }
    }
    id
}

/// Checks whether two peeled chunk bases agree identically on every bit in `mask`
/// (e.g. `zext<64>(S32) ^ v614` vs `trunc<32>(v614) ^ S32` when `mask ⊆ low(32)`).
fn bases_equiv_on_mask(cx: &Context, a: u32, b: u32, mask: u64) -> bool {
    let sa = strip_low_cast_on(cx, a, mask);
    let sb = strip_low_cast_on(cx, b, mask);
    if sa == sb {
        return true;
    }
    let (na, nb) = (cx.node(sa), cx.node(sb));
    if na.op == OpCode::Xor && nb.op == OpCode::Xor {
        let (a0, a1) = (
            strip_low_cast_on(cx, na.a, mask),
            strip_low_cast_on(cx, na.b, mask),
        );
        let (b0, b1) = (
            strip_low_cast_on(cx, nb.a, mask),
            strip_low_cast_on(cx, nb.b, mask),
        );
        return (a0 == b0 && a1 == b1) || (a0 == b1 && a1 == b0);
    }
    false
}

/// Small exact affine-sum fingerprint modulo `2^mod_w` (`Add`/`Sub`/`Neg`/`Not`/`Extract(0)`/`Zext`),
/// unifying e.g. `~trunc<32>(x52) + trunc<32>(x49) + 31` with `x49 - x52 + 30` mod `2^32`.
fn affine_mod_fingerprint(
    cx: &Context,
    root: u32,
    mod_w: u16,
) -> Option<(u64, [(u32, u64); 4], usize)> {
    if mod_w == 0 || mod_w > 64 {
        return None;
    }
    let m = low_u64(mod_w);
    let mut k = 0u64;
    let mut terms: [(u32, u64); 4] = [(0, 0); 4];
    let mut len = 0usize;
    let mut stack: Vec<(u32, u64)> = vec![(root, 1)];
    let mut steps = 0usize;
    while let Some((id, c)) = stack.pop() {
        let c = c & m;
        if c == 0 {
            continue;
        }
        steps += 1;
        if steps > 16 {
            return None;
        }
        if let Some(kv) = const_u64(cx, id) {
            k = k.wrapping_add(kv.wrapping_mul(c)) & m;
            continue;
        }
        let n = cx.node(id);
        match n.op {
            OpCode::Add => {
                stack.push((n.a, c));
                stack.push((n.b, c));
            }
            OpCode::Sub => {
                stack.push((n.a, c));
                stack.push((n.b, c.wrapping_neg() & m));
            }
            OpCode::Neg => stack.push((n.a, c.wrapping_neg() & m)),
            OpCode::Not => {
                // `~a == -1 - a`
                k = k.wrapping_sub(c) & m;
                stack.push((n.a, c.wrapping_neg() & m));
            }
            OpCode::Extract if n.b == 0 && n.width >= mod_w && cx.wid(n.a) <= 64 => {
                stack.push((n.a, c));
            }
            OpCode::Zext if cx.wid(n.a) >= mod_w => {
                stack.push((n.a, c));
            }
            _ => {
                let leaf = strip_low_cast_on(cx, id, m);
                if let Some(pos) = terms[..len].iter().position(|&(t, _)| t == leaf) {
                    terms[pos].1 = terms[pos].1.wrapping_add(c) & m;
                } else if len < 4 {
                    terms[len] = (leaf, c);
                    len += 1;
                } else {
                    return None;
                }
            }
        }
    }
    let mut out = [(0u32, 0u64); 4];
    let mut out_len = 0usize;
    for &(t, c) in &terms[..len] {
        if (c & m) != 0 {
            out[out_len] = (t, c & m);
            out_len += 1;
        }
    }
    out[..out_len].sort_unstable_by_key(|&(t, _)| t);
    (out_len > 0).then_some((k & m, out, out_len))
}

#[derive(Copy, Clone, Debug, PartialEq)]
struct AddChunk {
    base: u32,
    lo: u16,
    hi: u16,
    out_shift: u16,
    hi_cout: u8,
    base_mask: u64,
    pre_xor: u64,
    k_eff: u64,
    slot: usize,
}

#[inline]
fn rotl_u64(v: u64, r: u16, w: u16) -> u64 {
    let m = low_u64(w);
    let v = v & m;
    let r = r % w;
    if r == 0 {
        v
    } else {
        ((v << r) | (v >> (w - r))) & m
    }
}

/// Represents `id`'s low `need_bits` bits (`0..need_bits`) as `(rotl(v, rot_left) ^ xor_const)`
/// where `v` has width `target_w` (`<= 64`). Sound modulo `2^need_bits`.
fn rot_xor_mod_bits(
    cx: &Context,
    id: u32,
    target_w: u16,
    need_bits: u16,
    depth: u8,
) -> Option<(u32, u16, u64)> {
    if need_bits == 0 || need_bits > target_w || target_w == 0 || target_w > 64 || depth == 0 {
        return None;
    }
    let nm = low_u64(need_bits);
    let n = cx.node(id);
    match n.op {
        OpCode::RotL | OpCode::RotR if n.width == target_w => {
            let rc = const_u64(cx, n.b)?;
            let r = (rc % u64::from(target_w)) as u16;
            let left_r = if n.op == OpCode::RotL {
                r
            } else {
                (target_w - r) % target_w
            };
            if let Some((v, ri, ki)) =
                rot_xor_mod_bits(cx, n.a, target_w, target_w, depth - 1)
            {
                Some((
                    v,
                    (ri + left_r) % target_w,
                    rotl_u64(ki, left_r, target_w) & nm,
                ))
            } else {
                Some((n.a, left_r, 0))
            }
        }
        OpCode::Xor if n.width >= need_bits => {
            let (other, k) = match (const_u64(cx, n.a), const_u64(cx, n.b)) {
                (None, Some(k)) => (n.a, k),
                (Some(k), None) => (n.b, k),
                _ => return (n.width == target_w).then_some((id, 0, 0)),
            };
            let (v, r, ki) = rot_xor_mod_bits(cx, other, target_w, need_bits, depth - 1)?;
            Some((v, r, (ki ^ k) & nm))
        }
        OpCode::Not if n.width >= need_bits => {
            let (v, r, ki) = rot_xor_mod_bits(cx, n.a, target_w, need_bits, depth - 1)?;
            Some((v, r, (!ki) & nm))
        }
        OpCode::And if n.width >= need_bits => {
            let other = match (const_u64(cx, n.a), const_u64(cx, n.b)) {
                (None, Some(k)) if (k & nm) == nm => Some(n.a),
                (Some(k), None) if (k & nm) == nm => Some(n.b),
                _ => None,
            };
            if let Some(other) = other {
                rot_xor_mod_bits(cx, other, target_w, need_bits, depth - 1)
            } else {
                (n.width == target_w).then_some((id, 0, 0))
            }
        }
        OpCode::Zext if cx.wid(n.a) >= need_bits => {
            rot_xor_mod_bits(cx, n.a, target_w, need_bits, depth - 1)
        }
        OpCode::Extract if n.width >= need_bits => {
            let off = n.b as u16;
            let aw = cx.wid(n.a);
            if aw > 64 || off.saturating_add(need_bits) > aw {
                return None;
            }
            if let Some((v, r, ki)) =
                rot_xor_mod_bits(cx, n.a, target_w, off + need_bits, depth - 1)
            {
                Some((
                    v,
                    (r + target_w - (off % target_w)) % target_w,
                    (ki >> off) & nm,
                ))
            } else if aw == target_w {
                Some((n.a, (target_w - (off % target_w)) % target_w, 0))
            } else {
                None
            }
        }
        OpCode::LShr if n.width == target_w => {
            let Some(sh) = const_u64(cx, n.b) else {
                return Some((id, 0, 0));
            };
            if sh == 0 {
                return rot_xor_mod_bits(cx, n.a, target_w, need_bits, depth - 1);
            }
            if sh >= u64::from(target_w) {
                return None;
            }
            let s = sh as u16;
            if s.saturating_add(need_bits) > target_w {
                return None;
            }
            let an = cx.node(n.a);
            if an.op == OpCode::Shl
                && let Some(shl) = const_u64(cx, an.b)
                && shl <= sh
            {
                let eff_s = (sh - shl) as u16;
                if eff_s == 0 {
                    return rot_xor_mod_bits(cx, an.a, target_w, need_bits, depth - 1);
                }
                if let Some((v, r, ki)) =
                    rot_xor_mod_bits(cx, an.a, target_w, eff_s + need_bits, depth - 1)
                {
                    return Some((v, (r + target_w - eff_s) % target_w, (ki >> eff_s) & nm));
                }
                return Some((an.a, (target_w - eff_s) % target_w, 0));
            }
            if let Some((v, r, ki)) =
                rot_xor_mod_bits(cx, n.a, target_w, s + need_bits, depth - 1)
            {
                Some((v, (r + target_w - s) % target_w, (ki >> s) & nm))
            } else {
                Some((n.a, (target_w - s) % target_w, 0))
            }
        }
        _ => (n.width == target_w).then_some((id, 0, 0)),
    }
}

/// Like [`rot_xor_mod_bits`], but reads bits `shift .. shift + need_bits` of `id`
/// (equivalent to `rot_xor_mod_bits(id >>u shift, target_w, need_bits)` without allocating a node).
fn rot_xor_mod_bits_shifted(
    cx: &Context,
    id: u32,
    shift: u16,
    target_w: u16,
    need_bits: u16,
    depth: u8,
) -> Option<(u32, u16, u64)> {
    if shift == 0 {
        return rot_xor_mod_bits(cx, id, target_w, need_bits, depth);
    }
    if need_bits == 0
        || depth == 0
        || target_w == 0
        || target_w > 64
        || shift.saturating_add(need_bits) > cx.wid(id).min(target_w)
    {
        return None;
    }
    let nm = low_u64(need_bits);
    let n = cx.node(id);
    match n.op {
        OpCode::Xor => {
            let (other, k) = match (const_u64(cx, n.a), const_u64(cx, n.b)) {
                (None, Some(k)) => (n.a, k),
                (Some(k), None) => (n.b, k),
                _ => return None,
            };
            let (v, r, ki) =
                rot_xor_mod_bits_shifted(cx, other, shift, target_w, need_bits, depth - 1)?;
            Some((v, r, (ki ^ (k >> shift)) & nm))
        }
        OpCode::Not => {
            let (v, r, ki) =
                rot_xor_mod_bits_shifted(cx, n.a, shift, target_w, need_bits, depth - 1)?;
            Some((v, r, (!ki) & nm))
        }
        OpCode::And => {
            let need_shifted = nm << shift;
            let other = match (const_u64(cx, n.a), const_u64(cx, n.b)) {
                (None, Some(k)) if (k & need_shifted) == need_shifted => Some(n.a),
                (Some(k), None) if (k & need_shifted) == need_shifted => Some(n.b),
                _ => None,
            }?;
            rot_xor_mod_bits_shifted(cx, other, shift, target_w, need_bits, depth - 1)
        }
        _ => {
            let (v, r, ki) =
                rot_xor_mod_bits(cx, id, target_w, shift + need_bits, depth - 1)?;
            Some((
                v,
                (r + target_w - (shift % target_w)) % target_w,
                (ki >> shift) & nm,
            ))
        }
    }
}

/// Normalizes `(base * m)` mod `2^w` when `base` has `tz > 0` structurally zero trailing bits:
/// `base * m == (base >>u tz) * (m << tz)` mod `2^w`. Returns `(tz, (m << tz) & low(w))`.
fn mul_factor_norm(cx: &Context, base: u32, m: u64, w: u16) -> (u16, u64) {
    let full = low_u64(w);
    let m = m & full;
    if m == 0 {
        return (0, 0);
    }
    let live = structural_live_bits(cx, base, 4) & full;
    let btz = live.trailing_zeros() as u16;
    if btz == 0 || btz >= w {
        (0, m)
    } else {
        (btz, (m << btz) & full)
    }
}

fn unwrap_not_cond(cx: &Context, cond: u32, yes: u32, no: u32) -> (u32, u32, u32) {
    let n = cx.node(cond);
    match n.op {
        OpCode::Not => (n.a, no, yes),
        OpCode::Xor if const_u64(cx, n.a) == Some(1) => (n.b, no, yes),
        OpCode::Xor if const_u64(cx, n.b) == Some(1) => (n.a, no, yes),
        _ => (cond, yes, no),
    }
}

/// Computes `(t, k_lo)` (`0 <= t <= w`, `k_lo == k_lo & low_u64(t)`) such that for all inputs
/// `(id & low_u64(t)) == k_lo`, using only pure structural facts (no external `Assumptions`).
fn const_low_prefix(cx: &Context, id: u32, w: u16, depth: u8) -> (u16, u64) {
    if w == 0 || w > 64 {
        return (0, 0);
    }
    let full = low_u64(w);
    if let Some(v) = const_u64(cx, id) {
        return (w, v & full);
    }
    if depth == 0 {
        return (0, 0);
    }
    let n = cx.node(id);
    if n.width != w {
        return (0, 0);
    }
    match n.op {
        OpCode::Not => {
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            (ta, (!ka) & low_u64(ta))
        }
        OpCode::Neg => {
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            (ta, ka.wrapping_neg() & low_u64(ta))
        }
        OpCode::Add => {
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            let (tb, kb) = const_low_prefix(cx, n.b, w, depth - 1);
            let t = ta.min(tb);
            (t, ka.wrapping_add(kb) & low_u64(t))
        }
        OpCode::Sub => {
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            let (tb, kb) = const_low_prefix(cx, n.b, w, depth - 1);
            let t = ta.min(tb);
            (t, ka.wrapping_sub(kb) & low_u64(t))
        }
        OpCode::Xor => {
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            let (tb, kb) = const_low_prefix(cx, n.b, w, depth - 1);
            let t = ta.min(tb);
            (t, (ka ^ kb) & low_u64(t))
        }
        OpCode::Shl => {
            let Some(sh) = const_u64(cx, n.b) else {
                return (0, 0);
            };
            if sh >= u64::from(w) {
                return (w, 0);
            }
            let s = sh as u16;
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            let t = ta.saturating_add(s).min(w);
            (t, (ka << s) & low_u64(t))
        }
        OpCode::Mul => {
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            let (tb, kb) = const_low_prefix(cx, n.b, w, depth - 1);
            let t = if ta == w {
                if ka == 0 {
                    w
                } else {
                    tb.saturating_add(ka.trailing_zeros() as u16).min(w)
                }
            } else if tb == w {
                if kb == 0 {
                    w
                } else {
                    ta.saturating_add(kb.trailing_zeros() as u16).min(w)
                }
            } else {
                let t1 = ta.saturating_add(tb).min(w);
                let t2 = if kb == 0 {
                    w
                } else {
                    ta.saturating_add(kb.trailing_zeros() as u16).min(w)
                };
                let t3 = if ka == 0 {
                    w
                } else {
                    tb.saturating_add(ka.trailing_zeros() as u16).min(w)
                };
                t1.min(t2).min(t3)
            };
            (t, ka.wrapping_mul(kb) & low_u64(t))
        }
        OpCode::And => {
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            let (tb, kb) = const_low_prefix(cx, n.b, w, depth - 1);
            let ma = low_u64(ta);
            let mb = low_u64(tb);
            let az = (!ka) & ma;
            let ao = ka & ma;
            let bz = (!kb) & mb;
            let bo = kb & mb;
            let rz = az | bz;
            let ro = ao & bo;
            let rk = rz | ro;
            let t = ((!rk) & full).trailing_zeros().min(u32::from(w)) as u16;
            (t, ro & low_u64(t))
        }
        OpCode::Or => {
            let (ta, ka) = const_low_prefix(cx, n.a, w, depth - 1);
            let (tb, kb) = const_low_prefix(cx, n.b, w, depth - 1);
            let ma = low_u64(ta);
            let mb = low_u64(tb);
            let az = (!ka) & ma;
            let ao = ka & ma;
            let bz = (!kb) & mb;
            let bo = kb & mb;
            let ro = ao | bo;
            let rz = az & bz;
            let rk = rz | ro;
            let t = ((!rk) & full).trailing_zeros().min(u32::from(w)) as u16;
            (t, ro & low_u64(t))
        }
        OpCode::Zext => {
            let aw = cx.wid(n.a);
            if aw == 0 || aw > 64 {
                return (0, 0);
            }
            let (ta, ka) = const_low_prefix(cx, n.a, aw, depth - 1);
            if ta == aw { (w, ka) } else { (ta, ka) }
        }
        OpCode::Select => {
            let (ta, ka) = const_low_prefix(cx, n.b, w, depth - 1);
            let (tb, kb) = const_low_prefix(cx, n.c, w, depth - 1);
            let common = ta.min(tb);
            let diff = (ka ^ kb) & low_u64(common);
            let t = if diff == 0 {
                common
            } else {
                diff.trailing_zeros() as u16
            };
            (t, ka & low_u64(t))
        }
        _ => (0, 0),
    }
}

/// If `id` only depends on at most 4 bits of a single `w`-bit node `var` (each reached through
/// `var & const_mask` or `var` under a bitwise constant mask), returns `Some((var, bit_mask))`.
fn single_var_bit_support(
    cx: &Context,
    id: u32,
    w: u16,
    depth: u8,
) -> Option<(Option<u32>, u64)> {
    let full = low_u64(w);
    if const_u64(cx, id).is_some() {
        return Some((None, 0));
    }
    if depth == 0 || cx.wid(id) != w {
        return None;
    }
    let n = cx.node(id);
    let merge = |a: (Option<u32>, u64), b: (Option<u32>, u64)| -> Option<(Option<u32>, u64)> {
        let var = match (a.0, b.0) {
            (Some(x), Some(y)) if x != y => return None,
            (Some(x), _) | (_, Some(x)) => Some(x),
            (None, None) => None,
        };
        let mask = (a.1 | b.1) & full;
        (mask.count_ones() <= 4).then_some((var, mask))
    };
    match n.op {
        OpCode::And => {
            if let Some((other, km)) = match (const_u64(cx, n.a), const_u64(cx, n.b)) {
                (None, Some(k)) => Some((n.a, k & full)),
                (Some(k), None) => Some((n.b, k & full)),
                _ => None,
            } {
                if km == 0 {
                    return Some((None, 0));
                }
                if km.count_ones() <= 4 {
                    // Check if `other` is a pure bitwise leaf (`var`, `~var`, `var ^ K`, `var | K`).
                    let mut cur = other;
                    let mut pure = true;
                    for _ in 0..4 {
                        let cn = cx.node(cur);
                        match cn.op {
                            OpCode::Not => cur = cn.a,
                            OpCode::Xor | OpCode::Or => {
                                if const_u64(cx, cn.b).is_some() {
                                    cur = cn.a;
                                } else if const_u64(cx, cn.a).is_some() {
                                    cur = cn.b;
                                } else {
                                    pure = false;
                                    break;
                                }
                            }
                            _ => break,
                        }
                    }
                    if pure && cx.wid(cur) == w && const_u64(cx, cur).is_none() {
                        return Some((Some(cur), km));
                    }
                }
            }
            let a = single_var_bit_support(cx, n.a, w, depth - 1)?;
            let b = single_var_bit_support(cx, n.b, w, depth - 1)?;
            merge(a, b)
        }
        OpCode::Not | OpCode::Neg => single_var_bit_support(cx, n.a, w, depth - 1),
        OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Or | OpCode::Xor => {
            let a = single_var_bit_support(cx, n.a, w, depth - 1)?;
            let b = single_var_bit_support(cx, n.b, w, depth - 1)?;
            merge(a, b)
        }
        OpCode::Shl | OpCode::LShr if const_u64(cx, n.b).is_some() => {
            single_var_bit_support(cx, n.a, w, depth - 1)
        }
        _ => None,
    }
}

/// Evaluates `id` at width `w` when the sole variable node `var` takes value `var_val`.
fn eval_single_var_u64(cx: &Context, id: u32, var: u32, var_val: u64, w: u16, depth: u8) -> Option<u64> {
    let full = low_u64(w);
    if id == var {
        return Some(var_val & full);
    }
    if let Some(v) = const_u64(cx, id) {
        return Some(v & full);
    }
    if depth == 0 || cx.wid(id) != w {
        return None;
    }
    let n = cx.node(id);
    match n.op {
        OpCode::Not => Some((!eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?) & full),
        OpCode::Neg => Some(
            eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?
                .wrapping_neg()
                & full,
        ),
        OpCode::Add => {
            let a = eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?;
            let b = eval_single_var_u64(cx, n.b, var, var_val, w, depth - 1)?;
            Some(a.wrapping_add(b) & full)
        }
        OpCode::Sub => {
            let a = eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?;
            let b = eval_single_var_u64(cx, n.b, var, var_val, w, depth - 1)?;
            Some(a.wrapping_sub(b) & full)
        }
        OpCode::Mul => {
            let a = eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?;
            let b = eval_single_var_u64(cx, n.b, var, var_val, w, depth - 1)?;
            Some(a.wrapping_mul(b) & full)
        }
        OpCode::And => {
            let a = eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?;
            let b = eval_single_var_u64(cx, n.b, var, var_val, w, depth - 1)?;
            Some((a & b) & full)
        }
        OpCode::Or => {
            let a = eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?;
            let b = eval_single_var_u64(cx, n.b, var, var_val, w, depth - 1)?;
            Some((a | b) & full)
        }
        OpCode::Xor => {
            let a = eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?;
            let b = eval_single_var_u64(cx, n.b, var, var_val, w, depth - 1)?;
            Some((a ^ b) & full)
        }
        OpCode::Shl => {
            let a = eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?;
            let s = const_u64(cx, n.b)?;
            Some(if s >= u64::from(w) { 0 } else { (a << s) & full })
        }
        OpCode::LShr => {
            let a = eval_single_var_u64(cx, n.a, var, var_val, w, depth - 1)?;
            let s = const_u64(cx, n.b)?;
            Some(if s >= u64::from(w) { 0 } else { (a >> s) & full })
        }
        _ => None,
    }
}

/// Flattens an `Add`/`Sub`/`Neg`/`Mul(const, _)` sum at width `w` into `(terms, konst)`.
/// Also linearizes high-only products `a * b == a * k_b + b * k_a - k_a * k_b` when `a` and `b`
/// have constant low prefixes `t_a + t_b >= w` (`(a - k_a) * (b - k_b) == 0 mod 2^w`).
fn collect_linear_terms(
    cx: &Context,
    root: u32,
    w: u16,
    max_terms: usize,
) -> Option<(Vec<(u32, u64)>, u64)> {
    use crate::engine::dispatch::bit;
    let m = low_u64(w);
    let arith_ops = bit(OpCode::Mul)
        | bit(OpCode::Add)
        | bit(OpCode::Sub)
        | bit(OpCode::Neg)
        | bit(OpCode::Shl);
    let mut map: IdMap<u32, u64> = IdMap::default();
    let mut k = 0u64;
    let mut stack: Vec<(u32, u64)> = vec![(root, 1)];
    let mut steps = 0usize;
    while let Some((id, coeff)) = stack.pop() {
        let c = coeff & m;
        if c == 0 {
            continue;
        }
        steps += 1;
        if steps > max_terms * 8 {
            return None;
        }
        if let Some(v) = const_u64(cx, id) {
            k = k.wrapping_add(v.wrapping_mul(c)) & m;
            continue;
        }
        let n = cx.node(id);
        match n.op {
            OpCode::Add => {
                stack.push((n.b, c));
                stack.push((n.a, c));
            }
            OpCode::Sub => {
                stack.push((n.b, c.wrapping_neg() & m));
                stack.push((n.a, c));
            }
            OpCode::Neg => {
                stack.push((n.a, c.wrapping_neg() & m));
            }
            OpCode::Mul => {
                if let Some(kv) = const_u64(cx, n.a) {
                    stack.push((n.b, c.wrapping_mul(kv) & m));
                } else if let Some(kv) = const_u64(cx, n.b) {
                    stack.push((n.a, c.wrapping_mul(kv) & m));
                } else {
                    let (ta, ka) = const_low_prefix(cx, n.a, w, 10);
                    let (tb, kb) = const_low_prefix(cx, n.b, w, 10);
                    if ta > 0 && tb > 0 && ta.saturating_add(tb) >= w {
                        stack.push((n.b, c.wrapping_mul(ka) & m));
                        stack.push((n.a, c.wrapping_mul(kb) & m));
                        k = k.wrapping_sub(c.wrapping_mul(ka.wrapping_mul(kb))) & m;
                    } else {
                        *map.entry(id).or_default() =
                            map.get(&id).copied().unwrap_or(0).wrapping_add(c) & m;
                    }
                }
            }
            OpCode::Shl if const_u64(cx, n.b).is_some_and(|s| s < u64::from(w)) => {
                let s = const_u64(cx, n.b).unwrap();
                stack.push((n.a, (c << s) & m));
            }
            OpCode::Or | OpCode::Xor
                if (matches!(
                    cx.node(n.a).op,
                    OpCode::Mul
                        | OpCode::Add
                        | OpCode::Sub
                        | OpCode::Neg
                        | OpCode::Shl
                        | OpCode::Or
                ) || matches!(
                    cx.node(n.b).op,
                    OpCode::Mul
                        | OpCode::Add
                        | OpCode::Sub
                        | OpCode::Neg
                        | OpCode::Shl
                        | OpCode::Or
                )) && (cx.meta[id as usize].ops & arith_ops) != 0
                    && (structural_live_bits(cx, n.a, 6)
                        & structural_live_bits(cx, n.b, 6)
                        & m)
                        == 0 =>
            {
                stack.push((n.b, c));
                stack.push((n.a, c));
            }
            _ => {
                *map.entry(id).or_default() =
                    map.get(&id).copied().unwrap_or(0).wrapping_add(c) & m;
            }
        }
        if map.len() > max_terms {
            return None;
        }
    }
    let mut sorted: Vec<(u32, u64)> = map.into_iter().filter(|&(_, c)| (c & m) != 0).collect();
    sorted.sort_unstable_by_key(|&(id, _)| id);
    Some((sorted, k & m))
}

fn cast_to_width(cx: &mut Context, e: u32, target_w: u16) -> Result<u32, Error> {
    let w = cx.wid(e);
    if w == target_w {
        Ok(e)
    } else if w < target_w {
        cx.c_zext(e, target_w)
    } else {
        cx.c_extract(e, 0, target_w)
    }
}

fn unwrap_bit_slice(cx: &Context, mut e: u32, mut off: u16, mut avail: u16) -> (u32, u16, u16) {
    for _ in 0..8 {
        if avail == 0 {
            break;
        }
        let n = cx.node(e);
        match n.op {
            OpCode::Extract => {
                let aw = cx.wid(n.a);
                if aw == 0 || aw > 64 {
                    break;
                }
                let lo = n.b as u16;
                let inner_avail = n.width.saturating_sub(off);
                avail = avail
                    .min(inner_avail)
                    .min(aw.saturating_sub(lo.saturating_add(off)));
                off = off.saturating_add(lo);
                e = n.a;
            }
            OpCode::Zext => {
                let aw = cx.wid(n.a);
                if aw == 0 || aw > 64 {
                    break;
                }
                avail = avail.min(aw.saturating_sub(off));
                e = n.a;
            }
            OpCode::LShr => {
                if let Some(sh) = const_u64(cx, n.b)
                    && sh < u64::from(n.width)
                {
                    let sh = sh as u16;
                    avail = avail.min(n.width.saturating_sub(off.saturating_add(sh)));
                    off = off.saturating_add(sh);
                    e = n.a;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    (e, off, avail)
}

fn sliced_at_width(
    cx: &mut Context,
    base: u32,
    total_off: u16,
    target_w: u16,
) -> Result<Option<(u32, u16)>, Error> {
    let bw = cx.wid(base);
    if bw == 0 || bw > 64 || total_off >= bw {
        return Ok(None);
    }
    let non_zero = (bw - total_off).min(target_w);
    let shifted = if total_off == 0 {
        cast_to_width(cx, base, target_w)?
    } else if bw == target_w {
        let sh = cx.mk_const_u64(target_w, u64::from(total_off))?;
        cx.c_bin(BinOp::LShr, base, sh)?
    } else {
        let ext = cx.c_extract(base, total_off, non_zero)?;
        cast_to_width(cx, ext, target_w)?
    };
    Ok(Some((shifted, non_zero)))
}

struct BpCtx<'a> {
    max_vars: usize,
    cap_slots: usize,
    root_w: u16,
    root_valid_bits: u16,
    base_shift: u16,
    vars: Vec<BpSlot>,
    memo: IdMap<(u32, u16, u16), BpTable>,
    add_chunks: Vec<AddChunk>,
    has_special: bool,
    stop: Option<&'a IdSet<u32>>,
    expand_add: bool,
    /// Wider words whose tables step 0 of `bp_add_table` is computing.
    unifying: Vec<u32>,
    /// The call's work, one unit a table read (memo hits are free), against `max_work`.
    work: &'a mut u64,
    max_work: u64,
    /// Table reads in progress, nested (at most [`MAX_BP_DEPTH`]).
    depth: u16,
    /// [`structural_live_bits`] by node and depth: a pure function of both, asked again at
    /// every read of a sum or a word.
    live: IdMap<(u32, u8), u64>,
    /// The keys of `memo` in the order they were added (see [`BpCtx::undo`]).
    memo_log: Vec<(u32, u16, u16)>,
}

/// The most table reads [`BpCtx::bp_table`] nests before reading a node as an opaque word.
/// Each level holds a few stack frames of about 10 KiB in a release build: a chain of 270
/// sums overflowed an 8 MiB stack, and a thread's is often 2 MiB.
const MAX_BP_DEPTH: u16 = 32;

/// What a trial reading of [`BpCtx`] may change, as it was before the trial (the memo by the
/// length of its journal).
struct BpSaved {
    vars: Vec<BpSlot>,
    memo_len: usize,
    add_chunks: Vec<AddChunk>,
    has_special: bool,
}

impl BpCtx<'_> {
    fn save(&self) -> BpSaved {
        BpSaved {
            vars: self.vars.clone(),
            memo_len: self.memo_log.len(),
            add_chunks: self.add_chunks.clone(),
            has_special: self.has_special,
        }
    }

    /// Memoizes `t`, journaled for [`undo`](Self::undo).
    fn remember(&mut self, key: (u32, u16, u16), t: &BpTable) {
        self.memo.insert(key, t.clone());
        self.memo_log.push(key);
    }

    /// Undoes a trial that failed after [`save`](Self::save): the slots it allocated or
    /// widened go back, and so do the tables it memoized that read them. A table that reads
    /// only slots the trial left as they were stays: it is exact in those slots, which keep
    /// their meaning. (Dropping every table read each operand of a failed trial twice, so a
    /// chain of such nodes, each reading the one below, was read exponentially often in its
    /// length.) Only the trial's own entries are looked at.
    fn undo(&mut self, saved: BpSaved) {
        let slot_bits = self.cap_slots.trailing_zeros() as usize;
        let mut changed = 0usize;
        for j in 0..slot_bits {
            if saved.vars.get(j) != self.vars.get(j) {
                changed |= 1 << j;
            }
        }
        if changed != 0 {
            let cap = self.cap_slots;
            let mut kept = saved.memo_len;
            for at in saved.memo_len..self.memo_log.len() {
                let key = self.memo_log[at];
                let reads_changed = self.memo.get(&key).is_some_and(|t| {
                    let s = t.as_slice();
                    (0..slot_bits).filter(|j| changed >> j & 1 == 1).any(|j| {
                        (0..cap)
                            .filter(|i| i >> j & 1 == 0)
                            .any(|i| s[i] != s[i | 1 << j])
                    })
                });
                if reads_changed {
                    self.memo.remove(&key);
                } else {
                    self.memo_log[kept] = key;
                    kept += 1;
                }
            }
            self.memo_log.truncate(kept);
        }
        self.vars = saved.vars;
        self.add_chunks = saved.add_chunks;
        self.has_special = saved.has_special;
    }

    fn live_bits(&mut self, cx: &Context, id: u32, depth: u8) -> u64 {
        *self
            .live
            .entry((id, depth))
            .or_insert_with(|| structural_live_bits(cx, id, depth))
    }

    fn bp_var(&mut self, cx: &Context, var: BpVar, vm: u64) -> Option<BpTable> {
        self.bp_var_masked(cx, var, vm, None).map(|(t, _)| t)
    }

    /// Allocates or reuses a slot for `var` on active mask `vm`. When `claim_override` is `Some(m)`,
    /// restricts a newly claimed slot mask to `m & live` so disjoint bit-ranges of full-width words
    /// can pack into one slot. Returns `(table, slot_index_if_single_slot)`.
    fn bp_var_masked(
        &mut self,
        cx: &Context,
        var: BpVar,
        vm: u64,
        claim_override: Option<u64>,
    ) -> Option<(BpTable, Option<usize>)> {
        let full = low_u64(self.root_w);
        let struct_live = match var {
            BpVar::Word(w) if self.expand_add => self.live_bits(cx, w, 8) & full,
            _ => full,
        };
        let need = vm & struct_live;
        if need == 0 {
            return Some((BpTable::zeros(self.cap_slots), None));
        }
        // 1. Existing exact member(s): cover as much of `need` as already stored (or expandable).
        let mut covered = 0u64;
        let mut acc = BpTable::zeros(self.cap_slots);
        let mut single_slot: Option<usize> = None;
        for j in 0..self.vars.len() {
            let Some(m_idx) = self.vars[j].members.iter().position(|&(v, _)| v == var) else {
                continue;
            };
            let cur_live = self.vars[j].members[m_idx].1;
            let hit = need & cur_live;
            let rem_here = (need & !covered) & !cur_live;
            let expand = if rem_here != 0 && (self.vars[j].used & rem_here) == 0 {
                self.vars[j].members[m_idx].1 |= rem_here;
                self.vars[j].used |= rem_here;
                rem_here
            } else {
                0
            };
            let take = (hit | expand) & !covered;
            if take != 0 {
                let part = BpTable::var_table(j, take, self.cap_slots);
                for (d, &s) in acc.as_mut_slice().iter_mut().zip(part.as_slice()) {
                    *d |= s;
                }
                covered |= take;
                // One slot only when it alone holds every bit asked for: a word whose bits
                // two slots share is no one slot's.
                single_slot = (take == need).then_some(j);
            }
            if covered == need {
                return Some((acc, single_slot));
            }
        }
        let rem = need & !covered;
        // 2. Match equal or bitwise-complement 1-variable affine forms on `rem`.
        if let BpVar::Word(n) = var {
            let mut matched: Option<(usize, usize, SumRel)> = None;
            'outer: for (j, sl) in self.vars.iter().enumerate() {
                for (mi, &(mv, m_live)) in sl.members.iter().enumerate() {
                    let BpVar::Word(existing) = mv else {
                        continue;
                    };
                    if let Some(rel) = sum_form_relation(cx, n, existing, self.root_w, rem) {
                        let rel_m = match rel {
                            SumRel::Equal(m) | SumRel::Complement(m) => m,
                        };
                        if (rem & !rel_m) != 0 {
                            continue;
                        }
                        let missing = rem & !m_live;
                        if missing == 0
                            || ((sl.used & missing) == 0
                                && (structural_live_bits(cx, existing, 8) & missing) == missing)
                        {
                            matched = Some((j, mi, rel));
                            break 'outer;
                        }
                    }
                }
            }
            if let Some((j, mi, rel)) = matched {
                let missing = rem & !self.vars[j].members[mi].1;
                if missing != 0 {
                    self.vars[j].members[mi].1 |= missing;
                    self.vars[j].used |= missing;
                }
                let mut part = BpTable::var_table(j, rem, self.cap_slots);
                if matches!(rel, SumRel::Complement(_)) {
                    for slot in part.as_mut_slice() {
                        *slot = (!*slot) & rem;
                    }
                }
                for (d, &s) in acc.as_mut_slice().iter_mut().zip(part.as_slice()) {
                    *d |= s;
                }
                self.has_special = true;
                // Only return the slot index for direct (non-inverted) matches so callers
                // never record an un-inverted `AddChunk` pointing at a complemented slot.
                let ss = if covered == 0 && matches!(rel, SumRel::Equal(_)) {
                    Some(j)
                } else {
                    None
                };
                return Some((acc, ss));
            }
        }
        // 3. Disjoint-bit packing into an existing word slot, else allocate a new slot.
        let claim = match claim_override {
            Some(ov) if self.expand_add && matches!(var, BpVar::Word(_)) => {
                (ov | rem) & struct_live
            }
            _ => {
                if covered == 0 {
                    struct_live
                } else {
                    rem
                }
            }
        };
        let slot_idx = if self.expand_add
            && matches!(var, BpVar::Word(_))
            && claim != full
            && let Some(j) = self.vars.iter().position(|sl| {
                (sl.used & claim) == 0
                    && sl.members.iter().all(|(v, _)| matches!(v, BpVar::Word(_)))
            }) {
            self.vars[j].members.push((var, claim));
            self.vars[j].used |= claim;
            self.has_special = true;
            j
        } else if self.vars.len() < self.max_vars {
            let j = self.vars.len();
            self.vars.push(BpSlot::single(var, claim));
            j
        } else {
            return None;
        };
        let part = BpTable::var_table(slot_idx, rem, self.cap_slots);
        for (d, &s) in acc.as_mut_slice().iter_mut().zip(part.as_slice()) {
            *d |= s;
        }
        let ss = if covered == 0 { Some(slot_idx) } else { None };
        Some((acc, ss))
    }

    fn bp_leaf(
        &mut self,
        cx: &mut Context,
        e: u32,
        out_shift: u16,
        vm: u64,
    ) -> Result<Option<BpTable>, Error> {
        let c = cast_to_width(cx, e, self.root_w)?;
        let w = if out_shift == 0 {
            c
        } else {
            let s = cx.mk_const_u64(self.root_w, u64::from(out_shift))?;
            cx.c_bin(BinOp::Shl, c, s)?
        };
        Ok(self.bp_var(cx, BpVar::Word(w), vm))
    }

    /// [`bp_table_at`](Self::bp_table_at), one level deeper; at [`MAX_BP_DEPTH`] a node that is
    /// not memoized or constant is read as an opaque word.
    fn bp_table(
        &mut self,
        cx: &mut Context,
        e: u32,
        valid_bits: u16,
        out_shift: u16,
    ) -> Result<Option<BpTable>, Error> {
        if self.depth >= MAX_BP_DEPTH
            && valid_bits != 0
            && out_shift < self.root_w
            && const_u64(cx, e).is_none()
        {
            let valid_bits = valid_bits.min(self.root_w - out_shift);
            if let Some(t) = self.memo.get(&(e, valid_bits, out_shift)) {
                return Ok(Some(t.clone()));
            }
            if !(1..=64).contains(&cx.wid(e)) {
                return Ok(None);
            }
            return self.bp_leaf(cx, e, out_shift, low_u64(valid_bits) << out_shift);
        }
        self.depth += 1;
        let t = self.bp_table_at(cx, e, valid_bits, out_shift);
        self.depth -= 1;
        t
    }

    fn bp_table_at(
        &mut self,
        cx: &mut Context,
        e: u32,
        valid_bits: u16,
        out_shift: u16,
    ) -> Result<Option<BpTable>, Error> {
        if valid_bits == 0 || out_shift >= self.root_w {
            return Ok(Some(BpTable::zeros(self.cap_slots)));
        }
        let valid_bits = valid_bits.min(self.root_w - out_shift);
        if let Some(t) = self.memo.get(&(e, valid_bits, out_shift)) {
            return Ok(Some(t.clone()));
        }
        // A failed trial's tables are undone with the slots they read, and read again after
        // it: a chain of trials, each over the one below, reads exponentially often without
        // a cap. Over the cap the reading fails as an overflow does.
        *self.work += 1;
        if *self.work > self.max_work {
            return Ok(None);
        }
        let vm = low_u64(valid_bits) << out_shift;
        if let Some(kv) = const_u64(cx, e) {
            let mv = (kv << out_shift) & vm;
            if mv != 0 && mv != vm {
                self.has_special = true;
            }
            let t = BpTable::splat(mv, self.cap_slots);
            self.remember((e, valid_bits, out_shift), &t);
            return Ok(Some(t));
        }
        let ew = cx.wid(e);
        if ew == 0 || ew > 64 {
            return Ok(None);
        }
        if self.stop.is_some_and(|st| st.contains(&e)) {
            let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                return Ok(None);
            };
            self.remember((e, valid_bits, out_shift), &t);
            return Ok(Some(t));
        }
        let node = cx.node(e);
        let table = match node.op {
            OpCode::Not => {
                let Some(mut t) = self.bp_table(cx, node.a, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                for slot in t.as_mut_slice() {
                    *slot = (!*slot) & vm;
                }
                t
            }
            OpCode::And
                if self.expand_add
                    && (const_u64(cx, node.a).is_some() || const_u64(cx, node.b).is_some()) =>
            {
                let (other, km) = match (const_u64(cx, node.a), const_u64(cx, node.b)) {
                    (None, Some(k)) => (node.a, k),
                    (Some(k), None) => (node.b, k),
                    _ => unreachable!(),
                };
                let km_v = km & low_u64(valid_bits);
                if km_v == 0 {
                    BpTable::zeros(self.cap_slots)
                } else {
                    let Some(t) = self.bp_and_const(cx, other, km_v, out_shift)? else {
                        return Ok(None);
                    };
                    t
                }
            }
            OpCode::Or
                if self.expand_add
                    && (const_u64(cx, node.a).is_some() || const_u64(cx, node.b).is_some()) =>
            {
                let (other, km) = match (const_u64(cx, node.a), const_u64(cx, node.b)) {
                    (None, Some(k)) => (node.a, k),
                    (Some(k), None) => (node.b, k),
                    _ => unreachable!(),
                };
                let low_v = low_u64(valid_bits);
                let km_v = km & low_v;
                let free_v = (!km_v) & low_v;
                let km_s = km_v << out_shift;
                if free_v == 0 {
                    BpTable::splat(km_s, self.cap_slots)
                } else {
                    let eff_bits = (64 - free_v.leading_zeros()) as u16;
                    let Some(mut t) = self.bp_table(cx, other, eff_bits, out_shift)? else {
                        return Ok(None);
                    };
                    for slot in t.as_mut_slice() {
                        *slot = (*slot | km_s) & vm;
                    }
                    t
                }
            }
            OpCode::And | OpCode::Or | OpCode::Xor => {
                let Some(mut ta) = self.bp_table(cx, node.a, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                let Some(tb) = self.bp_table(cx, node.b, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                match node.op {
                    OpCode::And => {
                        for (a, &b) in ta.as_mut_slice().iter_mut().zip(tb.as_slice()) {
                            *a = (*a & b) & vm;
                        }
                    }
                    OpCode::Or => {
                        for (a, &b) in ta.as_mut_slice().iter_mut().zip(tb.as_slice()) {
                            *a = (*a | b) & vm;
                        }
                    }
                    OpCode::Xor => {
                        for (a, &b) in ta.as_mut_slice().iter_mut().zip(tb.as_slice()) {
                            *a = (*a ^ b) & vm;
                        }
                    }
                    _ => unreachable!(),
                }
                ta
            }
            OpCode::Select if cx.wid(node.a) == 1 => {
                self.has_special = true;
                let (c, yes, no) = unwrap_not_cond(cx, node.a, node.b, node.c);
                if let (Some(yk), Some(nk)) = (const_u64(cx, yes), const_u64(cx, no)) {
                    let low_v = low_u64(valid_bits);
                    let yv = (yk & low_v) << out_shift;
                    let nv = (nk & low_v) << out_shift;
                    let diff = yv ^ nv;
                    if diff == 0 {
                        BpTable::splat(nv, self.cap_slots)
                    } else {
                        let Some(cm) = self.bp_var(cx, BpVar::Cond(c), diff) else {
                            return Ok(None);
                        };
                        let mut out = BpTable::zeros(self.cap_slots);
                        for (o, &cv) in out.as_mut_slice().iter_mut().zip(cm.as_slice()) {
                            *o = ((cv & yv) | (!cv & nv)) & vm;
                        }
                        out
                    }
                } else {
                    let Some(cm) = self.bp_var(cx, BpVar::Cond(c), vm) else {
                        return Ok(None);
                    };
                    let Some(yt) = self.bp_table(cx, yes, valid_bits, out_shift)? else {
                        return Ok(None);
                    };
                    let Some(nt) = self.bp_table(cx, no, valid_bits, out_shift)? else {
                        return Ok(None);
                    };
                    let mut out = BpTable::zeros(self.cap_slots);
                    for (((o, &cv), &yv), &nv) in out
                        .as_mut_slice()
                        .iter_mut()
                        .zip(cm.as_slice())
                        .zip(yt.as_slice())
                        .zip(nt.as_slice())
                    {
                        *o = ((cv & yv) | (!cv & nv)) & vm;
                    }
                    out
                }
            }
            OpCode::Zext => {
                let aw = cx.wid(node.a);
                if aw == 0 || aw > 64 {
                    return Ok(None);
                }
                let inner_bits = valid_bits.min(aw);
                if inner_bits < valid_bits {
                    self.has_special = true;
                }
                let Some(t) = self.bp_table(cx, node.a, inner_bits, out_shift)? else {
                    return Ok(None);
                };
                t
            }
            OpCode::Concat => {
                let lw = cx.wid(node.b);
                let hw = cx.wid(node.a);
                if lw == 0 || hw == 0 || lw + hw > 64 {
                    return Ok(None);
                }
                self.has_special = true;
                let lo_bits = valid_bits.min(lw);
                let Some(mut tlo) = self.bp_table(cx, node.b, lo_bits, out_shift)? else {
                    return Ok(None);
                };
                if valid_bits > lw {
                    let hi_bits = (valid_bits - lw).min(hw);
                    let Some(thi) = self.bp_table(cx, node.a, hi_bits, out_shift + lw)? else {
                        return Ok(None);
                    };
                    for (a, &b) in tlo.as_mut_slice().iter_mut().zip(thi.as_slice()) {
                        *a = (*a | b) & vm;
                    }
                }
                tlo
            }
            OpCode::Shl if self.expand_add => {
                if let Some(s) = const_u64(cx, node.b)
                    && s < u64::from(ew)
                {
                    let s = s as u16;
                    self.has_special = true;
                    if s >= valid_bits {
                        BpTable::zeros(self.cap_slots)
                    } else {
                        let Some(t) = self.bp_table(cx, node.a, valid_bits - s, out_shift + s)?
                        else {
                            return Ok(None);
                        };
                        t
                    }
                } else {
                    let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                        return Ok(None);
                    };
                    t
                }
            }
            OpCode::Mul if self.expand_add => {
                let pow2_shift =
                    [(node.a, node.b), (node.b, node.a)]
                        .into_iter()
                        .find_map(|(val, k)| {
                            let c = const_u64(cx, k)?;
                            (c.is_power_of_two() && c > 1)
                                .then_some((val, c.trailing_zeros() as u16))
                        });
                if let Some((val, s)) = pow2_shift {
                    self.has_special = true;
                    if s >= valid_bits {
                        BpTable::zeros(self.cap_slots)
                    } else {
                        let Some(t) = self.bp_table(cx, val, valid_bits - s, out_shift + s)? else {
                            return Ok(None);
                        };
                        t
                    }
                } else {
                    // Recognize `base * (M1 << s)`, equal-mod-`2^(ew-tz)` rotation/shift-equivalent
                    // factors (`((rotl(v,r)^K)>>u s)*M == (rotl(v,r-s)^(K>>s))*M` when `tz(M)>=s`),
                    // and narrowed products (`extract<s,ew>(u)*trunc<ew>(M) == ((u>>u s)*M)&low(ew)`)
                    // relative to an already-registered `Mul` slot.
                    let full_e = low_u64(ew);
                    let scaled_peer =
                        [(node.a, node.b), (node.b, node.a)]
                            .into_iter()
                            .find_map(|(base, k)| {
                                let m2 = const_u64(cx, k)? & full_e;
                                if m2 == 0 {
                                    return None;
                                }
                                let (btz2, nm2) = mul_factor_norm(cx, base, m2, ew);
                                if nm2 == 0 {
                                    return None;
                                }
                                let tz2 = nm2.trailing_zeros();
                                let need2 = ew.saturating_sub(tz2 as u16);
                                self.vars.iter().flat_map(|sl| sl.members.iter()).find_map(
                                    |&(v, _)| match v {
                                        BpVar::Word(raw_w_id) => {
                                            let raw_wn = cx.node(raw_w_id);
                                            let w_id = if out_shift > 0
                                                && raw_wn.op == OpCode::Shl
                                                && const_u64(cx, raw_wn.b)
                                                    == Some(u64::from(out_shift))
                                            {
                                                raw_wn.a
                                            } else {
                                                raw_w_id
                                            };
                                            if w_id == e || cx.wid(w_id) < ew {
                                                return None;
                                            }
                                            let ww = cx.wid(w_id);
                                            let wn = cx.node(w_id);
                                            if wn.op != OpCode::Mul {
                                                return None;
                                            }
                                            for (wb, wk) in [(wn.a, wn.b), (wn.b, wn.a)] {
                                                let Some(raw_m1) = const_u64(cx, wk) else {
                                                    continue;
                                                };
                                                let (btz1, nm1_w) =
                                                    mul_factor_norm(cx, wb, raw_m1, ww);
                                                let m1_e = nm1_w & full_e;
                                                if m1_e == 0 {
                                                    continue;
                                                }
                                                let tz1 = m1_e.trailing_zeros();
                                                if tz2 < tz1 {
                                                    continue;
                                                }
                                                let s = (tz2 - tz1) as u16;
                                                if s >= ew || ((m1_e << s) & full_e) != nm2 {
                                                    continue;
                                                }
                                                if ww == ew && wb == base && btz1 == btz2 && s > 0 {
                                                    return Some((w_id, s));
                                                }
                                                if need2 > 0
                                                    && let Some(r_base) = rot_xor_mod_bits_shifted(
                                                        cx, base, btz2, ww, need2, 6,
                                                    )
                                                    && rot_xor_mod_bits_shifted(
                                                        cx, wb, btz1, ww, need2, 6,
                                                    ) == Some(r_base)
                                                {
                                                    return Some((w_id, s));
                                                }
                                            }
                                            None
                                        }
                                        _ => None,
                                    },
                                )
                            });
                    if let Some((w_id, s)) = scaled_peer {
                        self.has_special = true;
                        if s >= valid_bits {
                            BpTable::zeros(self.cap_slots)
                        } else {
                            let avail = valid_bits.min(ew).saturating_sub(s);
                            if avail == 0 {
                                BpTable::zeros(self.cap_slots)
                            } else if s == 0 && cx.wid(w_id) == ew {
                                let Some(mut t) = self.bp_leaf(cx, w_id, out_shift, vm)? else {
                                    return Ok(None);
                                };
                                if avail < valid_bits {
                                    let am = low_u64(avail) << out_shift;
                                    for slot in t.as_mut_slice() {
                                        *slot &= am;
                                    }
                                }
                                t
                            } else {
                                let Some(t) = self.bp_table(cx, w_id, avail, out_shift + s)?
                                else {
                                    return Ok(None);
                                };
                                t
                            }
                        }
                    } else {
                        let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                            return Ok(None);
                        };
                        t
                    }
                }
            }
            OpCode::Pext if self.expand_add && const_u64(cx, node.b).is_some() => {
                let mask = const_u64(cx, node.b).unwrap() & low_u64(ew);
                if mask == 0 {
                    self.has_special = true;
                    BpTable::zeros(self.cap_slots)
                } else if let Some((runs, nruns)) = mask_bit_runs(mask) {
                    let saved = self.save();
                    let expanded = (|| -> Result<Option<BpTable>, Error> {
                        let mut acc = BpTable::zeros(self.cap_slots);
                        let mut dst_lo = 0u16;
                        for &(src_lo, len) in &runs[..nruns] {
                            if dst_lo >= valid_bits {
                                break;
                            }
                            let eff_len = len.min(valid_bits - dst_lo);
                            let delta = src_lo - dst_lo;
                            let run_vm = low_u64(eff_len) << (out_shift + dst_lo);
                            let rt = if delta <= out_shift {
                                self.bp_table(cx, node.a, src_lo + eff_len, out_shift - delta)?
                            } else if let Some((shifted, _)) =
                                sliced_at_width(cx, node.a, delta, self.root_w)?
                            {
                                self.bp_table(cx, shifted, dst_lo + eff_len, out_shift)?
                            } else {
                                None
                            };
                            let Some(rt) = rt else {
                                return Ok(None);
                            };
                            for (dst, &src) in acc.as_mut_slice().iter_mut().zip(rt.as_slice()) {
                                *dst |= src & run_vm;
                            }
                            dst_lo += len;
                        }
                        Ok(Some(acc))
                    })()?;
                    if let Some(t) = expanded {
                        self.has_special = true;
                        t
                    } else {
                        self.undo(saved);
                        let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                            return Ok(None);
                        };
                        t
                    }
                } else {
                    let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                        return Ok(None);
                    };
                    t
                }
            }
            OpCode::Pdep if self.expand_add && const_u64(cx, node.b).is_some() => {
                let mask = const_u64(cx, node.b).unwrap() & low_u64(ew);
                if mask == 0 {
                    self.has_special = true;
                    BpTable::zeros(self.cap_slots)
                } else if let Some((runs, nruns)) = mask_bit_runs(mask) {
                    let saved = self.save();
                    let expanded = (|| -> Result<Option<BpTable>, Error> {
                        let mut acc = BpTable::zeros(self.cap_slots);
                        let mut src_lo = 0u16;
                        for &(dst_lo, len) in &runs[..nruns] {
                            if dst_lo >= valid_bits {
                                break;
                            }
                            let eff_len = len.min(valid_bits - dst_lo);
                            let delta = dst_lo - src_lo;
                            let run_vm = low_u64(eff_len) << (out_shift + dst_lo);
                            if out_shift.saturating_add(delta) < self.root_w {
                                let Some(rt) =
                                    self.bp_table(cx, node.a, src_lo + eff_len, out_shift + delta)?
                                else {
                                    return Ok(None);
                                };
                                for (dst, &src) in acc.as_mut_slice().iter_mut().zip(rt.as_slice())
                                {
                                    *dst |= src & run_vm;
                                }
                            }
                            src_lo += len;
                        }
                        Ok(Some(acc))
                    })()?;
                    if let Some(t) = expanded {
                        self.has_special = true;
                        t
                    } else {
                        self.undo(saved);
                        let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                            return Ok(None);
                        };
                        t
                    }
                } else {
                    let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                        return Ok(None);
                    };
                    t
                }
            }
            OpCode::Extract => {
                let off = node.b as u16;
                let aw = cx.wid(node.a);
                if aw == 0 || aw > 64 {
                    let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                        return Ok(None);
                    };
                    t
                } else if off == 0 {
                    let Some(t) = self.bp_table(cx, node.a, valid_bits, out_shift)? else {
                        return Ok(None);
                    };
                    t
                } else if self.expand_add && off == out_shift {
                    let avail = valid_bits.min(aw.saturating_sub(off));
                    if avail == 0 {
                        BpTable::zeros(self.cap_slots)
                    } else {
                        self.has_special = true;
                        let Some(mut t) = self.bp_table(cx, node.a, off + avail, 0)? else {
                            return Ok(None);
                        };
                        let keep = low_u64(avail) << out_shift;
                        for slot in t.as_mut_slice() {
                            *slot &= keep;
                        }
                        t
                    }
                } else if self.expand_add
                    && let Some(t) = self.try_match_rot_slot(
                        cx,
                        e,
                        valid_bits,
                        ew.min(aw.saturating_sub(off)),
                        out_shift,
                    )?
                {
                    t
                } else {
                    let (base, total_off, avail) =
                        unwrap_bit_slice(cx, node.a, off, aw.saturating_sub(off));
                    let avail = avail.min(valid_bits);
                    if avail == 0 {
                        BpTable::zeros(self.cap_slots)
                    } else if let Some((shifted, sh_non_zero)) =
                        sliced_at_width(cx, base, total_off, self.root_w)?
                    {
                        let eff_avail = avail.min(sh_non_zero);
                        let Some(mut t) = self.bp_leaf(cx, shifted, out_shift, vm)? else {
                            return Ok(None);
                        };
                        if eff_avail < valid_bits {
                            self.has_special = true;
                            let am = low_u64(eff_avail) << out_shift;
                            for slot in t.as_mut_slice() {
                                *slot &= am;
                            }
                        }
                        t
                    } else {
                        let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                            return Ok(None);
                        };
                        t
                    }
                }
            }
            OpCode::LShr if self.expand_add && const_u64(cx, node.b).is_some() => {
                let sh = const_u64(cx, node.b).unwrap_or(u64::MAX);
                if sh == u64::from(out_shift) && sh < u64::from(ew) {
                    let avail = valid_bits.min(ew.saturating_sub(out_shift));
                    if avail == 0 {
                        BpTable::zeros(self.cap_slots)
                    } else {
                        self.has_special = true;
                        let Some(mut t) = self.bp_table(cx, node.a, out_shift + avail, 0)? else {
                            return Ok(None);
                        };
                        let keep = low_u64(avail) << out_shift;
                        for slot in t.as_mut_slice() {
                            *slot &= keep;
                        }
                        t
                    }
                } else if sh < u64::from(ew) {
                    let Some(t) = self.bp_lshr_table(cx, e, node.a, ew, sh as u16, valid_bits, out_shift)? else {
                        return Ok(None);
                    };
                    t
                } else {
                    BpTable::zeros(self.cap_slots)
                }
            }
            OpCode::RotL | OpCode::RotR if self.expand_add && const_u64(cx, node.b).is_some() => {
                let r = (const_u64(cx, node.b).unwrap_or(0) % u64::from(ew)) as u16;
                let left_r = if node.op == OpCode::RotL {
                    r
                } else {
                    (ew - r) % ew
                };
                if ew == self.root_w && (left_r + out_shift).is_multiple_of(ew) {
                    self.has_special = true;
                    let Some(mut t) = self.bp_table(cx, node.a, out_shift + valid_bits, 0)? else {
                        return Ok(None);
                    };
                    for slot in t.as_mut_slice() {
                        *slot &= vm;
                    }
                    t
                } else if ew == self.root_w
                    && out_shift == 0
                    && self.base_shift > 0
                    && left_r == self.base_shift
                {
                    // Split `rotl(a, S)` into `(a << S)` on bits `S..W` and `(a >>u (W - S))` on
                    // bits `0..S` so high bits align with `tz >= S` terms shifted by `base_shift`.
                    let s = self.base_shift;
                    let lo_bits = valid_bits.min(s);
                    let Some(mut acc) =
                        self.bp_lshr_table(cx, u32::MAX, node.a, ew, ew - s, lo_bits, 0)?
                    else {
                        return Ok(None);
                    };
                    if valid_bits > s {
                        let Some(hi_t) = self.bp_table(cx, node.a, valid_bits - s, s)? else {
                            return Ok(None);
                        };
                        for (dst, &src) in acc.as_mut_slice().iter_mut().zip(hi_t.as_slice()) {
                            *dst = (*dst | src) & vm;
                        }
                    }
                    self.has_special = true;
                    acc
                } else if ew == self.root_w
                    && let Some(t) =
                        self.try_match_rot_slot(cx, e, valid_bits, ew, out_shift)?
                {
                    t
                } else {
                    let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                        return Ok(None);
                    };
                    t
                }
            }
            OpCode::Neg if self.expand_add => {
                // `-(x * (-1 << s)) == x << s` (exact modular identity for any `s < w`).
                if let Some((base, s)) = neg_shifted_of(cx, node.a, ew)
                    && cx.node(node.a).op == OpCode::Mul
                {
                    self.has_special = true;
                    if s >= valid_bits {
                        BpTable::zeros(self.cap_slots)
                    } else {
                        let Some(t) = self.bp_table(cx, base, valid_bits - s, out_shift + s)?
                        else {
                            return Ok(None);
                        };
                        t
                    }
                } else {
                    let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                        return Ok(None);
                    };
                    t
                }
            }
            OpCode::Add | OpCode::Sub if self.expand_add => {
                match self.bp_add_table(cx, e, valid_bits, out_shift)? {
                    Some(Some(t)) => t,
                    Some(None) => {
                        let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                            return Ok(None);
                        };
                        t
                    }
                    None => return Ok(None),
                }
            }
            _ => {
                let Some(t) = self.bp_leaf(cx, e, out_shift, vm)? else {
                    return Ok(None);
                };
                t
            }
        };
        self.remember((e, valid_bits, out_shift), &table);
        Ok(Some(table))
    }

    /// Evaluates carry-free `add`/`sub` inside `bp_table`:
    /// `Ok(Some(Some(t)))` = carry-free table; `Ok(Some(None))` = not carry-free (treat as leaf);
    /// `Ok(None)` = overflowed `max_vars`.
    fn bp_add_table(
        &mut self,
        cx: &mut Context,
        e: u32,
        valid_bits: u16,
        out_shift: u16,
    ) -> Result<Option<Option<BpTable>>, Error> {
        let node = cx.node(e);
        let ew = node.width;
        let low_m = low_u64(valid_bits);
        let vm = low_m << out_shift;
        // 1. `base + K`, `base - K`, or `K - base == (~base) + (K + 1)` with deterministic carries.
        // Also unify negated-multiplier peers `x * (-M) + K == (~(x * M)) + (K + 1)` when `x * M`
        // already exists in `self.vars` or the arena (so `x * (-M) - K` for `1 <= K <= 2^tz(M)`
        // collapses carry-free to `(~(x * M)) ^ (K - 1)`).
        let const_case = match node.op {
            OpCode::Add => match (const_u64(cx, node.a), const_u64(cx, node.b)) {
                (None, Some(k)) => Some((node.a, false, k)),
                (Some(k), None) => Some((node.b, false, k)),
                _ => None,
            },
            OpCode::Sub => match (const_u64(cx, node.a), const_u64(cx, node.b)) {
                (None, Some(k)) => Some((node.a, false, k.wrapping_neg())),
                (Some(k), None) => Some((node.b, true, k.wrapping_add(1))),
                _ => None,
            },
            _ => None,
        }
        .map(|(base, inv_base, k)| {
            let bn = cx.node(base);
            if bn.op == OpCode::Mul {
                let ew_m = low_u64(ew);
                for (x, mk) in [(bn.a, bn.b), (bn.b, bn.a)] {
                    if let Some(m2) = const_u64(cx, mk) {
                        let (btz2, nm2) = mul_factor_norm(cx, x, m2, ew);
                        let m1 = nm2.wrapping_neg() & ew_m;
                        if m1 == 0 || m1 == nm2 {
                            continue;
                        }
                        let need2 = ew.saturating_sub(nm2.trailing_zeros() as u16);
                        let peer = self
                            .vars
                            .iter()
                            .flat_map(|sl| sl.members.iter())
                            .find_map(|&(v, _)| match v {
                                BpVar::Word(raw_w_id) => {
                                    let raw_wn = cx.node(raw_w_id);
                                    let w_id = if out_shift > 0
                                        && raw_wn.op == OpCode::Shl
                                        && const_u64(cx, raw_wn.b) == Some(u64::from(out_shift))
                                    {
                                        raw_wn.a
                                    } else {
                                        raw_w_id
                                    };
                                    if cx.wid(w_id) < ew {
                                        return None;
                                    }
                                    let ww = cx.wid(w_id);
                                    let wn = cx.node(w_id);
                                    if wn.op != OpCode::Mul {
                                        return None;
                                    }
                                    for (wb, wk) in [(wn.a, wn.b), (wn.b, wn.a)] {
                                        let Some(raw_m1) = const_u64(cx, wk) else {
                                            continue;
                                        };
                                        let (btz1, nm1_w) = mul_factor_norm(cx, wb, raw_m1, ww);
                                        if (nm1_w & ew_m) != m1 {
                                            continue;
                                        }
                                        if (ww == ew && wb == x && btz1 == btz2)
                                            || (need2 > 0
                                                && rot_xor_mod_bits_shifted(
                                                    cx, x, btz2, ww, need2, 6,
                                                )
                                                .is_some_and(|rx| {
                                                    rot_xor_mod_bits_shifted(
                                                        cx, wb, btz1, ww, need2, 6,
                                                    ) == Some(rx)
                                                }))
                                        {
                                            return Some(w_id);
                                        }
                                    }
                                    None
                                }
                                _ => None,
                            })
                            .or_else(|| {
                                if btz2 != 0 {
                                    return None;
                                }
                                let mc = cx.mk_const_u64(ew, m1).ok()?;
                                cx.find(&Node::new(OpCode::Mul, ew, x, mc, 0))
                                    .or_else(|| cx.find(&Node::new(OpCode::Mul, ew, mc, x, 0)))
                            });
                        if let Some(w_id) = peer {
                            return if !inv_base {
                                (w_id, true, k.wrapping_add(1))
                            } else {
                                (w_id, false, k.wrapping_sub(1))
                            };
                        }
                    }
                }
            }
            (base, inv_base, k)
        });
        // Commute high-bit constant add through low-bit XOR mask:
        // `((x + K_hi) ^ M_lo) + K == (x ^ M_lo) + (K + K_hi)` whenever `M_lo < 2^tz(K_hi)`
        // (and `~((x + K_hi) ^ M_lo) + K == ~(x ^ M_lo) + (K - K_hi)`).
        let const_case = match const_case {
            Some((base, inv_base, k)) => {
                let bn = cx.node(base);
                let ew_m = low_u64(ew);
                let commuted = if bn.op == OpCode::Xor {
                    let (inner, m_lo) = match (const_u64(cx, bn.a), const_u64(cx, bn.b)) {
                        (None, Some(mv)) => (Some(bn.a), mv & ew_m),
                        (Some(mv), None) => (Some(bn.b), mv & ew_m),
                        _ => (None, 0),
                    };
                    if let Some(inner) = inner {
                        let inn = cx.node(inner);
                        let add_hi = match inn.op {
                            OpCode::Add => match (const_u64(cx, inn.a), const_u64(cx, inn.b)) {
                                (None, Some(kh)) => Some((inn.a, kh & ew_m)),
                                (Some(kh), None) => Some((inn.b, kh & ew_m)),
                                _ => None,
                            },
                            OpCode::Sub => const_u64(cx, inn.b)
                                .map(|kh| (inn.a, kh.wrapping_neg() & ew_m)),
                            _ => None,
                        };
                        if let Some((x, k_hi)) = add_hi
                            && k_hi != 0
                            && (m_lo & !low_u64(k_hi.trailing_zeros() as u16)) == 0
                        {
                            let mc = cx.mk_const_u64(ew, m_lo)?;
                            let new_base = cx.c_bin(BinOp::Xor, x, mc)?;
                            let new_k = if inv_base {
                                k.wrapping_sub(k_hi) & ew_m
                            } else {
                                k.wrapping_add(k_hi) & ew_m
                            };
                            Some((new_base, inv_base, new_k))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                Some(commuted.unwrap_or((base, inv_base, k)))
            }
            None => None,
        };
        // 0. Unify small narrow affine sums modulo `2^ew` with an already-registered strictly
        //    wider `BpVar::Word` BEFORE decomposing into `add_const_bitwise` / carry-walls (so
        //    even `valid_bits == 1` on `~trunc<32>(x52) + trunc<32>(x49) + 31` reuses `x49 - x52 + 30`
        //    instead of allocating a separate `~trunc<32>(x52) + trunc<32>(x49)` slot).
        //    A word already being unified is skipped: its operands may read `e` again
        //    (`zext<64>(e) - (x + 1 - zext<64>(e))`), and unifying with it there would never end.
        if ew < self.root_w
            && let Some(fp_e) = affine_mod_fingerprint(cx, e, ew)
            && let Some(w_id) =
                self.vars
                    .iter()
                    .flat_map(|sl| sl.members.iter())
                    .find_map(|&(bv, _)| match bv {
                        BpVar::Word(w_id)
                            if cx.wid(w_id) > ew
                                && matches!(cx.node(w_id).op, OpCode::Add | OpCode::Sub)
                                && !self.unifying.contains(&w_id) =>
                        {
                            (affine_mod_fingerprint(cx, w_id, ew) == Some(fp_e)).then_some(w_id)
                        }
                        _ => None,
                    })
        {
            self.has_special = true;
            let avail = valid_bits.min(ew);
            self.unifying.push(w_id);
            let t = self.bp_table(cx, w_id, avail, out_shift);
            self.unifying.pop();
            let Some(t) = t? else {
                return Ok(None);
            };
            return Ok(Some(Some(t)));
        }
        // Optionally refine `ka` for bitwise `base` via its exact truth table when structural
        // known-bits miss cancellations (e.g. `(a + 0xee<<48) ^ (a & 0xff00ffffffffffff)` has
        // all low 48 bits identically zero across every assignment).
        let mut refined_const_ka: Option<Kb> = None;
        if let Some((base, inv_base, k)) = const_case {
            let raw_ka = structural_kb(cx, base, 6);
            let mut ka = if inv_base {
                let ew_m = low_u64(ew);
                Kb {
                    zero: raw_ka.one & ew_m,
                    one: raw_ka.zero & ew_m,
                }
            } else {
                raw_ka
            };
            if let Some((keep, flip, set)) = add_const_bitwise(ka, k, valid_bits) {
                let Some(mut ta) = self.bp_table(cx, base, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                self.has_special = true;
                let (keep, flip, set) = (keep << out_shift, flip << out_shift, set << out_shift);
                for slot in ta.as_mut_slice() {
                    let s = if inv_base { (!*slot) & vm } else { *slot };
                    *slot = (((s & keep) ^ flip) | set) & vm;
                }
                return Ok(Some(Some(ta)));
            }
            if matches!(cx.node(base).op, OpCode::Xor | OpCode::And | OpCode::Or) {
                let saved = self.save();
                if let Some(mut ta) = self.bp_table(cx, base, valid_bits, out_shift)? {
                    let slots = 1usize << self.vars.len();
                    let sl = &ta.as_slice()[..slots];
                    let mut or_all = 0u64;
                    let mut and_all = vm;
                    for &v in sl {
                        or_all |= v;
                        and_all &= v;
                    }
                    let tb_zero = ((!or_all) & vm) >> out_shift;
                    let tb_one = (and_all & vm) >> out_shift;
                    let (eff_z, eff_o) = if inv_base {
                        (tb_one, tb_zero)
                    } else {
                        (tb_zero, tb_one)
                    };
                    let gained = (eff_z | eff_o) & !(ka.zero | ka.one) & low_m;
                    if gained != 0 {
                        ka.zero |= eff_z & low_m;
                        ka.one |= eff_o & low_m;
                        if let Some((keep, flip, set)) = add_const_bitwise(ka, k, valid_bits) {
                            self.has_special = true;
                            let (keep, flip, set) =
                                (keep << out_shift, flip << out_shift, set << out_shift);
                            for slot in ta.as_mut_slice() {
                                let s = if inv_base { (!*slot) & vm } else { *slot };
                                *slot = (((s & keep) ^ flip) | set) & vm;
                            }
                            return Ok(Some(Some(ta)));
                        }
                        refined_const_ka = Some(ka);
                    } else {
                        self.undo(saved);
                    }
                } else {
                    self.undo(saved);
                }
            }
        }
        // 2. `k - sum_i w_i == k & ~(or_i w_i)` when `w_i` are pairwise disjoint subsets of `k`.
        if let Some((k_m, neg_terms)) = bp_disjoint_neg_sum(cx, e, ew, valid_bits)? {
            let mut acc = BpTable::zeros(self.cap_slots);
            for w_term in neg_terms {
                let Some(tw) = self.bp_table(cx, w_term, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                for (dst, &src) in acc.as_mut_slice().iter_mut().zip(tw.as_slice()) {
                    *dst |= src;
                }
            }
            self.has_special = true;
            let ks = k_m << out_shift;
            for slot in acc.as_mut_slice() {
                *slot = (ks & !*slot) & vm;
            }
            return Ok(Some(Some(acc)));
        }
        // 2b. `a + (-(base << s))` or `a - y` (where `y` has `s` trailing zeros) when `a` has all
        // bits `s..valid_bits` known 1: `(a & low(s)) | ((~(base << s)) & hi_mask)` with zero carry.
        let neg_shift_case: Option<(u32, u32, u16)> = match node.op {
            OpCode::Add => neg_shifted_of(cx, node.b, ew)
                .map(|(base, s)| (node.a, base, s))
                .or_else(|| neg_shifted_of(cx, node.a, ew).map(|(base, s)| (node.b, base, s))),
            OpCode::Sub => Some((node.a, node.b, 0)),
            _ => None,
        };
        if let Some((a_id, base_id, peeled_shift)) = neg_shift_case {
            let s = if peeled_shift == 0 {
                (self.live_bits(cx, base_id, 6) & low_m).trailing_zeros() as u16
            } else {
                peeled_shift
            };
            if s < valid_bits {
                let hi_m = low_m & !low_u64(s);
                let ka = structural_kb(cx, a_id, 6);
                if hi_m != 0 && (ka.one & hi_m) == hi_m {
                    let lo_m = low_u64(s);
                    let ta = if s == 0 {
                        BpTable::zeros(self.cap_slots)
                    } else {
                        let Some(t) = self.bp_table(cx, a_id, s, out_shift)? else {
                            return Ok(None);
                        };
                        t
                    };
                    let Some(ty) = self.bp_table(
                        cx,
                        base_id,
                        valid_bits - peeled_shift,
                        out_shift + peeled_shift,
                    )?
                    else {
                        return Ok(None);
                    };
                    self.has_special = true;
                    let lo_vm = lo_m << out_shift;
                    let hi_vm = hi_m << out_shift;
                    let mut out = BpTable::zeros(self.cap_slots);
                    for ((o, &av), &yv) in out
                        .as_mut_slice()
                        .iter_mut()
                        .zip(ta.as_slice())
                        .zip(ty.as_slice())
                    {
                        *o = ((av & lo_vm) | ((!yv) & hi_vm)) & vm;
                    }
                    return Ok(Some(Some(out)));
                }
            }
        }
        // 3. Borrowless subset subtraction `a - b` (`b & ~a == 0` across all assignments).
        let sub_pair = match node.op {
            OpCode::Sub => Some((node.a, node.b)),
            OpCode::Add => negated_of(cx, node.b)
                .map(|rhs| (node.a, rhs))
                .or_else(|| negated_of(cx, node.a).map(|rhs| (node.b, rhs))),
            _ => None,
        };
        if let Some((lhs, rhs)) = sub_pair {
            let saved = self.save();
            let trial = (|| -> Result<Option<BpTable>, Error> {
                let Some(ta) = self.bp_table(cx, lhs, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                let Some(tb) = self.bp_table(cx, rhs, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                let slots = 1usize << self.vars.len();
                if (0..slots).all(|i| (tb.as_slice()[i] & !ta.as_slice()[i] & vm) == 0) {
                    let mut out = BpTable::zeros(self.cap_slots);
                    for ((o, &av), &bv) in out
                        .as_mut_slice()
                        .iter_mut()
                        .zip(ta.as_slice())
                        .zip(tb.as_slice())
                    {
                        *o = (av & !bv) & vm;
                    }
                    Ok(Some(out))
                } else {
                    Ok(None)
                }
            })()?;
            if let Some(out) = trial {
                self.has_special = true;
                return Ok(Some(Some(out)));
            }
            self.undo(saved);
        }
        // 4. Disjoint `add(a, b)` -> `a | b` (structural or truth-table disjointness across all
        //    assignments, e.g. `(a & b) + ~a` where `a` and `~a` share no 1-bits).
        if node.op == OpCode::Add {
            let la = self.live_bits(cx, node.a, 6);
            let lb = self.live_bits(cx, node.b, 6);
            if (la & lb & low_m) == 0 {
                let Some(mut ta) = self.bp_table(cx, node.a, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                let Some(tb) = self.bp_table(cx, node.b, valid_bits, out_shift)? else {
                    return Ok(None);
                };
                self.has_special = true;
                for (a, &b) in ta.as_mut_slice().iter_mut().zip(tb.as_slice()) {
                    *a = (*a | b) & vm;
                }
                return Ok(Some(Some(ta)));
            }
            if const_case.is_none() {
                let saved = self.save();
                let trial = (|| -> Result<Option<BpTable>, Error> {
                    let Some(mut ta) = self.bp_table(cx, node.a, valid_bits, out_shift)? else {
                        return Ok(None);
                    };
                    let Some(tb) = self.bp_table(cx, node.b, valid_bits, out_shift)? else {
                        return Ok(None);
                    };
                    let slots = 1usize << self.vars.len();
                    if (0..slots).all(|i| (ta.as_slice()[i] & tb.as_slice()[i] & vm) == 0) {
                        for (a, &b) in ta.as_mut_slice().iter_mut().zip(tb.as_slice()) {
                            *a = (*a | b) & vm;
                        }
                        Ok(Some(ta))
                    } else {
                        Ok(None)
                    }
                })()?;
                if let Some(out) = trial {
                    self.has_special = true;
                    return Ok(Some(Some(out)));
                }
                self.undo(saved);
            }
        }
        // 5. Carry-wall decomposition of `base + K` / `base - K` / `K - base`:
        //    every bit `i` with known carry-in `c_in[i]` is purely bitwise (`x[i] ^ k[i] ^ c_in[i]`
        //    or constant), even when it initiates a carry into `i + 1`; only bits `(lo+1)..hi`
        //    with unknown carry-in need a nonlinear slot.
        if let Some((base, inv_base, k)) = const_case
            && (k & low_m) != 0
        {
            let ka = if let Some(rka) = refined_const_ka {
                rka
            } else {
                let raw_ka = structural_kb(cx, base, 6);
                if inv_base {
                    let ew_m = low_u64(ew);
                    Kb {
                        zero: raw_ka.one & ew_m,
                        one: raw_ka.zero & ew_m,
                    }
                } else {
                    raw_ka
                }
            };
            let mut c_in = [0u8; 65];
            let mut const_mask = 0u64;
            let mut const_val = 0u64;
            let mut pass_mask = 0u64;
            let mut pass_flip = 0u64;
            let mut chunks: Vec<(u16, u16, u8, u8)> = Vec::new();
            let mut i = 0u16;
            while i < valid_bits {
                let x_min = u8::from((ka.one >> i) & 1 == 1);
                let x_max = u8::from((ka.zero >> i) & 1 == 0);
                let kb_bit = ((k >> i) & 1) as u8;
                let cm = u8::from(c_in[i as usize] == 1);
                let cx_max = u8::from(c_in[i as usize] != 0);
                let s_min = x_min + kb_bit + cm;
                let s_max = x_max + kb_bit + cx_max;
                let next_c = if s_max <= 1 {
                    0
                } else if s_min >= 2 {
                    1
                } else {
                    2
                };
                c_in[(i + 1) as usize] = next_c;
                if c_in[i as usize] != 2 && x_min == x_max {
                    const_mask |= 1u64 << i;
                    if ((x_min ^ kb_bit ^ c_in[i as usize]) & 1) != 0 {
                        const_val |= 1u64 << i;
                    }
                    i += 1;
                } else {
                    // `c_in[i]` is known (`0` or `1`) and `x_i` is unknown:
                    // output bit `i` itself is ALWAYS pure bitwise `x_i ^ (kb_bit ^ c_in[i])`!
                    pass_mask |= 1u64 << i;
                    if ((kb_bit ^ c_in[i as usize]) & 1) != 0 {
                        pass_flip |= 1u64 << i;
                    }
                    let lo = i;
                    let lo_cin = c_in[lo as usize];
                    i += 1;
                    if next_c == 2 && i < valid_bits {
                        while i < valid_bits && c_in[i as usize] == 2 {
                            let xm = u8::from((ka.one >> i) & 1 == 1);
                            let xx = u8::from((ka.zero >> i) & 1 == 0);
                            let kb_b = ((k >> i) & 1) as u8;
                            let smin = xm + kb_b;
                            let smax = xx + kb_b + 1;
                            c_in[(i + 1) as usize] = if smax <= 1 {
                                0
                            } else if smin >= 2 {
                                1
                            } else {
                                2
                            };
                            i += 1;
                        }
                        chunks.push((lo, i, lo_cin, c_in[i as usize]));
                    }
                }
            }
            let mut acc = BpTable::splat((const_val & const_mask) << out_shift, self.cap_slots);
            if pass_mask != 0 {
                let pass_hi = (64 - pass_mask.leading_zeros()) as u16;
                let Some(tb) = self.bp_table(cx, base, pass_hi, out_shift)? else {
                    return Ok(None);
                };
                let pass_vm = pass_mask << out_shift;
                let flip_vm = pass_flip << out_shift;
                for (dst, &src) in acc.as_mut_slice().iter_mut().zip(tb.as_slice()) {
                    let v = if inv_base {
                        ((!src) ^ flip_vm) & pass_vm
                    } else {
                        (src ^ flip_vm) & pass_vm
                    };
                    *dst |= v;
                }
            }
            if !chunks.is_empty() {
                let word_for_e = if ew == self.root_w && out_shift == 0 {
                    e
                } else if out_shift == 0 {
                    cast_to_width(cx, e, self.root_w)?
                } else {
                    let c = cast_to_width(cx, e, self.root_w)?;
                    let sh = cx.mk_const_u64(self.root_w, u64::from(out_shift))?;
                    cx.c_bin(BinOp::Shl, c, sh)?
                };
                for (lo, hi, lo_cin, hi_cout) in chunks {
                    let chunk_m = low_u64(hi) & !low_u64(lo);
                    // Only bits `(lo + 1)..hi` have unknown carry-in; bit `lo` is already in `acc`.
                    let out_m = low_u64(hi) & !low_u64(lo + 1);
                    let out_vm = out_m << out_shift;
                    let k_chunk = k & chunk_m;
                    // Subcase A: peel low-bit noise on upper chunk (`lo > 0, lo_cin == 0`) and
                    // canonicalize via `sum_form` (handles both `(~(%4 ^ %6)) + K` and `K2 - (%4 ^ %6)`).
                    if lo > 0
                        && lo_cin == 0
                        && let Some((pb, pinv)) = peel_high_mask(cx, base, chunk_m, 6)
                    {
                        let ew_m = low_u64(ew);
                        let (st, sa, sb) = sum_form(cx, pb, ew, 6);
                        let eff_inv = pinv ^ inv_base;
                        let (sa, sb) = if eff_inv {
                            (
                                sa.wrapping_neg() & ew_m,
                                sb.wrapping_neg().wrapping_sub(1) & ew_m,
                            )
                        } else {
                            (sa, sb)
                        };
                        let sb = sb.wrapping_add(k_chunk) & ew_m;
                        let canon_opt = match st {
                            Some((var_b, 0, xk)) if sa == 1 => {
                                let x_part = if xk == 0 {
                                    var_b
                                } else {
                                    let xc = cx.mk_const_u64(ew, xk)?;
                                    cx.c_bin(BinOp::Xor, var_b, xc)?
                                };
                                let node_c = if sb == 0 {
                                    x_part
                                } else {
                                    let sc = cx.mk_const_u64(ew, sb)?;
                                    cx.c_bin(BinOp::Add, x_part, sc)?
                                };
                                Some((node_c, false))
                            }
                            Some((var_b, 0, xk)) if sa == ew_m => {
                                let x_part = if xk == 0 {
                                    var_b
                                } else {
                                    let xc = cx.mk_const_u64(ew, xk)?;
                                    cx.c_bin(BinOp::Xor, var_b, xc)?
                                };
                                let comp_b = sb.wrapping_neg().wrapping_sub(1) & ew_m;
                                let node_c = if comp_b == 0 {
                                    x_part
                                } else {
                                    let sc = cx.mk_const_u64(ew, comp_b)?;
                                    cx.c_bin(BinOp::Add, x_part, sc)?
                                };
                                Some((node_c, true))
                            }
                            _ => None,
                        };
                        if let Some((canon_id, canon_inv)) = canon_opt
                            && canon_id != e
                        {
                            let Some(tc) = self.bp_table(cx, canon_id, hi, out_shift)? else {
                                return Ok(None);
                            };
                            for (dst, &src) in acc.as_mut_slice().iter_mut().zip(tc.as_slice()) {
                                let v = if canon_inv {
                                    (!src) & out_vm
                                } else {
                                    src & out_vm
                                };
                                *dst |= v;
                            }
                            self.has_special = true;
                            continue;
                        }
                    }
                    // Subcase B: canonicalize chunk `[lo..hi)` as
                    // `((pbase & bm_chunk) ^ px_var) + k_eff` (absorbing constant XOR bits outside
                    // `bm_chunk`, `inv_base`, and `lo_cin` into `k_eff`), and reuse any existing
                    // direct or bitwise-complement `AddChunk` on `(pbase, lo)`.
                    let (pbase, bm_chunk, raw_px) = peel_masked_base_on(cx, base, chunk_m);
                    let eff_px = if inv_base { raw_px ^ chunk_m } else { raw_px };
                    let px_var = eff_px & bm_chunk;
                    let const_xor_bits = eff_px & !bm_chunk;
                    let cin_add = if lo_cin == 1 { 1u64 << lo } else { 0 };
                    let k_sum =
                        u128::from(k_chunk) + u128::from(const_xor_bits) + u128::from(cin_add);
                    let k_eff = k_sum as u64 & chunk_m;
                    // The constants' own carry out of bit `hi`, which `k_eff` drops: of the
                    // carry `hi_cout` counts, this much is not `x + k_eff`'s.
                    let k_out = (k_sum >> hi) as u8;
                    let below_top = low_u64(hi - 1) & !low_u64(lo);
                    let hit_opt = self.add_chunks.iter().find_map(|c| {
                        if c.out_shift != out_shift || c.lo != lo || c.hi < hi {
                            return None;
                        }
                        // Re-peel `c.base` on the narrower `chunk_m` so a wider chunk whose
                        // `select` arms agree on `chunk_m` matches a constant-XORed peer here.
                        let (c_base, c_bm, c_px, c_k) = if c.hi == hi {
                            (c.base, c.base_mask, c.pre_xor, c.k_eff)
                        } else {
                            let (cb, cbm, cpx_raw) =
                                peel_masked_base_on(cx, c.base, chunk_m & c.base_mask);
                            let eff = cpx_raw ^ (c.pre_xor & chunk_m);
                            let cpx = eff & cbm;
                            let cconst = eff & !cbm;
                            let ck = (c.k_eff & chunk_m).wrapping_add(cconst) & chunk_m;
                            (cb, cbm, cpx, ck)
                        };
                        if (c_bm & below_top) != (bm_chunk & below_top)
                            || !bases_equiv_on_mask(cx, c_base, pbase, chunk_m)
                        {
                            return None;
                        }
                        // Direct match on `[lo..hi-1)`.
                        if (c_px & below_top) == (px_var & below_top)
                            && (c_k & below_top) == (k_eff & below_top)
                        {
                            return Some((c.slot, c_bm, c_px, c_k, false));
                        }
                        // Complement match on `[lo..hi-1)` when `bm_chunk` covers all of
                        // `below_top`: `(u + k1) + ((~u) + k2) == (1<<hi) - (1<<lo)` iff
                        // `px1 ^ px2 == below_top` and `(k1 + k2) & below_top == 0` with
                        // `(k1 & below_top) + (k2 & below_top) == 1 << (hi - 1)`.
                        if (bm_chunk & below_top) == below_top
                            && ((c_px ^ px_var) & below_top) == below_top
                        {
                            let ks = (c_k & below_top).wrapping_add(k_eff & below_top);
                            if ks == (1u64 << (hi - 1)) {
                                return Some((c.slot, c_bm, c_px, c_k, true));
                            }
                        }
                        None
                    });
                    if let Some((hit_slot, hit_bm, hit_px, hit_k, is_comp)) = hit_opt {
                        let mut t = BpTable::var_table(hit_slot, out_vm, self.cap_slots);
                        if is_comp {
                            for dst in t.as_mut_slice() {
                                *dst = (!*dst) & out_vm;
                            }
                        }
                        let top_bit = 1u64 << (hi - 1);
                        if ((hit_bm ^ bm_chunk) & top_bit) != 0 {
                            let Some(tb) = self.bp_table(cx, pbase, hi, out_shift)? else {
                                return Ok(None);
                            };
                            let top_vm = top_bit << out_shift;
                            for (dst, &src) in t.as_mut_slice().iter_mut().zip(tb.as_slice()) {
                                *dst ^= src & top_vm;
                            }
                        }
                        // At `top_bit`, `is_comp`'s negation flips `carry_hit` -> `~carry_hit == carry_cur`
                        // without changing the XOR parity of `base_term ^ pre_xor ^ k_eff`, so only the
                        // parity delta between `hit` and `cur` remains.
                        let flip_top = ((hit_px ^ hit_k ^ px_var ^ k_eff) & top_bit) != 0;
                        if flip_top {
                            let top_vm = top_bit << out_shift;
                            for dst in t.as_mut_slice() {
                                *dst ^= top_vm;
                            }
                        }
                        for (dst, &src) in acc.as_mut_slice().iter_mut().zip(t.as_slice()) {
                            *dst |= src & out_vm;
                        }
                        self.has_special = true;
                        continue;
                    }
                    // Subcase B2: prefix match when `base` has high-bit noise `Xor(a, high_noise)`
                    // (e.g. `(%0 ^ (%0 << 62)) + 0x8027<<48` vs `(~%0) + 0x7fd9<<48` agreeing on
                    // bits `48..61` while diverging only on `62..63`): reuse the existing chunk on
                    // `(lo+1)..split` and only allocate `word_for_e` on `split..hi`.
                    let mut prefix_split: Option<u16> = None;
                    let bn_base = cx.node(pbase);
                    if lo_cin == 0 && bn_base.op == OpCode::Xor {
                        let cand_split = [bn_base.a, bn_base.b]
                            .into_iter()
                            .filter_map(|ch| {
                                let tz = structural_live_bits(cx, ch, 4).trailing_zeros() as u16;
                                (tz >= lo + 3 && tz < hi).then_some(tz)
                            })
                            .min();
                        if let Some(split) = cand_split {
                            let sub_m = low_u64(split) & !low_u64(lo);
                            let sub_below = low_u64(split - 1) & !low_u64(lo);
                            let (p2, bm2, px2_raw) = peel_masked_base_on(cx, base, sub_m);
                            let px2_eff = if inv_base {
                                (!px2_raw) & sub_m
                            } else {
                                px2_raw
                            };
                            let px2_var = px2_eff & bm2;
                            let px2_const = px2_eff & !bm2;
                            let k2_eff = (k & sub_m).wrapping_add(px2_const) & sub_m;
                            let sub_hit = self.add_chunks.iter().find_map(|c| {
                                if c.out_shift != out_shift || c.lo != lo || c.hi < split {
                                    return None;
                                }
                                let (cb, cbm, cpx_raw) =
                                    peel_masked_base_on(cx, c.base, sub_m & c.base_mask);
                                let eff = cpx_raw ^ (c.pre_xor & sub_m);
                                let cpx = eff & cbm;
                                let cconst = eff & !cbm;
                                let ck = (c.k_eff & sub_m).wrapping_add(cconst) & sub_m;
                                if (cbm & sub_below) != (bm2 & sub_below)
                                    || !bases_equiv_on_mask(cx, cb, p2, sub_m)
                                {
                                    return None;
                                }
                                if (cpx & sub_below) == (px2_var & sub_below)
                                    && (ck & sub_below) == (k2_eff & sub_below)
                                {
                                    return Some((c.slot, cbm, cpx, ck, false));
                                }
                                if (bm2 & sub_below) == sub_below
                                    && ((cpx ^ px2_var) & sub_below) == sub_below
                                    && (ck & sub_below).wrapping_add(k2_eff & sub_below)
                                        == (1u64 << (split - 1))
                                {
                                    return Some((c.slot, cbm, cpx, ck, true));
                                }
                                None
                            });
                            if let Some((hit_slot, hit_bm, hit_px, hit_k, is_comp)) = sub_hit {
                                let sub_out_vm = (low_u64(split) & !low_u64(lo + 1)) << out_shift;
                                let mut t =
                                    BpTable::var_table(hit_slot, sub_out_vm, self.cap_slots);
                                if is_comp {
                                    for dst in t.as_mut_slice() {
                                        *dst = (!*dst) & sub_out_vm;
                                    }
                                }
                                let top_bit = 1u64 << (split - 1);
                                if ((hit_bm ^ bm2) & top_bit) != 0 {
                                    let Some(tb) = self.bp_table(cx, p2, split, out_shift)? else {
                                        return Ok(None);
                                    };
                                    let top_vm = top_bit << out_shift;
                                    for (dst, &src) in t.as_mut_slice().iter_mut().zip(tb.as_slice())
                                    {
                                        *dst ^= src & top_vm;
                                    }
                                }
                                if ((hit_px ^ hit_k ^ px2_var ^ k2_eff) & top_bit) != 0 {
                                    let top_vm = top_bit << out_shift;
                                    for dst in t.as_mut_slice() {
                                        *dst ^= top_vm;
                                    }
                                }
                                for (dst, &src) in acc.as_mut_slice().iter_mut().zip(t.as_slice()) {
                                    *dst |= src & sub_out_vm;
                                }
                                self.has_special = true;
                                prefix_split = Some(split);
                            }
                        }
                    }
                    if let Some(split) = prefix_split {
                        let tail_vm = (low_u64(hi) & !low_u64(split)) << out_shift;
                        if tail_vm != 0 {
                            let Some((t, _)) = self.bp_var_masked(
                                cx,
                                BpVar::Word(word_for_e),
                                tail_vm,
                                Some(tail_vm),
                            ) else {
                                return Ok(None);
                            };
                            for (dst, &src) in acc.as_mut_slice().iter_mut().zip(t.as_slice()) {
                                *dst |= src & tail_vm;
                            }
                        }
                        continue;
                    }
                    // Subcase C: register bits `(lo+1)..hi` of `e` in a bit-masked `BpSlot`
                    // (matching equal/complement `sum_form` peers) and record an `AddChunk`.
                    // When `hi_cout == 2` (truncated only by `valid_bits`, not a carry wall),
                    // extend the carry-wall scan to the full `root_valid_bits` width so `claim_vm`
                    // and the recorded `AddChunk` cover the entire carry chain.
                    let (rec_hi, rec_hi_cout, rec_base, rec_bm, rec_px, rec_k, claim_vm) =
                        if hi_cout == 2 {
                            let max_hi = ew.min(self.root_valid_bits.saturating_sub(out_shift));
                            let mut ext_hi = hi;
                            let mut ext_cout = hi_cout;
                            while ext_hi < max_hi && ext_cout == 2 {
                                let xm = u8::from((ka.one >> ext_hi) & 1 == 1);
                                let xx = u8::from((ka.zero >> ext_hi) & 1 == 0);
                                let kb_b = ((k >> ext_hi) & 1) as u8;
                                let smin = xm + kb_b;
                                let smax = xx + kb_b + 1;
                                ext_cout = if smax <= 1 {
                                    0
                                } else if smin >= 2 {
                                    1
                                } else {
                                    2
                                };
                                ext_hi += 1;
                            }
                            let full_cm = low_u64(ext_hi) & !low_u64(lo);
                            let (fb, fbm, fraw_px) = peel_masked_base_on(cx, base, full_cm);
                            let feff_px = if inv_base { fraw_px ^ full_cm } else { fraw_px };
                            let fpx = feff_px & fbm;
                            let fconst_xor = feff_px & !fbm;
                            let fk_chunk = k & full_cm;
                            let fk_sum =
                                u128::from(fk_chunk) + u128::from(fconst_xor) + u128::from(cin_add);
                            let fk_eff = fk_sum as u64 & full_cm;
                            let cvm = (low_u64(ext_hi) & !low_u64(lo + 1)) << out_shift;
                            let fk_out = (fk_sum >> ext_hi) as u8;
                            (
                                ext_hi,
                                own_carry(ext_cout, fk_out),
                                fb,
                                fbm,
                                fpx,
                                fk_eff,
                                cvm,
                            )
                        } else {
                            (
                                hi,
                                own_carry(hi_cout, k_out),
                                pbase,
                                bm_chunk,
                                px_var,
                                k_eff,
                                out_vm,
                            )
                        };
                    let Some((t, slot_opt)) =
                        self.bp_var_masked(cx, BpVar::Word(word_for_e), out_vm, Some(claim_vm))
                    else {
                        return Ok(None);
                    };
                    // The elimination reads the slot's bits under `claim_vm` as the chunk's: not
                    // where another word packed into the slot holds some of them (a slot found
                    // already holding the word was not claimed up to `rec_hi` for it). The bits
                    // no word holds yet are given to the chunk's, so none is packed there later.
                    let held = slot_opt.and_then(|slot| {
                        let same = |w: u32| {
                            w == word_for_e
                                || matches!(
                                    sum_form_relation(cx, word_for_e, w, self.root_w, claim_vm),
                                    Some(SumRel::Equal(m)) if m & claim_vm == claim_vm
                                )
                        };
                        let mut own = None;
                        for (mi, &(v, live)) in self.vars[slot].members.iter().enumerate() {
                            match v {
                                BpVar::Word(w) if same(w) => {
                                    if own.is_none() || w == word_for_e {
                                        own = Some(mi);
                                    }
                                }
                                _ if live & claim_vm != 0 => return None,
                                _ => {}
                            }
                        }
                        own.map(|mi| (slot, mi))
                    });
                    if let Some((slot, mi)) = held {
                        let sl = &mut self.vars[slot];
                        let free = claim_vm & !sl.used;
                        sl.members[mi].1 |= free;
                        sl.used |= free;
                    }
                    if let Some((slot, _)) = held {
                        self.add_chunks.push(AddChunk {
                            base: rec_base,
                            lo,
                            hi: rec_hi,
                            out_shift,
                            hi_cout: rec_hi_cout,
                            base_mask: rec_bm,
                            pre_xor: rec_px,
                            k_eff: rec_k,
                            slot,
                        });
                    }
                    for (dst, &src) in acc.as_mut_slice().iter_mut().zip(t.as_slice()) {
                        *dst |= src & out_vm;
                    }
                }
            }
            self.has_special = true;
            return Ok(Some(Some(acc)));
        }
        Ok(Some(None))
    }

    /// Tries to align `e` (whose low `avail` bits are defined and upper bits are structurally zero)
    /// with an existing full-width `RotL`/`RotR` (or shifted `Shl(RotL, sh)`) word at rotation
    /// `(r_e + out_shift) % W`.
    /// Evaluates `other & km_v` at `out_shift` (`km_v != 0`), pushing high-mask `tz_k > 0`
    /// through `And` chains so `(... & extract<off, w>(src)) & (hi_mask << tz_k)` shifts the
    /// extract up to `off + tz_k` and unifies with `extract<off + tz_k, ..>(src) << tz_k`.
    fn bp_and_const(
        &mut self,
        cx: &mut Context,
        other: u32,
        km_v: u64,
        out_shift: u16,
    ) -> Result<Option<BpTable>, Error> {
        if km_v == 0 {
            return Ok(Some(BpTable::zeros(self.cap_slots)));
        }
        let km_s = km_v << out_shift;
        let eff_bits = (64 - km_v.leading_zeros()) as u16;
        let tz_k = km_v.trailing_zeros() as u16;
        if self.base_shift > 0
            && (km_s & low_u64(self.base_shift)) == 0
            && let Some(t) = self.try_match_rot_slot_masked(
                cx,
                other,
                eff_bits,
                cx.wid(other),
                out_shift,
                km_s,
            )?
        {
            return Ok(Some(t));
        }
        if tz_k > 0 {
            let on = cx.node(other);
            if on.op == OpCode::And {
                if let Some(ka) = const_u64(cx, on.a) {
                    return self.bp_and_const(cx, on.b, km_v & ka, out_shift);
                }
                if let Some(kb) = const_u64(cx, on.b) {
                    return self.bp_and_const(cx, on.a, km_v & kb, out_shift);
                }
                // Only distribute `km_v` into `And(a, b)` when an `Extract` sits inside the chain
                // (avoids unnecessary traversal on normal masked `And` trees).
                let has_ext = |id: u32| {
                    (cx.meta[id as usize].ops & crate::engine::dispatch::bit(OpCode::Extract)) != 0
                };
                if has_ext(on.a) || has_ext(on.b) {
                    let Some(mut ta) = self.bp_and_const(cx, on.a, km_v, out_shift)? else {
                        return Ok(None);
                    };
                    let Some(tb) = self.bp_and_const(cx, on.b, km_v, out_shift)? else {
                        return Ok(None);
                    };
                    for (a, &b) in ta.as_mut_slice().iter_mut().zip(tb.as_slice()) {
                        *a = (*a & b) & km_s;
                    }
                    return Ok(Some(ta));
                }
            }
            if on.op == OpCode::Extract
                && let aw = cx.wid(on.a)
                && aw > 0
                && aw <= 64
                && let Some(new_off) = (on.b as u16).checked_add(tz_k)
                && new_off < aw
            {
                let new_out_shift = out_shift + tz_k;
                let new_avail = (eff_bits - tz_k).min(aw - new_off);
                let (base, total_off, avail) = unwrap_bit_slice(cx, on.a, new_off, aw - new_off);
                let avail = avail.min(new_avail);
                if avail == 0 {
                    return Ok(Some(BpTable::zeros(self.cap_slots)));
                }
                if self.expand_add && new_off == new_out_shift {
                    self.has_special = true;
                    let Some(mut t) = self.bp_table(cx, on.a, new_off + avail, 0)? else {
                        return Ok(None);
                    };
                    for slot in t.as_mut_slice() {
                        *slot &= km_s;
                    }
                    return Ok(Some(t));
                }
                if let Some((shifted, sh_non_zero)) =
                    sliced_at_width(cx, base, total_off, self.root_w)?
                {
                    // Only shift `extract<off, w>(src) & km_v` into `shifted << new_out_shift`
                    // when that exact shifted word already exists in the arena (visit-order
                    // independent, without inventing duplicate shifted slots for masks on
                    // unshifted extracts).
                    let has_peer = if new_out_shift == 0 {
                        self.vars
                            .iter()
                            .flat_map(|sl| sl.members.iter())
                            .any(|&(bv, _)| bv == BpVar::Word(shifted))
                    } else {
                        let sc = cx.mk_const_u64(self.root_w, u64::from(new_out_shift))?;
                        cx.find(&Node::new(OpCode::Shl, self.root_w, shifted, sc, 0))
                            .is_some()
                    };
                    if has_peer {
                        self.has_special = true;
                        let eff_avail = avail.min(sh_non_zero);
                        let keep = (low_u64(eff_avail) << new_out_shift) & km_s;
                        let Some(mut t) = self.bp_leaf(cx, shifted, new_out_shift, keep)? else {
                            return Ok(None);
                        };
                        for slot in t.as_mut_slice() {
                            *slot &= keep;
                        }
                        return Ok(Some(t));
                    }
                }
            }
        }
        let Some(mut t) = self.bp_table(cx, other, eff_bits, out_shift)? else {
            return Ok(None);
        };
        for slot in t.as_mut_slice() {
            *slot &= km_s;
        }
        Ok(Some(t))
    }

    fn try_match_rot_slot(
        &mut self,
        cx: &mut Context,
        e: u32,
        valid_bits: u16,
        avail: u16,
        out_shift: u16,
    ) -> Result<Option<BpTable>, Error> {
        let eff = valid_bits.min(avail);
        if eff == 0 {
            return Ok(Some(BpTable::zeros(self.cap_slots)));
        }
        let eff_vm = low_u64(eff) << out_shift;
        self.try_match_rot_slot_masked(cx, e, valid_bits, avail, out_shift, eff_vm)
    }

    fn try_match_rot_slot_masked(
        &mut self,
        cx: &mut Context,
        e: u32,
        valid_bits: u16,
        avail: u16,
        out_shift: u16,
        eff_vm: u64,
    ) -> Result<Option<BpTable>, Error> {
        let eff = valid_bits.min(avail);
        if eff == 0 || eff_vm == 0 {
            return Ok(Some(BpTable::zeros(self.cap_slots)));
        }
        let Some((v, r_e, k_e)) = rot_xor_mod_bits(cx, e, self.root_w, eff, 6) else {
            return Ok(None);
        };
        let want_r = (r_e + out_shift) % self.root_w;
        // 1. Check already-registered full-width words (including `Shl(rotl(v, r), sh)` when
        //    all requested bits in `eff_vm` lie at `>= sh`).
        let mut peer: Option<(u32, u64)> = self
            .vars
            .iter()
            .flat_map(|sl| sl.members.iter())
            .find_map(|&(bv, _)| match bv {
                BpVar::Word(w_id) if w_id != e && cx.wid(w_id) == self.root_w => {
                    let wn = cx.node(w_id);
                    if wn.op == OpCode::Shl
                        && let Some(sh) = const_u64(cx, wn.b)
                        && sh > 0
                        && sh < u64::from(self.root_w)
                        && (eff_vm & low_u64(sh as u16)) == 0
                    {
                        let sh = sh as u16;
                        let (vw, rw, kw) =
                            rot_xor_mod_bits(cx, wn.a, self.root_w, self.root_w, 4)?;
                        return (vw == v && (rw + sh) % self.root_w == want_r)
                            .then_some((w_id, kw << sh));
                    }
                    let (vw, rw, kw) =
                        rot_xor_mod_bits(cx, w_id, self.root_w, self.root_w, 4)?;
                    (vw == v && rw == want_r).then_some((w_id, kw))
                }
                _ => None,
            });
        // 2. If not registered yet and we are either non-Rot or shifted (`out_shift > 0`) at
        //    `base_shift == 0`, check whether the arena already contains `rotl(v, want_r)` /
        //    `rotr(v, W - want_r)` (or `v` when `want_r == 0`).
        let e_is_rot = matches!(cx.node(e).op, OpCode::RotL | OpCode::RotR);
        if peer.is_none() && self.base_shift == 0 && (!e_is_rot || out_shift > 0) {
            if want_r == 0 && v != e && cx.wid(v) == self.root_w {
                peer = Some((v, 0));
            } else if want_r > 0 {
                let rc = cx.mk_const_u64(self.root_w, u64::from(want_r))?;
                if let Some(rot_id) =
                    cx.find(&Node::new(OpCode::RotL, self.root_w, v, rc, 0))
                    && rot_id != e
                {
                    peer = Some((rot_id, 0));
                } else {
                    let rr = cx.mk_const_u64(self.root_w, u64::from(self.root_w - want_r))?;
                    if let Some(rot_id) =
                        cx.find(&Node::new(OpCode::RotR, self.root_w, v, rr, 0))
                        && rot_id != e
                    {
                        peer = Some((rot_id, 0));
                    }
                }
            }
        }
        let Some((w_id, k_w)) = peer else {
            return Ok(None);
        };
        // Allocate/reuse `w_id` directly as a word slot (non-recursive, so mutual rotation peers
        // can never ping-pong).
        let Some(mut tw) = self.bp_var(cx, BpVar::Word(w_id), eff_vm) else {
            return Ok(None);
        };
        self.has_special = true;
        let xor_diff = ((k_w & eff_vm) ^ (k_e << out_shift)) & eff_vm;
        for slot in tw.as_mut_slice() {
            *slot = ((*slot & eff_vm) ^ xor_diff) & eff_vm;
        }
        Ok(Some(tw))
    }

    /// Evaluates `a >>u sh` (at width `ew`, `0 < sh < ew`, `sh != out_shift`), aligning with
    /// rotation slots, distributing `LShr` across bitwise-const wrappers (`~`, `^ K`, `& K`, `| K`),
    /// and unifying `Mul` operands equivalent modulo `2^(ew - tz(M))`.
    #[allow(clippy::too_many_arguments)]
    fn bp_lshr_table(
        &mut self,
        cx: &mut Context,
        orig_e: u32,
        a: u32,
        ew: u16,
        sh: u16,
        valid_bits: u16,
        out_shift: u16,
    ) -> Result<Option<BpTable>, Error> {
        let avail = ew.saturating_sub(sh);
        let eff = valid_bits.min(avail);
        if eff == 0 {
            return Ok(Some(BpTable::zeros(self.cap_slots)));
        }
        let eff_vm = low_u64(eff) << out_shift;
        if orig_e != u32::MAX
            && let Some(t) = self.try_match_rot_slot(cx, orig_e, valid_bits, avail, out_shift)?
        {
            return Ok(Some(t));
        }
        let an = cx.node(a);
        match an.op {
            OpCode::Not => {
                let Some(mut t) =
                    self.bp_lshr_table(cx, u32::MAX, an.a, ew, sh, eff, out_shift)?
                else {
                    return Ok(None);
                };
                self.has_special = true;
                for slot in t.as_mut_slice() {
                    *slot = (!*slot) & eff_vm;
                }
                return Ok(Some(t));
            }
            OpCode::Xor | OpCode::And | OpCode::Or
                if const_u64(cx, an.a).is_some() || const_u64(cx, an.b).is_some() =>
            {
                let (other, k) = match (const_u64(cx, an.a), const_u64(cx, an.b)) {
                    (None, Some(k)) => (an.a, k),
                    (Some(k), None) => (an.b, k),
                    _ => unreachable!(),
                };
                let Some(mut t) =
                    self.bp_lshr_table(cx, u32::MAX, other, ew, sh, eff, out_shift)?
                else {
                    return Ok(None);
                };
                self.has_special = true;
                let ks = ((k >> sh) << out_shift) & eff_vm;
                match an.op {
                    OpCode::Xor => {
                        for slot in t.as_mut_slice() {
                            *slot = (*slot ^ ks) & eff_vm;
                        }
                    }
                    OpCode::And => {
                        for slot in t.as_mut_slice() {
                            *slot = (*slot & ks) & eff_vm;
                        }
                    }
                    OpCode::Or => {
                        for slot in t.as_mut_slice() {
                            *slot = (*slot | ks) & eff_vm;
                        }
                    }
                    _ => unreachable!(),
                }
                return Ok(Some(t));
            }
            _ => {}
        }
        // Unify `(f * M) >>u sh` with an already-registered `(f2 * M) >>u sh` or `(f2 * M)`
        // when `f` and `f2` agree on bits `0..(ew - tz(M))`.
        let canon_base = if an.op == OpCode::Mul {
            let full_e = low_u64(ew);
            [(an.a, an.b), (an.b, an.a)]
                .into_iter()
                .find_map(|(f, mk)| {
                    let m2 = const_u64(cx, mk)? & full_e;
                    if m2 == 0 {
                        return None;
                    }
                    let tz2 = m2.trailing_zeros();
                    let need2 = ew.saturating_sub(tz2 as u16);
                    let r_f = rot_xor_mod_bits(cx, f, ew, need2, 6)?;
                    self.vars.iter().flat_map(|sl| sl.members.iter()).find_map(
                        |&(bv, _)| match bv {
                            BpVar::Word(w_id) => {
                                let wn = cx.node(w_id);
                                let cand_mul = if wn.op == OpCode::LShr
                                    && const_u64(cx, wn.b) == Some(u64::from(sh))
                                    && cx.wid(wn.a) == ew
                                {
                                    wn.a
                                } else if wn.op == OpCode::Mul && cx.wid(w_id) == ew {
                                    w_id
                                } else {
                                    return None;
                                };
                                if cand_mul == a {
                                    return None;
                                }
                                let mn = cx.node(cand_mul);
                                if mn.op != OpCode::Mul {
                                    return None;
                                }
                                for (wb, wk) in [(mn.a, mn.b), (mn.b, mn.a)] {
                                    if const_u64(cx, wk).map(|v| v & full_e) == Some(m2)
                                        && rot_xor_mod_bits(cx, wb, ew, need2, 6) == Some(r_f)
                                    {
                                        return Some(cand_mul);
                                    }
                                }
                                None
                            }
                            _ => None,
                        },
                    )
                })
                .unwrap_or(a)
        } else {
            a
        };
        let (base, total_off, sl_avail) = if canon_base != a {
            self.has_special = true;
            (canon_base, sh, avail)
        } else {
            unwrap_bit_slice(cx, a, sh, avail)
        };
        let sl_avail = sl_avail.min(valid_bits);
        if sl_avail == 0 {
            return Ok(Some(BpTable::zeros(self.cap_slots)));
        }
        let vm = low_u64(valid_bits) << out_shift;
        if let Some((shifted, sh_non_zero)) =
            sliced_at_width(cx, base, total_off, self.root_w)?
        {
            let eff_avail = sl_avail.min(sh_non_zero);
            let Some(mut t) = self.bp_leaf(cx, shifted, out_shift, vm)? else {
                return Ok(None);
            };
            if eff_avail < valid_bits {
                self.has_special = true;
                let am = low_u64(eff_avail) << out_shift;
                for slot in t.as_mut_slice() {
                    *slot &= am;
                }
            }
            Ok(Some(t))
        } else if orig_e != u32::MAX {
            self.bp_leaf(cx, orig_e, out_shift, vm)
        } else {
            Ok(None)
        }
    }
}

fn bp_disjoint_neg_sum(
    cx: &mut Context,
    e: u32,
    ew: u16,
    valid_bits: u16,
) -> Result<Option<(u64, Vec<u32>)>, Error> {
    let vm = low_u64(valid_bits);
    let Some((sorted, k)) = collect_linear_terms(cx, e, ew, 4) else {
        return Ok(None);
    };
    let k_m = k & vm;
    if k_m == 0 || sorted.is_empty() || sorted.len() > 4 {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(sorted.len());
    let mut used = 0u64;
    for (t, c) in sorted {
        let c = c & vm;
        let w_term = if c == vm {
            t
        } else {
            let tz = c.trailing_zeros() as u16;
            if tz == 0 || tz >= valid_bits || (c >> tz) != low_u64(valid_bits - tz) {
                return Ok(None);
            }
            let sc = cx.mk_const_u64(ew, 1u64 << tz)?;
            cx.c_bin(BinOp::Mul, t, sc)?
        };
        let live = structural_live_bits(cx, w_term, 6) & vm;
        if (used & live) != 0 || (live & !k_m) != 0 {
            return Ok(None);
        }
        used |= live;
        out.push(w_term);
    }
    Ok(Some((k_m, out)))
}

fn slot_word_for_mask(
    cx: &mut Context,
    w: u16,
    slot: &BpSlot,
    active_bits: u64,
) -> Result<Option<u32>, Error> {
    let mut hits: Vec<(BpVar, u64)> = Vec::new();
    for &(var, live) in &slot.members {
        if (live & active_bits) != 0 {
            hits.push((var, live));
        }
    }
    if hits.is_empty() {
        return Ok(None);
    }
    if hits.len() == 1 {
        return match hits[0].0 {
            BpVar::Word(we) => Ok(Some(we)),
            BpVar::Cond(c) => cx.c_sext(c, w).map(Some),
        };
    }
    let mut acc: Option<u32> = None;
    for (var, live) in hits {
        let BpVar::Word(we) = var else {
            return Ok(None);
        };
        let spill = structural_live_bits(cx, we, 6) & active_bits & !live;
        let part = if spill == 0 {
            we
        } else {
            let mk = cx.mk_const_u64(w, live & active_bits)?;
            cx.c_bin(BinOp::And, we, mk)?
        };
        acc = Some(match acc {
            None => part,
            Some(prev) => cx.c_bin(BinOp::Or, prev, part)?,
        });
    }
    Ok(acc)
}

/// Builds a Boolean function of 0..=2 variables from its 4-bit truth table.
fn build_bool_fn2(cx: &mut Context, w: u16, vars: &[u32], tt: u8) -> Result<Option<u32>, Error> {
    let m = low_u64(w);
    match vars.len() {
        0 => Ok(Some(cx.mk_const_u64(w, if tt & 1 != 0 { m } else { 0 })?)),
        1 => {
            let x = vars[0];
            Ok(Some(match tt & 0b11 {
                0b00 => cx.mk_const_u64(w, 0)?,
                0b01 => cx.c_un(UnOp::Not, x)?,
                0b10 => x,
                0b11 => cx.mk_const_u64(w, m)?,
                _ => unreachable!(),
            }))
        }
        2 => {
            let (x, y) = (vars[0], vars[1]);
            let e = match tt & 0b1111 {
                0b0000 => cx.mk_const_u64(w, 0)?,
                0b1111 => cx.mk_const_u64(w, m)?,
                0b1010 => x,
                0b1100 => y,
                0b0101 => cx.c_un(UnOp::Not, x)?,
                0b0011 => cx.c_un(UnOp::Not, y)?,
                0b1000 => cx.c_bin(BinOp::And, x, y)?,
                0b1110 => cx.c_bin(BinOp::Or, x, y)?,
                0b0110 => cx.c_bin(BinOp::Xor, x, y)?,
                0b0010 => {
                    let ny = cx.c_un(UnOp::Not, y)?;
                    cx.c_bin(BinOp::And, x, ny)?
                }
                0b0100 => {
                    let nx = cx.c_un(UnOp::Not, x)?;
                    cx.c_bin(BinOp::And, nx, y)?
                }
                0b0001 => {
                    let o = cx.c_bin(BinOp::Or, x, y)?;
                    cx.c_un(UnOp::Not, o)?
                }
                0b0111 => {
                    let a = cx.c_bin(BinOp::And, x, y)?;
                    cx.c_un(UnOp::Not, a)?
                }
                0b1001 => {
                    let xr = cx.c_bin(BinOp::Xor, x, y)?;
                    cx.c_un(UnOp::Not, xr)?
                }
                0b1011 => {
                    let ny = cx.c_un(UnOp::Not, y)?;
                    cx.c_bin(BinOp::Or, x, ny)?
                }
                0b1101 => {
                    let nx = cx.c_un(UnOp::Not, x)?;
                    cx.c_bin(BinOp::Or, nx, y)?
                }
                _ => unreachable!(),
            };
            Ok(Some(e))
        }
        _ => Ok(None),
    }
}

/// Builds a simple Boolean function of 3..=8 variables (constant, single cube, De Morgan OR/NAND,
/// or affine parity XOR/~XOR) from its `[u64; 4]` truth table.
fn build_bool_wide(
    cx: &mut Context,
    w: u16,
    vars: &[u32],
    tt: [u64; 4],
) -> Result<Option<u32>, Error> {
    let n = vars.len();
    let slots = 1usize << n;
    let get = |a: usize| ((tt[a >> 6] >> (a & 63)) & 1) != 0;
    let ones: usize = (0..slots).filter(|&a| get(a)).count();
    if ones == 0 {
        return Ok(Some(cx.mk_const_u64(w, 0)?));
    }
    if ones == slots {
        return Ok(Some(cx.mk_const_u64(w, low_u64(w))?));
    }
    // Single cube (`ones == 1`) or De Morgan complement (`ones == slots - 1`).
    let single_cube = |want: bool| -> Option<usize> {
        let mut hit = None;
        for a in 0..slots {
            if get(a) == want {
                if hit.is_some() {
                    return None;
                }
                hit = Some(a);
            }
        }
        hit
    };
    if let Some(a) = single_cube(true) {
        let mut acc: Option<u32> = None;
        for (j, &v) in vars.iter().enumerate() {
            let lit = if (a >> j) & 1 != 0 {
                v
            } else {
                cx.c_un(UnOp::Not, v)?
            };
            acc = Some(match acc {
                None => lit,
                Some(p) => cx.c_bin(BinOp::And, p, lit)?,
            });
        }
        return Ok(acc);
    }
    if let Some(a) = single_cube(false) {
        let mut acc: Option<u32> = None;
        for (j, &v) in vars.iter().enumerate() {
            let lit = if (a >> j) & 1 == 0 {
                v
            } else {
                cx.c_un(UnOp::Not, v)?
            };
            acc = Some(match acc {
                None => lit,
                Some(p) => cx.c_bin(BinOp::Or, p, lit)?,
            });
        }
        return Ok(acc);
    }
    // Affine parity (`XOR` / `~XOR`).
    let base = get(0);
    let mut par_mask = 0usize;
    for j in 0..n {
        if get(1 << j) != base {
            par_mask |= 1 << j;
        }
    }
    if (0..slots).all(|a| get(a) == (base ^ (((a & par_mask).count_ones() & 1) == 1))) {
        let mut acc: Option<u32> = None;
        for (j, &v) in vars.iter().enumerate() {
            if (par_mask >> j) & 1 == 0 {
                continue;
            }
            acc = Some(match acc {
                None => v,
                Some(p) => cx.c_bin(BinOp::Xor, p, v)?,
            });
        }
        let mut out = acc.unwrap_or(cx.mk_const_u64(w, 0)?);
        if base {
            out = cx.c_un(UnOp::Not, out)?;
        }
        return Ok(Some(out));
    }
    // 3-variable factored Boolean form `lit(v_i) op fn2(v_j, v_k)` for `op ∈ {And, Or, Xor}`
    // (covers e.g. `a | (b ^ c)`, `~a & (b ^ c)`, `a ^ (b & c)`).
    if n == 3 {
        let t8 = tt[0] as u8;
        let eval3 = |x0: usize, x1: usize, x2: usize| ((t8 >> (x0 | (x1 << 1) | (x2 << 2))) & 1) != 0;
        for pivot in 0..3 {
            let others: [usize; 2] = match pivot {
                0 => [1, 2],
                1 => [0, 2],
                _ => [0, 1],
            };
            let mut sub0 = 0u8;
            let mut sub1 = 0u8;
            for o in 0..4usize {
                let mut a0 = 0usize;
                let mut a1 = 1usize << pivot;
                if (o & 1) != 0 {
                    a0 |= 1 << others[0];
                    a1 |= 1 << others[0];
                }
                if (o & 2) != 0 {
                    a0 |= 1 << others[1];
                    a1 |= 1 << others[1];
                }
                if eval3(a0 & 1, (a0 >> 1) & 1, (a0 >> 2) & 1) {
                    sub0 |= 1 << o;
                }
                if eval3(a1 & 1, (a1 >> 1) & 1, (a1 >> 2) & 1) {
                    sub1 |= 1 << o;
                }
            }
            let pair = [vars[others[0]], vars[others[1]]];
            let v = vars[pivot];
            // `v | f(others)` -> `sub1 == 0xf`
            if sub1 == 0b1111
                && let Some(rhs) = build_bool_fn2(cx, w, &pair, sub0)?
            {
                return Ok(Some(cx.c_bin(BinOp::Or, v, rhs)?));
            }
            // `~v | f(others)` -> `sub0 == 0xf`
            if sub0 == 0b1111
                && let Some(rhs) = build_bool_fn2(cx, w, &pair, sub1)?
            {
                let nv = cx.c_un(UnOp::Not, v)?;
                return Ok(Some(cx.c_bin(BinOp::Or, nv, rhs)?));
            }
            // `v & f(others)` -> `sub0 == 0`
            if sub0 == 0
                && let Some(rhs) = build_bool_fn2(cx, w, &pair, sub1)?
            {
                return Ok(Some(cx.c_bin(BinOp::And, v, rhs)?));
            }
            // `~v & f(others)` -> `sub1 == 0`
            if sub1 == 0
                && let Some(rhs) = build_bool_fn2(cx, w, &pair, sub0)?
            {
                let nv = cx.c_un(UnOp::Not, v)?;
                return Ok(Some(cx.c_bin(BinOp::And, nv, rhs)?));
            }
            // `v ^ f(others)` -> `sub1 == (!sub0 & 0xf)`
            if sub1 == ((!sub0) & 0b1111)
                && let Some(rhs) = build_bool_fn2(cx, w, &pair, sub0)?
            {
                return Ok(Some(cx.c_bin(BinOp::Xor, v, rhs)?));
            }
        }
    }
    Ok(None)
}

fn build_bp_bitwise_union(
    cx: &mut Context,
    w: u16,
    m: u64,
    vars: &[BpSlot],
    by_tt: &BTreeMap<[u64; 4], u64>,
) -> Result<Option<u32>, Error> {
    let slots = 1usize << vars.len();
    let mut pieces: Vec<u32> = Vec::with_capacity(by_tt.len());
    for (&tt, &bit_mask) in by_tt {
        let get = |a: usize| ((tt[a >> 6] >> (a & 63)) & 1) != 0;
        let mut active_pairs: Vec<(usize, u32)> = Vec::new();
        for (j, slot) in vars.iter().enumerate() {
            let step = 1usize << j;
            let depends = (0..slots)
                .filter(|a| (a & step) == 0)
                .any(|a| get(a) != get(a | step));
            if depends {
                let Some(v) = slot_word_for_mask(cx, w, slot, bit_mask)? else {
                    return Ok(None);
                };
                active_pairs.push((j, v));
            }
        }
        active_pairs.sort_by(|&(_, a), &(_, b)| cx.order(a, b));
        let active_vars: Vec<u32> = active_pairs.iter().map(|&(_, v)| v).collect();
        let sub_slots = 1usize << active_vars.len();
        let mut sub_tt = [0u64; 4];
        for sa in 0..sub_slots {
            let mut full_a = 0usize;
            for (k, &(j, _)) in active_pairs.iter().enumerate() {
                if (sa >> k) & 1 != 0 {
                    full_a |= 1usize << j;
                }
            }
            if get(full_a) {
                sub_tt[sa >> 6] |= 1u64 << (sa & 63);
            }
        }
        let Some(expr) = (if active_vars.len() <= 2 {
            build_bool_fn2(cx, w, &active_vars, sub_tt[0] as u8)?
        } else {
            build_bool_wide(cx, w, &active_vars, sub_tt)?
        }) else {
            return Ok(None);
        };
        let piece = if bit_mask == m {
            expr
        } else {
            let bm = cx.mk_const_u64(w, bit_mask)?;
            cx.c_bin(BinOp::And, expr, bm)?
        };
        pieces.push(piece);
    }
    pieces.sort_by(|&a, &b| cx.order(a, b));
    let mut acc: Option<u32> = None;
    for piece in pieces {
        acc = Some(match acc {
            None => piece,
            Some(prev) => cx.c_bin(BinOp::Or, prev, piece)?,
        });
    }
    Ok(acc)
}

#[allow(clippy::too_many_arguments)]
fn bp_rebuild_scaled_bitwise(
    cx: &mut Context,
    w: u16,
    bits: u16,
    old_size: usize,
    vars: &[BpSlot],
    groups: &[Vec<(u64, u64)>],
    k_in: u64,
    max_terms: usize,
) -> Result<Option<u32>, Error> {
    let m = low_u64(bits);
    if !vars
        .iter()
        .all(|sl| sl.members.iter().all(|(v, _)| matches!(v, BpVar::Word(_))))
    {
        return Ok(None);
    }
    let Some(scale) = groups[1..]
        .iter()
        .flat_map(|g| g.iter())
        .min_by_key(|&&(_, pos)| pos.trailing_zeros())
        .map(|&(g, _)| g)
    else {
        return Ok(None);
    };
    if scale == 1 || scale == m {
        return Ok(None);
    }
    let neg_scale = scale.wrapping_neg() & m;
    let matches_scaled = |g: u64, pos: u64, target: u64| -> bool {
        let at = pos.trailing_zeros() as u16;
        at < bits && ((g << at) & m) == ((target << at) & m)
    };
    if !groups[1..]
        .iter()
        .flat_map(|g| g.iter())
        .all(|&(g, pos)| matches_scaled(g, pos, scale) || matches_scaled(g, pos, neg_scale))
    {
        return Ok(None);
    }
    let slots = 1usize << vars.len();
    let mut best: Option<(usize, u32)> = None;
    let mut vals = vec![0i32; slots];
    for s_try in [scale, neg_scale] {
        let mut by_tt: BTreeMap<[u64; 4], u64> = BTreeMap::new();
        let mut ok = true;
        for at in 0..bits {
            vals.fill(0);
            for (s, of) in groups.iter().enumerate().skip(1) {
                for &(g, pos) in of {
                    if (pos >> at) & 1 == 0 {
                        continue;
                    }
                    let delta = if matches_scaled(g, pos, s_try) { 1 } else { -1 };
                    for (a, slot) in vals.iter_mut().enumerate() {
                        if (a & s) == s {
                            *slot += delta;
                        }
                    }
                }
            }
            let lo = *vals.iter().min().unwrap_or(&0);
            let hi = *vals.iter().max().unwrap_or(&0);
            if lo == 0 && hi == 0 {
                continue;
            }
            if lo == 0 && hi == 1 {
                let mut tt = [0u64; 4];
                for (a, &v) in vals.iter().enumerate() {
                    if v == 1 {
                        tt[a >> 6] |= 1u64 << (a & 63);
                    }
                }
                *by_tt.entry(tt).or_default() |= 1u64 << at;
            } else {
                ok = false;
                break;
            }
        }
        if !ok || by_tt.is_empty() || by_tt.len() > max_terms {
            continue;
        }
        let Some(w_expr) = build_bp_bitwise_union(cx, w, m, vars, &by_tt)? else {
            continue;
        };
        let sc = cx.mk_const_u64(w, s_try)?;
        let prod = cx.c_bin(BinOp::Mul, sc, w_expr)?;
        let acc = if k_in == 0 {
            prod
        } else {
            let kc = cx.mk_const_u64(w, k_in)?;
            cx.c_bin(BinOp::Add, kc, prod)?
        };
        let sz = dag_size_u32(cx, acc, old_size);
        if sz < old_size && best.is_none_or(|(bsz, _)| sz < bsz) {
            best = Some((sz, acc));
        }
    }
    Ok(best.map(|(_, e)| e))
}

#[allow(clippy::too_many_arguments)]
fn bp_rebuild(
    cx: &mut Context,
    w: u16,
    bits: u16,
    old: u32,
    old_size: usize,
    vars: &[BpSlot],
    groups: &mut [Vec<(u64, u64)>],
    mut k: u64,
    expand_add: bool,
) -> Result<Option<u32>, Error> {
    let root_m = low_u64(w);
    let m = low_u64(bits);
    let top = 1u64 << (bits - 1);
    let mut terms: Vec<(u32, u64, u64, u64)> = Vec::new();
    for (s, of) in groups.iter_mut().enumerate().skip(1) {
        if of.is_empty() {
            continue;
        }
        of.reverse();
        while let Some((g, positions)) = of.pop() {
            let negated = g.wrapping_neg() & m;
            let pair = of
                .iter()
                .position(|(h, _)| *h == negated)
                .map(|p| of.remove(p).1);
            let (coeff, kept, flipped) = match pair {
                Some(other) if g & top != 0 => {
                    k = k.wrapping_sub(negated.wrapping_mul(positions)) & m;
                    (negated, other, positions)
                }
                Some(other) => {
                    k = k.wrapping_sub(g.wrapping_mul(other)) & m;
                    (g, positions, other)
                }
                None if g == m && (k & positions) == positions => {
                    k &= !positions;
                    (1, 0, positions)
                }
                None => (g, positions, 0),
            };
            let active_bits = kept | flipped;
            let mut conj_words: Vec<u32> = Vec::new();
            for (i, sl) in vars.iter().enumerate() {
                if (s >> i) & 1 == 0 {
                    continue;
                }
                let Some(we) = slot_word_for_mask(cx, w, sl, active_bits)? else {
                    return Ok(None);
                };
                conj_words.push(we);
            }
            if conj_words.is_empty() {
                return Ok(None);
            }
            conj_words.sort_by(|&a, &b| cx.order(a, b));
            let mut conj = conj_words[0];
            for &we in &conj_words[1..] {
                conj = cx.c_bin(BinOp::And, conj, we)?;
            }
            terms.push((conj, coeff, kept, flipped));
        }
    }
    if k == top
        && terms.len() == 1
        && let Some((_, _, kept, flipped)) = terms.iter_mut().find(|(_, g, kept, flipped)| {
            (g & 1) == 1 && ((*kept | *flipped) & top) != 0 && (*flipped | *kept) != top
        })
    {
        *kept ^= top;
        *flipped ^= top;
        k ^= top;
    }
    // Pure bitwise path: pairwise-disjoint unit-coefficient terms (disjoint from `k`).
    let mut disjoint_used = k;
    let all_disjoint_unit = !terms.is_empty()
        && terms.iter().all(|&(_, g, kept, flipped)| {
            let mask_bits = kept | flipped;
            let ok = g == 1 && (disjoint_used & mask_bits) == 0;
            disjoint_used |= mask_bits;
            ok
        });
    if all_disjoint_unit {
        let acc = if let &[(conj, 1, 0, flipped)] = terms.as_slice()
            && flipped != 0
            && k != 0
        {
            let c = cx.mk_const_u64(w, flipped)?;
            let masked = cx.c_bin(BinOp::And, conj, c)?;
            let kc = cx.mk_const_u64(w, k | flipped)?;
            cx.c_bin(BinOp::Xor, masked, kc)?
        } else {
            let mut pieces: Vec<u32> = Vec::with_capacity(terms.len() + 1);
            for &(conj, _, kept, flipped) in &terms {
                let value = if flipped == 0 {
                    conj
                } else {
                    let c = cx.mk_const_u64(w, flipped)?;
                    cx.c_bin(BinOp::Xor, conj, c)?
                };
                let mask_bits = kept | flipped;
                let value = if mask_bits == m
                    || (terms.len() == 1 && flipped == 0 && (mask_bits | k) == m)
                {
                    value
                } else {
                    let c = cx.mk_const_u64(w, mask_bits)?;
                    cx.c_bin(BinOp::And, value, c)?
                };
                pieces.push(value);
            }
            pieces.sort_by(|&a, &b| cx.order(a, b));
            let mut acc: Option<u32> = None;
            for piece in pieces {
                acc = Some(match acc {
                    None => piece,
                    Some(prev) => cx.c_bin(BinOp::Or, prev, piece)?,
                });
            }
            if k != 0 {
                let kc = cx.mk_const_u64(w, k)?;
                acc = Some(match acc {
                    None => kc,
                    Some(prev) => cx.c_bin(BinOp::Or, prev, kc)?,
                });
            }
            let Some(a) = acc else {
                return Ok(None);
            };
            a
        };
        return Ok((dag_size_u32(cx, acc, old_size) < old_size).then_some(acc));
    }
    let n_terms = terms.len();
    let strict_expand = expand_add
        && (vars.iter().any(|sl| sl.members.len() > 1)
            || n_terms > 2
            || terms.iter().any(|&(_, g, _, _)| g != 1 && g != m));
    if strict_expand && n_terms > 16 {
        return Ok(None);
    }
    let mut addends: Vec<u32> = Vec::with_capacity(n_terms);
    for (conj, g, kept, flipped) in terms {
        let value = if flipped == 0 {
            conj
        } else {
            let c = cx.mk_const_u64(w, flipped)?;
            cx.c_bin(BinOp::Xor, conj, c)?
        };
        let value = if (kept | flipped) == m {
            value
        } else {
            let c = cx.mk_const_u64(w, kept | flipped)?;
            cx.c_bin(BinOp::And, value, c)?
        };
        let g_emit = if g == m { root_m } else { g };
        let neg_g_emit = g_emit.wrapping_neg() & root_m;
        let term = if g_emit == 1 {
            value
        } else if g_emit.is_power_of_two() {
            let sh = cx.mk_const_u64(w, u64::from(g_emit.trailing_zeros()))?;
            cx.c_bin(BinOp::Shl, value, sh)?
        } else if neg_g_emit.is_power_of_two() && neg_g_emit > 1 {
            let sh = cx.mk_const_u64(w, u64::from(neg_g_emit.trailing_zeros()))?;
            let shifted = cx.c_bin(BinOp::Shl, value, sh)?;
            cx.c_un(UnOp::Neg, shifted)?
        } else {
            let c = cx.mk_const_u64(w, g_emit)?;
            cx.c_bin(BinOp::Mul, value, c)?
        };
        addends.push(term);
    }
    addends.sort_by(|&a, &b| cx.order(a, b));
    let mut acc: Option<u32> = None;
    for term in addends {
        acc = Some(match acc {
            None => term,
            Some(prev) => cx.c_bin(BinOp::Add, prev, term)?,
        });
    }
    let acc = match acc {
        None => cx.mk_const_u64(w, k)?,
        Some(prev) if k == 0 => prev,
        Some(prev) => {
            let kc = cx.mk_const_u64(w, k)?;
            cx.c_bin(BinOp::Add, prev, kc)?
        }
    };
    let old_kb = structural_kb(cx, old, 6);
    let acc_kb = structural_kb(cx, acc, 6);
    if (old_kb.known(w) & !acc_kb.known(w) & m) != 0 {
        return Ok(None);
    }
    let new_sz = dag_size_u32(cx, acc, old_size);
    let ok = if strict_expand && n_terms > 8 {
        new_sz.saturating_mul(2) <= old_size
    } else if strict_expand {
        new_sz + 2 < old_size
    } else {
        new_sz < old_size
    };
    Ok(ok.then_some(acc))
}

fn is_carry_free_add_node(cx: &Context, id: u32) -> bool {
    let n = cx.node(id);
    let w = n.width;
    if w == 0 || w > 64 {
        return false;
    }
    match n.op {
        OpCode::Add => {
            if let Some(k) = const_u64(cx, n.b) {
                add_const_bitwise(structural_kb(cx, n.a, 4), k, w).is_some()
            } else if let Some(k) = const_u64(cx, n.a) {
                add_const_bitwise(structural_kb(cx, n.b, 4), k, w).is_some()
            } else {
                (structural_live_bits(cx, n.a, 4) & structural_live_bits(cx, n.b, 4) & low_u64(w))
                    == 0
            }
        }
        OpCode::Sub => const_u64(cx, n.b).is_some_and(|k| {
            add_const_bitwise(structural_kb(cx, n.a, 4), k.wrapping_neg(), w).is_some()
        }),
        _ => false,
    }
}

fn frontier_expandable(cx: &Context, id: u32, include_select: bool) -> bool {
    let n = cx.node(id);
    match n.op {
        OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not | OpCode::Zext | OpCode::Concat => {
            true
        }
        OpCode::Extract => n.b == 0 && cx.wid(n.a) <= 64,
        OpCode::Select => include_select && cx.wid(n.a) == 1,
        OpCode::Add | OpCode::Sub if include_select => is_carry_free_add_node(cx, id),
        _ => false,
    }
}

fn frontier_delta(
    cx: &Context,
    u: u32,
    frontier: &BTreeSet<u32>,
    conds: &BTreeSet<u32>,
    include_select: bool,
) -> isize {
    let mut delta = -1isize;
    let mut added: Vec<u32> = Vec::new();
    let n = cx.node(u);
    if include_select && n.op == OpCode::Select {
        let (c, yes, no) = unwrap_not_cond(cx, n.a, n.b, n.c);
        if !conds.contains(&c) {
            delta += 1;
        }
        for a in [yes, no] {
            if !cx.is_const(a) && !frontier.contains(&a) && !added.contains(&a) {
                added.push(a);
                delta += 1;
            }
        }
        return delta;
    }
    for a in n.children() {
        if !cx.is_const(a) && !frontier.contains(&a) && !added.contains(&a) {
            added.push(a);
            delta += 1;
        }
    }
    delta
}

/// Finds a compact shared-subexpression cut of `roots` by repeatedly expanding the highest-ID
/// expandable node (reverse topological order in `Context`).
fn find_frontier(
    cx: &Context,
    roots: &[u32],
    max_vars: usize,
    include_select: bool,
) -> Option<IdSet<u32>> {
    let mut frontier: BTreeSet<u32> = BTreeSet::new();
    let mut conds: BTreeSet<u32> = BTreeSet::new();
    for &r in roots {
        if !cx.is_const(r) {
            frontier.insert(r);
        }
    }
    let ceiling = frontier.len().max(max_vars) + FRONTIER_SLACK;
    let mut best: Option<(BTreeSet<u32>, usize)> = None;
    let mut expanded_any = false;
    for _ in 0..FRONTIER_STEPS {
        let cur_vars = frontier.len() + conds.len();
        if expanded_any
            && cur_vars <= max_vars
            && best.as_ref().is_none_or(|(_, bv)| cur_vars <= *bv)
        {
            best = Some((frontier.clone(), cur_vars));
        }
        if cur_vars > ceiling {
            break;
        }
        let next = frontier
            .iter()
            .copied()
            .filter(|&e| frontier_expandable(cx, e, include_select))
            .min_by_key(|&e| {
                let d = frontier_delta(cx, e, &frontier, &conds, include_select);
                (d.max(0), core::cmp::Reverse(e))
            });
        let Some(u) = next else {
            break;
        };
        frontier.remove(&u);
        expanded_any = true;
        let n = cx.node(u);
        if include_select && n.op == OpCode::Select {
            let (c, yes, no) = unwrap_not_cond(cx, n.a, n.b, n.c);
            conds.insert(c);
            for a in [yes, no] {
                if !cx.is_const(a) {
                    frontier.insert(a);
                }
            }
        } else {
            for a in n.children() {
                if !cx.is_const(a) {
                    frontier.insert(a);
                }
            }
        }
    }
    let cur_vars = frontier.len() + conds.len();
    if expanded_any && cur_vars <= max_vars && best.as_ref().is_none_or(|(_, bv)| cur_vars <= *bv) {
        best = Some((frontier, cur_vars));
    }
    best.map(|(f, _)| f.into_iter().collect())
}

/// Returns an exact shift `sh` (`0 < sh <= tz`) that aligns a right-shifted/rotated/extracted
/// term `t` back to its underlying word when scaled by a multiplier with `tz` trailing zeros.
fn is_const_or_const_select(cx: &Context, id: u32) -> bool {
    if cx.is_const(id) {
        return true;
    }
    let n = cx.node(id);
    n.op == OpCode::Select && cx.wid(n.a) == 1 && cx.is_const(n.b) && cx.is_const(n.c)
}

fn term_align_shift(cx: &Context, id: u32, tz: u16, root_w: u16) -> Option<u16> {
    let n = cx.node(id);
    match n.op {
        OpCode::And | OpCode::Or | OpCode::Xor => {
            if is_const_or_const_select(cx, n.b) {
                term_align_shift(cx, n.a, tz, root_w)
            } else if is_const_or_const_select(cx, n.a) {
                term_align_shift(cx, n.b, tz, root_w)
            } else {
                None
            }
        }
        OpCode::Not | OpCode::Zext => term_align_shift(cx, n.a, tz, root_w),
        OpCode::LShr => {
            let sh = const_u64(cx, n.b)?;
            (sh > 0 && sh <= u64::from(tz) && sh < u64::from(root_w)).then_some(sh as u16)
        }
        OpCode::Extract => {
            let off = n.b as u16;
            (off > 0 && off <= tz && off < root_w).then_some(off)
        }
        OpCode::RotL | OpCode::RotR if n.width == root_w => {
            let r = (const_u64(cx, n.b)? % u64::from(root_w)) as u16;
            let need = if n.op == OpCode::RotL {
                (root_w - r) % root_w
            } else {
                r
            };
            (need > 0 && need <= tz).then_some(need)
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn run_bit_parallel(
    cx: &mut Context,
    root: u32,
    sorted: &[(u32, u64)],
    k_in: u64,
    valid_bits: u16,
    max_vars: usize,
    stop: Option<&IdSet<u32>>,
    expand_add: bool,
    cfg: &LinearConfig,
    work: &mut u64,
) -> Result<Option<u32>, Error> {
    run_bit_parallel_shifted(
        cx, root, sorted, k_in, valid_bits, max_vars, stop, expand_add, 0, cfg, work,
    )
}

#[allow(clippy::too_many_arguments)]
fn run_bit_parallel_shifted(
    cx: &mut Context,
    root: u32,
    sorted: &[(u32, u64)],
    k_in: u64,
    valid_bits: u16,
    max_vars: usize,
    stop: Option<&IdSet<u32>>,
    expand_add: bool,
    base_shift: u16,
    cfg: &LinearConfig,
    work: &mut u64,
) -> Result<Option<u32>, Error> {
    let root_w = cx.wid(root);
    if valid_bits == 0 || valid_bits > root_w || root_w > 64 || base_shift >= valid_bits {
        return Ok(None);
    }
    let m = low_u64(valid_bits);
    let cap_slots = 1usize << max_vars;
    let mut bctx = BpCtx {
        max_vars,
        cap_slots,
        root_w,
        root_valid_bits: valid_bits,
        base_shift,
        vars: Vec::with_capacity(max_vars),
        memo: IdMap::default(),
        add_chunks: Vec::new(),
        has_special: valid_bits < root_w || base_shift > 0,
        stop,
        expand_add,
        unifying: Vec::new(),
        work,
        max_work: cfg.max_work,
        depth: 0,
        live: IdMap::default(),
        memo_log: Vec::new(),
    };
    let mut extra_k = 0u64;
    // Normalize `concat(extract<off, k>(x), 0:lw)` (`lw >= off`) -> `(x & (low(k) << off)) * 2^(lw-off)`,
    // `zext<W>(extract<off, k>(x)) * (c' << off)` -> `(x & (low(k) << off)) * c'`,
    // `(((x >>u s) + k) & mask) * (c' << s)` -> `((x + (k << s)) & (mask << s)) * c'`,
    // and small-bit-support (`<= 4` bits of one variable) compound terms verified affine over all `2^k`
    // bit assignments.
    let mut norm_terms: Vec<(u32, u64)> = Vec::with_capacity(sorted.len());
    for &(t, c) in sorted {
        let c_m = c & m;
        if c_m == 0 {
            continue;
        }
        let tn = cx.node(t);
        if tn.op == OpCode::Concat
            && const_u64(cx, tn.b) == Some(0)
            && cx.wid(tn.b) < valid_bits
        {
            let lw = cx.wid(tn.b);
            let an = cx.node(tn.a);
            if an.op == OpCode::Extract
                && cx.wid(an.a) == root_w
                && let off = an.b as u16
                && lw >= off
                && off.saturating_add(an.width) <= root_w
            {
                let sh = lw - off;
                let mask_val = low_u64(an.width) << off;
                let mc = cx.mk_const_u64(root_w, mask_val)?;
                let masked = cx.c_bin(BinOp::And, an.a, mc)?;
                let new_c = (c_m << sh) & m;
                if new_c != 0 {
                    bctx.has_special = true;
                    norm_terms.push((masked, new_c));
                }
                continue;
            }
        }
        // `(((x >>u s) ± k) & mask) * (c' << s) == ((x ± (k << s)) & (mask << s)) * c'`
        // exact mod `2^root_w` (and `2^valid_bits`) whenever `0 < s <= tz(c_m)`.
        if c_m.trailing_zeros() > 0 {
            let (inner_add, opt_mask) = if tn.op == OpCode::And {
                match (const_u64(cx, tn.a), const_u64(cx, tn.b)) {
                    (None, Some(km)) => (tn.a, Some(km)),
                    (Some(km), None) => (tn.b, Some(km)),
                    _ => (t, None),
                }
            } else {
                (t, None)
            };
            let an = cx.node(inner_add);
            let shifted_add = match an.op {
                OpCode::Add => match (const_u64(cx, an.a), const_u64(cx, an.b)) {
                    (None, Some(kv)) => Some((an.a, kv)),
                    (Some(kv), None) => Some((an.b, kv)),
                    _ => None,
                },
                OpCode::Sub => const_u64(cx, an.b).map(|kv| (an.a, kv.wrapping_neg())),
                _ => None,
            };
            if let Some((lhs, kv)) = shifted_add {
                let ln = cx.node(lhs);
                if ln.op == OpCode::LShr
                    && let Some(sh) = const_u64(cx, ln.b)
                    && sh > 0
                    && sh < u64::from(root_w)
                    && sh <= u64::from(c_m.trailing_zeros())
                {
                    let s = sh as u16;
                    let full_w = low_u64(root_w);
                    let shifted_k = (kv << s) & full_w;
                    let mask_val = opt_mask.unwrap_or(full_w);
                    let shifted_mask = (mask_val << s) & full_w;
                    let kc = cx.mk_const_u64(root_w, shifted_k)?;
                    let new_add = cx.c_bin(BinOp::Add, ln.a, kc)?;
                    let mc = cx.mk_const_u64(root_w, shifted_mask)?;
                    let masked = cx.c_bin(BinOp::And, new_add, mc)?;
                    bctx.has_special = true;
                    norm_terms.push((masked, c_m >> s));
                    continue;
                }
            }
        }
        if !expand_add && c_m.trailing_zeros() > 0 {
            let ext_id = if tn.op == OpCode::Zext { tn.a } else { t };
            let en = cx.node(ext_id);
            if en.op == OpCode::Extract
                && cx.wid(en.a) == root_w
                && let off = en.b as u16
                && off > 0
                && u32::from(off) <= c_m.trailing_zeros()
                && off.saturating_add(en.width) <= root_w
            {
                let mask_val = low_u64(en.width) << off;
                let mc = cx.mk_const_u64(root_w, mask_val)?;
                let masked = cx.c_bin(BinOp::And, en.a, mc)?;
                bctx.has_special = true;
                norm_terms.push((masked, c_m >> off));
                continue;
            }
        }
        // Exhaustive affine expansion for compound terms whose support is `<= 4` bits of a single
        // variable (e.g. `(((v & 0x21<<56) - (v & 0x10<<56)) * 30 ^ 0xae<<56)`).
        {
            use crate::engine::dispatch::bit;
            let ops_t = cx.meta[t as usize].ops;
            let has_arith_and_bw = (ops_t & (bit(OpCode::Mul) | bit(OpCode::Add) | bit(OpCode::Sub)))
                != 0
                && (ops_t & (bit(OpCode::Xor) | bit(OpCode::Or) | bit(OpCode::And))) != 0;
            if has_arith_and_bw
                && let Some((Some(var), supp)) = single_var_bit_support(cx, t, root_w, 8)
                && supp != 0
            {
                let mut bits = [0u16; 4];
                let mut k_bits = 0usize;
                let mut tmp = supp;
                while tmp != 0 {
                    bits[k_bits] = tmp.trailing_zeros() as u16;
                    k_bits += 1;
                    tmp &= tmp - 1;
                }
                let nsub = 1usize << k_bits;
                let mut vals = [0u64; 16];
                let mut eval_ok = true;
                for (sub, slot) in vals.iter_mut().enumerate().take(nsub) {
                    let mut vv = 0u64;
                    for (bi, &bpos) in bits[..k_bits].iter().enumerate() {
                        if (sub >> bi) & 1 != 0 {
                            vv |= 1u64 << bpos;
                        }
                    }
                    if let Some(ev) = eval_single_var_u64(cx, t, var, vv, root_w, 8) {
                        *slot = c_m.wrapping_mul(ev) & m;
                    } else {
                        eval_ok = false;
                        break;
                    }
                }
                if eval_ok {
                    let f0 = vals[0];
                    let mut ws = [0u64; 4];
                    let mut aligned_ok = true;
                    for i in 0..k_bits {
                        let wi = vals[1 << i].wrapping_sub(f0) & m;
                        if (wi & low_u64(bits[i])) != 0 {
                            aligned_ok = false;
                            break;
                        }
                        ws[i] = wi;
                    }
                    if aligned_ok
                        && (0..nsub).all(|sub| {
                            let mut acc = f0;
                            for (i, &wi) in ws[..k_bits].iter().enumerate() {
                                if (sub >> i) & 1 != 0 {
                                    acc = acc.wrapping_add(wi) & m;
                                }
                            }
                            acc == vals[sub]
                        })
                    {
                        extra_k = extra_k.wrapping_add(f0) & m;
                        bctx.has_special = true;
                        for i in 0..k_bits {
                            let coeff_i = ws[i] >> bits[i];
                            if coeff_i != 0 {
                                let mc = cx.mk_const_u64(root_w, 1u64 << bits[i])?;
                                let masked = cx.c_bin(BinOp::And, var, mc)?;
                                norm_terms.push((masked, coeff_i));
                            }
                        }
                        continue;
                    }
                }
            }
        }
        norm_terms.push((t, c_m));
    }
    // Fold `(Add(a, b), c) + (And(x, y), -2*c)` -> `(Xor(x, y), c)` modulo `2^valid_bits` whenever
    // `{a, b}` equals `{x, y}` modulo `2^(valid_bits - tz(c))` (e.g. `rotl(v, 53) == v >>u 11`
    // modulo `2^52` when `tz(c) >= 12`).
    if expand_add {
        let equiv_mod_low = |cx: &Context, p: u32, q: u32, need_bits: u16| -> bool {
            if p == q {
                return true;
            }
            if need_bits == 0 || need_bits > root_w {
                return false;
            }
            let Some(rp) = rot_xor_mod_bits(cx, p, root_w, need_bits, 4) else {
                return false;
            };
            rot_xor_mod_bits(cx, q, root_w, need_bits, 4) == Some(rp)
        };
        let mut i = 0usize;
        while i < norm_terms.len() {
            let (t1, c1) = norm_terms[i];
            let n1 = cx.node(t1);
            if c1 != 0
                && n1.op == OpCode::Add
                && !cx.is_const(n1.a)
                && !cx.is_const(n1.b)
            {
                let tz1 = c1.trailing_zeros() as u16;
                let need_bits = valid_bits.saturating_sub(tz1);
                let want_c2 = c1.wrapping_shl(1).wrapping_neg() & m;
                if let Some(j) = (0..norm_terms.len()).find(|&j| {
                    if j == i {
                        return false;
                    }
                    let (t2, c2) = norm_terms[j];
                    if c2 != want_c2 {
                        return false;
                    }
                    let n2 = cx.node(t2);
                    n2.op == OpCode::And
                        && ((equiv_mod_low(cx, n1.a, n2.a, need_bits)
                            && equiv_mod_low(cx, n1.b, n2.b, need_bits))
                            || (equiv_mod_low(cx, n1.a, n2.b, need_bits)
                                && equiv_mod_low(cx, n1.b, n2.a, need_bits)))
                }) {
                    let n2 = cx.node(norm_terms[j].0);
                    let xr = cx.c_bin(BinOp::Xor, n2.a, n2.b)?;
                    bctx.has_special = true;
                    norm_terms[i] = (xr, c1);
                    norm_terms[j].1 = 0;
                }
            }
            i += 1;
        }
        norm_terms.retain(|&(_, c)| c != 0);
    }

    let mut collected: Vec<(BpTable, u64)> = Vec::with_capacity(norm_terms.len());
    if expand_add {
        use crate::engine::dispatch::bit;
        let add_sub_ops = bit(OpCode::Add) | bit(OpCode::Sub);
        let mut ordered: Vec<(u8, u32, u32, u64)> = norm_terms
            .iter()
            .filter_map(|&(t, c_m)| {
                if c_m == 0 {
                    return None;
                }
                // Process Mul-only anchors first, then full-width Add/Sub before Zext-wrapped
                // narrow Add/Sub (so 4b unifies narrow sums onto wider ones), then unshiftable
                // compound anchors before shiftable single-var `RotL`/`LShr` terms.
                let has_add = (cx.meta[t as usize].ops & add_sub_ops) != 0;
                let has_mul = (cx.meta[t as usize].ops & bit(OpCode::Mul)) != 0;
                let has_zext = (cx.meta[t as usize].ops
                    & (bit(OpCode::Zext) | bit(OpCode::Concat) | bit(OpCode::Extract)))
                    != 0;
                let is_compound = matches!(
                    cx.node(t).op,
                    OpCode::And
                        | OpCode::Or
                        | OpCode::Xor
                        | OpCode::Not
                        | OpCode::Select
                        | OpCode::Pext
                        | OpCode::Pdep
                        | OpCode::Concat
                        | OpCode::Extract
                        | OpCode::Zext
                );
                let tz = c_m.trailing_zeros();
                let shiftable = base_shift == 0
                    && !has_add
                    && tz > 0
                    && tz < u32::from(valid_bits)
                    && term_align_shift(cx, t, tz as u16, root_w).is_some();
                let rank = if base_shift > 0 {
                    if tz >= u32::from(base_shift) {
                        if has_mul && !has_add {
                            0u8
                        } else if !has_add {
                            1u8
                        } else {
                            2u8
                        }
                    } else {
                        3u8
                    }
                } else if has_mul && !has_add && !shiftable {
                    0u8
                } else if has_add && !has_zext {
                    if is_compound { 1u8 } else { 2u8 }
                } else if has_add {
                    if is_compound { 3u8 } else { 4u8 }
                } else {
                    match (is_compound, shiftable) {
                        (true, false) => 5u8,
                        (false, false) => 6u8,
                        (true, true) => 7u8,
                        (false, true) => 8u8,
                    }
                };
                Some((rank, tz, t, c_m))
            })
            .collect();
        ordered.sort_unstable_by(|&(r1, z1, t1, _), &(r2, z2, t2, _)| {
            r1.cmp(&r2)
                .then_with(|| z1.cmp(&z2))
                .then_with(|| cx.meta[t1 as usize].tree.cmp(&cx.meta[t2 as usize].tree))
                .then_with(|| cx.order(t1, t2))
        });
        for (_, tz, t, c_m) in ordered {
            if base_shift > 0 && tz >= u32::from(base_shift) {
                let Some(tb) = bctx.bp_table(cx, t, valid_bits - base_shift, base_shift)? else {
                    return Ok(None);
                };
                collected.push((tb, c_m >> base_shift));
                continue;
            }
            let matched_mul: Option<(u32, u64)> = bctx
                .vars
                .iter()
                .flat_map(|sl| sl.members.iter())
                .filter_map(|&(v, _)| match v {
                    BpVar::Word(w_id) if cx.wid(w_id) == root_w => {
                        let wn = cx.node(w_id);
                        if wn.op != OpCode::Mul {
                            return None;
                        }
                        for (base, ck) in [(wn.a, wn.b), (wn.b, wn.a)] {
                            let Some(raw_m1) = const_u64(cx, ck) else {
                                continue;
                            };
                            let m1 = raw_m1 & m;
                            if m1 == 0 || m1.is_power_of_two() {
                                continue;
                            }
                            let Some(eff_c) = solve_mul_mod_u64(m1, c_m, valid_bits) else {
                                continue;
                            };
                            let need = valid_bits.saturating_sub(c_m.trailing_zeros() as u16);
                            let equiv = base == t
                                || (need > 0
                                    && rot_xor_mod_bits(cx, base, root_w, need, 6)
                                        .is_some_and(|rb| {
                                            rot_xor_mod_bits(cx, t, root_w, need, 6) == Some(rb)
                                        }));
                            if equiv {
                                let mag = eff_c.min(eff_c.wrapping_neg() & m);
                                return Some((mag, w_id, eff_c));
                            }
                        }
                        None
                    }
                    _ => None,
                })
                .min_by(|&(m1, w1, _), &(m2, w2, _)| m1.cmp(&m2).then_with(|| cx.order(w1, w2)))
                .map(|(_, w_id, eff_c)| (w_id, eff_c));
            let (tb, eff_c) = if let Some((w_id, eff_c)) = matched_mul {
                bctx.has_special = true;
                let Some(tb) = bctx.bp_table(cx, w_id, valid_bits, 0)? else {
                    return Ok(None);
                };
                (tb, eff_c)
            } else {
                let matched_shift = if tz > 0 && tz < u32::from(valid_bits) {
                    bctx.vars
                        .iter()
                        .flat_map(|sl| sl.members.iter())
                        .find_map(|&(v, _)| match v {
                            BpVar::Word(w_id) => {
                                let wn = cx.node(w_id);
                                if wn.op == OpCode::Shl
                                    && wn.a == t
                                    && let Some(sh) = const_u64(cx, wn.b)
                                    && sh > 0
                                    && sh <= u64::from(tz)
                                {
                                    return Some(sh as u16);
                                }
                                if wn.op == OpCode::Mul {
                                    for (base, ck) in [(wn.a, wn.b), (wn.b, wn.a)] {
                                        if base == t
                                            && let Some(sc) = const_u64(cx, ck)
                                            && sc.is_power_of_two()
                                            && sc > 1
                                            && sc.trailing_zeros() <= tz
                                        {
                                            return Some(sc.trailing_zeros() as u16);
                                        }
                                    }
                                }
                                None
                            }
                            BpVar::Cond(_) => None,
                        })
                        .or_else(|| {
                            bctx.memo
                                .keys()
                                .filter_map(|&(me, _, sh)| {
                                    (me == t && sh > 0 && u32::from(sh) <= tz).then_some(sh)
                                })
                                .min()
                        })
                        .or_else(|| {
                            // Align `RotL`/`RotR` terms (`rotl(x, 12) << 17`) to an existing
                            // registered rotation `rotl(x, 29)` when `sh <= tz`.
                            let mut cur = t;
                            for _ in 0..6 {
                                let cn = cx.node(cur);
                                match cn.op {
                                    OpCode::And | OpCode::Or | OpCode::Xor
                                        if cx.is_const(cn.b) =>
                                    {
                                        cur = cn.a;
                                    }
                                    OpCode::And | OpCode::Or | OpCode::Xor
                                        if cx.is_const(cn.a) =>
                                    {
                                        cur = cn.b;
                                    }
                                    OpCode::Not | OpCode::Zext => cur = cn.a,
                                    _ => break,
                                }
                            }
                            let cn = cx.node(cur);
                            if matches!(cn.op, OpCode::RotL | OpCode::RotR)
                                && cn.width == root_w
                                && let Some(rc) = const_u64(cx, cn.b)
                            {
                                let r = (rc % u64::from(root_w)) as u16;
                                let left_r = if cn.op == OpCode::RotL {
                                    r
                                } else {
                                    (root_w - r) % root_w
                                };
                                // If this exact rotation `rotl(v, left_r)` is already registered in
                                // `bctx.vars` (and unrotated `v` is not), keep it at `out_shift=0`
                                // instead of unrotating to a fresh raw `v` slot.
                                let has_same_rot = bctx
                                    .vars
                                    .iter()
                                    .flat_map(|sl| sl.members.iter())
                                    .any(|&(bv, _)| match bv {
                                        BpVar::Word(w_id) if cx.wid(w_id) == root_w => {
                                            rot_xor_mod_bits(cx, w_id, root_w, root_w, 4)
                                                .is_some_and(|(vw, rw, _)| {
                                                    vw == cn.a && rw == left_r
                                                })
                                        }
                                        _ => false,
                                    });
                                let has_raw = bctx
                                    .vars
                                    .iter()
                                    .flat_map(|sl| sl.members.iter())
                                    .any(|&(bv, _)| bv == BpVar::Word(cn.a));
                                if has_same_rot && !has_raw {
                                    return None;
                                }
                                if let Some(sh) = bctx
                                    .vars
                                    .iter()
                                    .flat_map(|sl| sl.members.iter())
                                    .find_map(|&(bv, _)| match bv {
                                        BpVar::Word(w_id) if cx.wid(w_id) == root_w => {
                                            let (vw, rw, _) =
                                                rot_xor_mod_bits(cx, w_id, root_w, root_w, 4)?;
                                            if vw != cn.a {
                                                return None;
                                            }
                                            let sh = (rw + root_w - left_r) % root_w;
                                            (sh > 0 && u32::from(sh) <= tz).then_some(sh)
                                        }
                                        _ => None,
                                    })
                                {
                                    return Some(sh);
                                }
                            }
                            // Do not shift `LShr(v, sh)` back to raw `v` when `rotl(v, W - sh)`
                            // is already registered (so `(%7 & 128) * C` shares `rotl(v, W - sh)`
                            // at `out_shift = 0` instead of allocating a duplicate `v` slot).
                            if cn.op == OpCode::LShr
                                && cn.width == root_w
                                && let Some(sh) = const_u64(cx, cn.b)
                                && sh > 0
                                && sh < u64::from(root_w)
                            {
                                let want_r = root_w - sh as u16;
                                let has_rot = bctx.vars.iter().flat_map(|sl| sl.members.iter()).any(
                                    |&(bv, _)| match bv {
                                        BpVar::Word(w_id) if cx.wid(w_id) == root_w => {
                                            rot_xor_mod_bits(cx, w_id, root_w, root_w, 4)
                                                .is_some_and(|(vw, rw, _)| {
                                                    vw == cn.a && rw == want_r
                                                })
                                        }
                                        _ => false,
                                    },
                                );
                                if has_rot {
                                    return None;
                                }
                            }
                            term_align_shift(cx, t, tz as u16, root_w)
                        })
                } else {
                    None
                };
                if let Some(sh) = matched_shift {
                    bctx.has_special = true;
                    let Some(tb) = bctx.bp_table(cx, t, valid_bits - sh, sh)? else {
                        return Ok(None);
                    };
                    (tb, c_m >> sh)
                } else {
                    // Check if a registered word `w_id` in `bctx.vars` equals `t + K` (or `K - t`)
                    // where `K` (resp. `K + 1`) has `tz_p > 0` trailing zeros. Because there is
                    // zero carry from bits `< tz_p` into bit `tz_p`:
                    //   `w = t + K` -> `t == (t & low(tz_p)) + (w & hi(tz_p)) - K`
                    //   `w = K - t` -> `t == (t & low(tz_p)) - (w & hi(tz_p)) + (K & hi(tz_p))`
                    // Splitting `t` aligns its upper bits with `w` so carries cancel identically.
                    let affine_peer = if valid_bits == root_w
                        && (cx.meta[t as usize].ops & add_sub_ops) == 0
                        && let (Some((vt, kt, xt)), at, bt) = sum_form(cx, t, root_w, 4)
                    {
                        bctx.vars
                            .iter()
                            .flat_map(|sl| sl.members.iter())
                            .filter_map(|&(v, _)| {
                                let BpVar::Word(w_id) = v else {
                                    return None;
                                };
                                if w_id == t || cx.wid(w_id) != root_w {
                                    return None;
                                }
                                let (Some((vw, kw, xw)), aw, bw) = sum_form(cx, w_id, root_w, 6)
                                else {
                                    return None;
                                };
                                if vw != vt || kw != kt || xw != xt {
                                    return None;
                                }
                                if kt > 0 {
                                    // Both `t` and `w_id` are zero in bits `< kt`, so their
                                    // upper bits `kt..valid_bits` have zero carry from `< kt`.
                                    let hi_m = m & !low_u64(u16::from(kt));
                                    let bt_lo = bt & low_u64(u16::from(kt));
                                    if bt_lo != 0 {
                                        return None;
                                    }
                                    if at == aw {
                                        let delta = bw.wrapping_sub(bt) & hi_m;
                                        if delta != 0 {
                                            return Some((u16::from(kt), w_id, false, delta));
                                        }
                                    } else if (at.wrapping_add(aw) & m) == 0 {
                                        let hi_k = bw.wrapping_add(bt) & hi_m;
                                        return Some((u16::from(kt), w_id, true, hi_k));
                                    }
                                    return None;
                                }
                                if at == aw {
                                    let delta = bw.wrapping_sub(bt) & m;
                                    let tz_p = delta.trailing_zeros() as u16;
                                    if delta != 0 && tz_p > 0 && tz_p < valid_bits {
                                        return Some((tz_p, w_id, false, delta));
                                    }
                                } else if (at.wrapping_add(aw) & m) == 0 {
                                    let s_sum = bw.wrapping_add(bt) & m;
                                    let plus1 = s_sum.wrapping_add(1) & m;
                                    let tz_p = plus1.trailing_zeros() as u16;
                                    if plus1 != 0 && tz_p > 0 && tz_p < valid_bits {
                                        let hi_k = s_sum & !low_u64(tz_p);
                                        return Some((tz_p, w_id, true, hi_k));
                                    }
                                }
                                None
                            })
                            .max_by_key(|&(tz_p, _, _, _)| tz_p)
                    } else {
                        None
                    };
                    if let Some((tz_p, w_id, negated, k_adj)) = affine_peer {
                        let Some(t_lo) = bctx.bp_table(cx, t, tz_p, 0)? else {
                            return Ok(None);
                        };
                        let Some(mut w_hi) = bctx.bp_table(cx, w_id, valid_bits, 0)? else {
                            return Ok(None);
                        };
                        let hi_m = m & !low_u64(tz_p);
                        for slot in w_hi.as_mut_slice() {
                            *slot &= hi_m;
                        }
                        bctx.has_special = true;
                        collected.push((t_lo, c_m));
                        if negated {
                            extra_k = extra_k.wrapping_add(k_adj.wrapping_mul(c_m)) & m;
                            (w_hi, c_m.wrapping_neg() & m)
                        } else {
                            extra_k = extra_k.wrapping_sub(k_adj.wrapping_mul(c_m)) & m;
                            (w_hi, c_m)
                        }
                    } else {
                        let Some(tb) = bctx.bp_table(cx, t, valid_bits, 0)? else {
                            return Ok(None);
                        };
                        (tb, c_m)
                    }
                }
            };
            collected.push((tb, eff_c));
        }
    } else {
        for &(t, c_m) in &norm_terms {
            if c_m == 0 {
                continue;
            }
            let Some(tb) = bctx.bp_table(cx, t, valid_bits, 0)? else {
                return Ok(None);
            };
            collected.push((tb, c_m));
        }
    }
    let nvars = bctx.vars.len();
    let slots = 1usize << nvars;
    let mobius_cost = (u64::from(valid_bits)).saturating_mul(
        (slots as u64).saturating_mul((nvars as u64).max(1) + collected.len() as u64),
    ) / 8
        + 1;
    if bctx.work.saturating_add(mobius_cost) > cfg.max_work {
        return Ok(None);
    }
    *bctx.work = bctx.work.saturating_add(mobius_cost);

    let mut groups: Vec<Vec<(u64, u64)>> = vec![Vec::new(); slots];
    let mut poly = vec![0u64; slots];
    let mut k = k_in.wrapping_add(extra_k) & m;
    // Track whether every bit position `at` is a pure Boolean function `val[a] - base ∈ {0, 1}`
    // (unit-scale, e.g. `t + q - 2 * (t & q) -> t ^ q` or mixed per-bit masked Boolean ops).
    let mut unit_bw_ok = true;
    let mut unit_bw_k = k;
    let mut unit_by_tt: BTreeMap<[u64; 4], u64> = BTreeMap::new();
    let use_chunk_elim = expand_add && !bctx.add_chunks.is_empty();
    let mut poly_grid: Vec<u64> = if use_chunk_elim {
        vec![0u64; usize::from(valid_bits) * slots]
    } else {
        Vec::new()
    };
    for at in 0..valid_bits {
        poly.fill(0);
        for (tb, c) in &collected {
            let sl = tb.as_slice();
            for (a, slot) in poly.iter_mut().enumerate() {
                if (sl[a] >> at) & 1 == 1 {
                    *slot = slot.wrapping_add(*c);
                }
            }
        }
        if !use_chunk_elim && unit_bw_ok {
            let left_m = low_u64(valid_bits - at);
            let v0 = poly[0] & left_m;
            let mut all_01 = true;
            let mut all_0m1 = true;
            for &va in &poly {
                let d = va.wrapping_sub(v0) & left_m;
                if d != 0 && d != 1 {
                    all_01 = false;
                }
                if d != 0 && d != left_m {
                    all_0m1 = false;
                }
                if !all_01 && !all_0m1 {
                    break;
                }
            }
            if all_01 {
                unit_bw_k = unit_bw_k.wrapping_add(v0 << at);
                let mut tt = [0u64; 4];
                let mut any_one = false;
                for (a, &va) in poly.iter().enumerate() {
                    if (va.wrapping_sub(v0) & left_m) == 1 {
                        tt[a >> 6] |= 1u64 << (a & 63);
                        any_one = true;
                    }
                }
                if any_one {
                    *unit_by_tt.entry(tt).or_default() |= 1u64 << at;
                }
            } else if all_0m1 {
                let base = v0.wrapping_sub(1) & left_m;
                unit_bw_k = unit_bw_k.wrapping_add(base << at);
                let mut tt = [0u64; 4];
                let mut any_one = false;
                for (a, &va) in poly.iter().enumerate() {
                    if (va.wrapping_sub(base) & left_m) == 1 {
                        tt[a >> 6] |= 1u64 << (a & 63);
                        any_one = true;
                    }
                }
                if any_one {
                    *unit_by_tt.entry(tt).or_default() |= 1u64 << at;
                }
            } else {
                unit_bw_ok = false;
            }
        }
        for i in 0..nvars {
            let bit = 1usize << i;
            for s in 0..slots {
                if (s & bit) != 0 {
                    poly[s] = poly[s].wrapping_sub(poly[s ^ bit]);
                }
            }
        }
        k = k.wrapping_add(poly[0] << at);
        if use_chunk_elim {
            let row = &mut poly_grid[usize::from(at) * slots..(usize::from(at) + 1) * slots];
            row[0] = 0;
            row[1..slots].copy_from_slice(&poly[1..slots]);
        } else {
            for s in 1..slots {
                let here = (poly[s] << at) & m;
                if here == 0 {
                    continue;
                }
                let left = valid_bits - at;
                let left_m = low_u64(left);
                let low = poly[s] & left_m;
                let neg_low = low.wrapping_neg() & left_m;
                let canon_g = if neg_low < low {
                    neg_low.wrapping_neg() & m
                } else {
                    low
                };
                let matched = groups[s]
                    .iter()
                    .position(|(g, _)| *g == canon_g)
                    .or_else(|| groups[s].iter().position(|(g, _)| (*g << at) & m == here));
                match matched {
                    Some(idx) => groups[s][idx].1 |= 1u64 << at,
                    None => groups[s].push((canon_g, 1u64 << at)),
                }
            }
        }
    }
    k &= m;
    if use_chunk_elim {
        eliminate_add_chunks(cx, &mut bctx, &mut poly_grid, &mut k, valid_bits, nvars)?;
        unit_bw_k = k;
        let mut vals = vec![0u64; slots];
        for at in 0..valid_bits {
            let row = &poly_grid[usize::from(at) * slots..(usize::from(at) + 1) * slots];
            if unit_bw_ok {
                vals.copy_from_slice(row);
                for i in 0..nvars {
                    let bit = 1usize << i;
                    for s in 0..slots {
                        if (s & bit) != 0 {
                            vals[s] = vals[s].wrapping_add(vals[s ^ bit]);
                        }
                    }
                }
                let left_m = low_u64(valid_bits - at);
                let mut all_01 = true;
                let mut all_0m1 = true;
                for &va in &vals {
                    let d = va & left_m;
                    if d != 0 && d != 1 {
                        all_01 = false;
                    }
                    if d != 0 && d != left_m {
                        all_0m1 = false;
                    }
                    if !all_01 && !all_0m1 {
                        break;
                    }
                }
                if all_01 {
                    let mut tt = [0u64; 4];
                    let mut any_one = false;
                    for (a, &va) in vals.iter().enumerate() {
                        if (va & left_m) == 1 {
                            tt[a >> 6] |= 1u64 << (a & 63);
                            any_one = true;
                        }
                    }
                    if any_one {
                        *unit_by_tt.entry(tt).or_default() |= 1u64 << at;
                    }
                } else if all_0m1 {
                    unit_bw_k = unit_bw_k.wrapping_sub(1u64 << at);
                    let mut tt = [0u64; 4];
                    let mut any_one = false;
                    for (a, &va) in vals.iter().enumerate() {
                        if (va.wrapping_add(1) & left_m) == 1 {
                            tt[a >> 6] |= 1u64 << (a & 63);
                            any_one = true;
                        }
                    }
                    if any_one {
                        *unit_by_tt.entry(tt).or_default() |= 1u64 << at;
                    }
                } else {
                    unit_bw_ok = false;
                }
            }
            for s in 1..slots {
                let here = (row[s] << at) & m;
                if here == 0 {
                    continue;
                }
                let left = valid_bits - at;
                let left_m = low_u64(left);
                let low = row[s] & left_m;
                let neg_low = low.wrapping_neg() & left_m;
                let canon_g = if neg_low < low {
                    neg_low.wrapping_neg() & m
                } else {
                    low
                };
                let matched = groups[s]
                    .iter()
                    .position(|(g, _)| *g == canon_g)
                    .or_else(|| groups[s].iter().position(|(g, _)| (*g << at) & m == here));
                match matched {
                    Some(idx) => groups[s][idx].1 |= 1u64 << at,
                    None => groups[s].push((canon_g, 1u64 << at)),
                }
            }
        }
    }
    unit_bw_k &= m;
    let total: usize = groups[1..slots].iter().map(Vec::len).sum();
    if total == 0 {
        return Ok(Some(cx.mk_const_u64(root_w, k)?));
    }
    let max_nodes = cfg.max_nodes as usize;
    let old_size = dag_size_u32(cx, root, max_nodes);
    if old_size >= max_nodes {
        return Ok(None);
    }
    if unit_bw_ok
        && !unit_by_tt.is_empty()
        && unit_by_tt.len() <= usize::from(cfg.max_emitted_terms)
    {
        // Adding `2^(valid_bits - 1)` flips the top bit with zero carry-out, so fold it
        // directly into `unit_by_tt` whenever it is the only overlap with `used_bits`.
        let msb = 1u64 << (valid_bits - 1);
        let used_bits_pre: u64 = unit_by_tt.values().copied().fold(0, |a, b| a | b);
        if (unit_bw_k & used_bits_pre) == msb {
            let mut found_tt = None;
            for (&tt, pos) in &mut unit_by_tt {
                if (*pos & msb) != 0 {
                    *pos &= !msb;
                    found_tt = Some(tt);
                    break;
                }
            }
            if let Some(tt) = found_tt {
                unit_by_tt.retain(|_, pos| *pos != 0);
                let mut inv = [0u64; 4];
                for a in 0..slots {
                    if (tt[a >> 6] >> (a & 63)) & 1 == 0 {
                        inv[a >> 6] |= 1u64 << (a & 63);
                    }
                }
                if inv != [0; 4] {
                    *unit_by_tt.entry(inv).or_default() |= msb;
                }
                unit_bw_k &= !msb;
            }
        }
        if !unit_by_tt.is_empty()
            && unit_by_tt.len() <= usize::from(cfg.max_emitted_terms)
            && let Some(w_expr) = build_bp_bitwise_union(cx, root_w, m, &bctx.vars, &unit_by_tt)?
        {
            let used_bits: u64 = unit_by_tt.values().copied().fold(0, |a, b| a | b);
            let acc = if unit_bw_k == 0 {
                w_expr
            } else if (unit_bw_k & used_bits) == 0 {
                let kc = cx.mk_const_u64(root_w, unit_bw_k)?;
                cx.c_bin(BinOp::Or, w_expr, kc)?
            } else {
                let kc = cx.mk_const_u64(root_w, unit_bw_k)?;
                cx.c_bin(BinOp::Add, kc, w_expr)?
            };
            if dag_size_u32(cx, acc, old_size) < old_size {
                return Ok(Some(acc));
            }
        }
    }
    if total > usize::from(cfg.max_emitted_terms) || total >= old_size {
        return Ok(None);
    }
    if total >= 2
        && let Some(scaled) = bp_rebuild_scaled_bitwise(
            cx,
            root_w,
            valid_bits,
            old_size,
            &bctx.vars,
            &groups,
            k,
            usize::from(cfg.max_emitted_terms),
        )?
    {
        return Ok(Some(scaled));
    }
    bp_rebuild(
        cx,
        root_w,
        valid_bits,
        root,
        old_size,
        &bctx.vars,
        &mut groups,
        k,
        expand_add,
    )
}

/// The carry out of a chunk's top of `x + k_eff`, where the carry of the whole sum is `cout`
/// (`2`: unknown) and the constants added into `k_eff` carry `k_out` out on their own. A known
/// carry is the sum of the two, which cannot both be 1.
fn own_carry(cout: u8, k_out: u8) -> u8 {
    if cout < 2 {
        cout.saturating_sub(k_out)
    } else {
        cout
    }
}

/// Post-Möbius carry-free affine-peer elimination for [`AddChunk`] slots.
///
/// For any `AddChunk` representing bits `(t+1)..hi` of `Y = (((B & Bm) ^ P) & M[t..hi)) + K`
/// where either `hi == valid_bits` or `hi_cout < 2`, modulo `2^valid_bits` and for ANY scalar `g`:
///   `g * (Y & M[t+1..hi)) ≡ g * (K_s - hi_cout * 2^hi)`
///     `+ [K_s[t] == 1 ? g * 2^t * (2 * u(t, a) - 1) : 0]`
///     `+ sum_{at = t+1}^{hi-1} g * 2^at * u(at, a)`
/// where `u(at, a) = (((tb[a] & Bm_s) ^ P_s) >> at) & 1`.
/// Eliminating the dominant tail coefficient `g` of each `AddChunk` cancels multi-peer linear
/// combinations (e.g. `c0*x + c1*(x + K1) + c2*(x + K2)` with `c0 + c1 + c2 == 0`) while keeping
/// the per-bit polynomial unconditionally exact.
fn eliminate_add_chunks(
    cx: &mut Context,
    bctx: &mut BpCtx<'_>,
    poly_grid: &mut [u64],
    k: &mut u64,
    valid_bits: u16,
    nvars: usize,
) -> Result<(), Error> {
    let slots = 1usize << nvars;
    let m = low_u64(valid_bits);
    let score_grid = |grid: &[u64]| -> (usize, usize) {
        let mut non_unit = 0usize;
        let mut nonzero = 0usize;
        for at in 0..valid_bits {
            let row = &grid[usize::from(at) * slots..(usize::from(at) + 1) * slots];
            let one_s = (1u64 << at) & m;
            let neg_s = (m << at) & m;
            for &coeff in &row[1..slots] {
                let here = (coeff << at) & m;
                if here != 0 {
                    nonzero += 1;
                    if here != one_s && here != neg_s {
                        non_unit += 1;
                    }
                }
            }
        }
        (non_unit, nonzero)
    };

    let pick_coeffs = |grid: &[u64], chunk: &AddChunk, only_non_unit: bool| -> Vec<u64> {
        let t = chunk.lo.saturating_add(chunk.out_shift);
        let hi = chunk.hi.saturating_add(chunk.out_shift);
        if t + 1 >= hi || hi > valid_bits || chunk.slot >= nvars {
            return Vec::new();
        }
        let s_c = 1usize << chunk.slot;
        let mut classes: Vec<(u64, u16, u16)> = Vec::new(); // (g_rep, count, max_at)
        for at in (t + 1)..hi {
            let raw = grid[usize::from(at) * slots + s_c];
            let here = (raw << at) & m;
            if here == 0 {
                continue;
            }
            if let Some(entry) = classes
                .iter_mut()
                .find(|(g_rep, _, _)| ((*g_rep << at) & m) == here)
            {
                entry.1 += 1;
                entry.2 = at;
            } else {
                classes.push((raw & m, 1, at));
            }
        }
        let sound_g = |g: u64| -> bool {
            let gm = g & m;
            gm != 0
                && !(hi < valid_bits && chunk.hi_cout >= 2 && ((gm << hi) & m) != 0)
                && (!only_non_unit || (gm != 1 && gm != m))
        };
        classes.sort_by(|a, b| {
            let a_nu = a.0 != 1 && a.0 != m;
            let b_nu = b.0 != 1 && b.0 != m;
            b_nu.cmp(&a_nu)
                .then_with(|| b.1.cmp(&a.1))
                .then_with(|| b.2.cmp(&a.2))
        });
        let mut cands: Vec<u64> = Vec::with_capacity(6);
        let mut push_cand = |g: u64| {
            let gm = g & m;
            if sound_g(gm) && !cands.contains(&gm) {
                cands.push(gm);
            }
        };
        for &(g, _, _) in classes.iter().take(2) {
            push_cand(g);
            if !only_non_unit {
                // Also try `g ± 1` so `k * (x + K) - (k - 1) * x` across byte lanes reduces both
                // lanes simultaneously to unit `+1` / `-1` coefficients (`9388 - 1 = 9387 ≡ -85 mod 256`).
                push_cand(g.wrapping_sub(1));
                push_cand(g.wrapping_add(1));
            }
        }
        cands
    };

    let apply_one = |grid: &mut [u64],
                     k_val: &mut u64,
                     chunk: &AddChunk,
                     tb_sl: &[u64],
                     g_c: u64,
                     delta: &mut [u64]| {
        let t = chunk.lo.saturating_add(chunk.out_shift);
        let hi = chunk.hi.saturating_add(chunk.out_shift);
        let s_c = 1usize << chunk.slot;
        let bm_s = chunk.base_mask << chunk.out_shift;
        let px_s = chunk.pre_xor << chunk.out_shift;
        let k_s = chunk.k_eff << chunk.out_shift;
        *k_val = k_val.wrapping_add(g_c.wrapping_mul(k_s)) & m;
        if hi < valid_bits && chunk.hi_cout == 1 {
            *k_val = k_val.wrapping_sub(g_c.wrapping_mul(1u64 << hi)) & m;
        }
        if ((k_s >> t) & 1) == 1 {
            let d = &mut delta[..slots];
            for a in 0..slots {
                let u = (((tb_sl[a] & bm_s) ^ px_s) >> t) & 1;
                d[a] = if u == 1 { g_c } else { g_c.wrapping_neg() };
            }
            for i in 0..nvars {
                let bit = 1usize << i;
                for s in 0..slots {
                    if (s & bit) != 0 {
                        d[s] = d[s].wrapping_sub(d[s ^ bit]);
                    }
                }
            }
            *k_val = k_val.wrapping_add(d[0] << t) & m;
            let row = &mut grid[usize::from(t) * slots..(usize::from(t) + 1) * slots];
            for s in 1..slots {
                row[s] = row[s].wrapping_add(d[s]);
            }
        }
        for at in (t + 1)..hi {
            let row = &mut grid[usize::from(at) * slots..(usize::from(at) + 1) * slots];
            row[s_c] = row[s_c].wrapping_sub(g_c);
            let d = &mut delta[..slots];
            for a in 0..slots {
                let u = (((tb_sl[a] & bm_s) ^ px_s) >> at) & 1;
                d[a] = if u == 1 { g_c } else { 0 };
            }
            for i in 0..nvars {
                let bit = 1usize << i;
                for s in 0..slots {
                    if (s & bit) != 0 {
                        d[s] = d[s].wrapping_sub(d[s ^ bit]);
                    }
                }
            }
            *k_val = k_val.wrapping_add(d[0] << at) & m;
            for s in 1..slots {
                row[s] = row[s].wrapping_add(d[s]);
            }
        }
    };

    let mut chunks = bctx.add_chunks.clone();
    // Keep only the widest `hi` per `(slot, lo, out_shift)` so expanded chunks aren't duplicated.
    chunks.sort_by(|a, b| {
        (a.slot, a.lo, a.out_shift)
            .cmp(&(b.slot, b.lo, b.out_shift))
            .then_with(|| b.hi.cmp(&a.hi))
    });
    chunks.dedup_by_key(|c| (c.slot, c.lo, c.out_shift));
    // Pre-evaluate `chunk.base` truth tables WITHOUT allocating new variable slots.
    let mut prepared: Vec<(AddChunk, BpTable)> = Vec::with_capacity(chunks.len());
    for chunk in chunks.into_iter().rev() {
        let t = chunk.lo.saturating_add(chunk.out_shift);
        let hi = chunk.hi.saturating_add(chunk.out_shift);
        if t + 1 >= hi || hi > valid_bits || chunk.slot >= nvars {
            continue;
        }
        let saved_max = bctx.max_vars;
        let saved = bctx.save();
        bctx.max_vars = nvars;
        let tb_opt = bctx.bp_table(cx, chunk.base, chunk.hi, chunk.out_shift)?;
        bctx.max_vars = saved_max;
        if let Some(tb) = tb_opt.filter(|_| bctx.vars.len() == nvars) {
            prepared.push((chunk, tb));
        } else {
            bctx.undo(saved);
        }
    }
    if prepared.is_empty() {
        return Ok(());
    }

    let mut delta = [0u64; 1 << HARD_MAX_VARS];
    let mut trial_grid = vec![0u64; poly_grid.len()];

    // Pass 1: Joint elimination of all non-unit peers sharing the same `base` (handles multi-peer
    // cancellations like `c0*x + c1*(x + K1) + c2*(x + K2)` where `c1 + c2 == -c0` and each chunk
    // individually would only shift its weight onto `x`).
    let mut seen_bases: Vec<u32> = Vec::new();
    for (chunk, _) in &prepared {
        if !seen_bases.contains(&chunk.base) {
            seen_bases.push(chunk.base);
        }
    }
    for base in seen_bases {
        let group_count = prepared.iter().filter(|(c, _)| c.base == base).count();
        if group_count < 2 {
            continue;
        }
        trial_grid.copy_from_slice(poly_grid);
        let mut trial_k = *k;
        let mut applied = 0usize;
        for (chunk, tb) in &prepared {
            if chunk.base != base {
                continue;
            }
            if let Some(g_c) = pick_coeffs(&trial_grid, chunk, true).first().copied() {
                apply_one(
                    &mut trial_grid,
                    &mut trial_k,
                    chunk,
                    tb.as_slice(),
                    g_c,
                    &mut delta,
                );
                applied += 1;
            }
        }
        if applied >= 2 && score_grid(&trial_grid) < score_grid(poly_grid) {
            poly_grid.copy_from_slice(&trial_grid);
            *k = trial_k;
        }
    }

    // Pass 2: Individual chunk elimination (trying `g` and `g ± 1` for single peers and unit folds).
    let mut best_grid = vec![0u64; poly_grid.len()];
    for (chunk, tb) in &prepared {
        let cands = pick_coeffs(poly_grid, chunk, false);
        if cands.is_empty() {
            continue;
        }
        let mut best_score = score_grid(poly_grid);
        let mut best_k = *k;
        let mut improved = false;
        for g_c in cands {
            trial_grid.copy_from_slice(poly_grid);
            let mut trial_k = *k;
            apply_one(
                &mut trial_grid,
                &mut trial_k,
                chunk,
                tb.as_slice(),
                g_c,
                &mut delta,
            );
            let sc = score_grid(&trial_grid);
            if sc < best_score {
                best_score = sc;
                best_k = trial_k;
                best_grid.copy_from_slice(&trial_grid);
                improved = true;
            }
        }
        if improved {
            poly_grid.copy_from_slice(&best_grid);
            *k = best_k;
        }
    }
    Ok(())
}

/// Core bit-parallel normalization modulo `2^valid_bits` on node `id` (rolls back temporary
/// candidates on failure).
pub(crate) fn normalize_linear_mod_id(
    cx: &mut Context,
    id: u32,
    valid_bits: u16,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Result<Option<u32>, Error> {
    normalize_linear_mod_inner(cx, id, valid_bits, cfg, ws, work, true)
}

/// Engine-safe variant of [`normalize_linear_mod_id`] that never invokes `Context::rollback`
/// (avoiding clearing `cx.memo` inside an active `Engine` run; the caller discards via `pass::discard`).
pub(crate) fn normalize_linear_mod_engine(
    cx: &mut Context,
    id: u32,
    valid_bits: u16,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Result<Option<u32>, Error> {
    normalize_linear_mod_inner(cx, id, valid_bits, cfg, ws, work, false)
}

fn normalize_linear_mod_inner(
    cx: &mut Context,
    id: u32,
    valid_bits: u16,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
    allow_rollback: bool,
) -> Result<Option<u32>, Error> {
    if *work >= cfg.max_work {
        return Ok(None);
    }
    let w = cx.wid(id);
    if w == 0 || w > 64 || valid_bits == 0 || valid_bits > w || cx.is_const(id) {
        return Ok(None);
    }
    ws.sync_context(cx);
    // Only engage on arithmetic sums/diffs/negs/not-of-sum (or bitwise roots at full width).
    let (root_sum, outer_not) = match cx.node(id).op {
        OpCode::Add | OpCode::Sub => (id, false),
        OpCode::Not if matches!(cx.node(cx.node(id).a).op, OpCode::Add | OpCode::Sub) => {
            (cx.node(id).a, true)
        }
        _ => return Ok(None),
    };
    let Some((mut sorted, mut k_in)) = collect_linear_terms(cx, root_sum, w, 128) else {
        return Ok(None);
    };
    if sorted.is_empty() {
        let v = if outer_not { !k_in } else { k_in } & low_u64(valid_bits);
        return Ok(Some(cx.mk_const_u64(w, v)?));
    }
    if outer_not {
        let m = low_u64(w);
        for (_, c) in &mut sorted {
            *c = c.wrapping_neg() & m;
        }
        k_in = k_in.wrapping_neg().wrapping_sub(1) & m;
    }

    let max_vars = usize::from(cfg.max_vars.clamp(1, HARD_MAX_VARS));
    let var_tiers: &[usize] = if max_vars > STACK_VARS {
        &[STACK_VARS, max_vars]
    } else {
        core::slice::from_ref(&max_vars)
    };
    let expand_modes: &[bool] = if cfg.expand_carry_free {
        &[false, true]
    } else {
        &[false]
    };

    let mut best: Option<(usize, u32)> = None;
    let max_nodes = cfg.max_nodes as usize;
    for &mv in var_tiers {
        for &expand_add in expand_modes {
            if *work >= cfg.max_work {
                break;
            }
            let cp = allow_rollback.then(|| cx.checkpoint());
            let cand = run_bit_parallel(
                cx, id, &sorted, k_in, valid_bits, mv, None, expand_add, cfg, work,
            )?;
            if let Some(res) = cand.filter(|&r| r != id) {
                if cx.is_const(res) {
                    return Ok(Some(res));
                }
                let sz = dag_size_u32(cx, res, max_nodes);
                if best.is_none_or(|(bsz, _)| sz < bsz) {
                    best = Some((sz, res));
                    // Keep `res` alive in `cx` if it's our new best (do not rollback past it).
                    continue;
                }
            }
            if let Some(cp) = cp {
                cx.rollback(cp)?;
                ws.sync_context(cx);
            }
        }
        if best.is_some() {
            return Ok(best.map(|(_, r)| r));
        }
    }

    // Disjoint low-lane isolation fallback: when a sum combines pairwise-disjoint unit-coeff low
    // terms (`0..cut`, e.g. clean SWAR low bytes) with `>= 2` high terms + `k_in` strictly at
    // `>= cut`, solve the high sub-sum alone without shattering the clean low terms.
    if cfg.expand_carry_free && sorted.len() >= 3 && *work < cfg.max_work {
        let m = low_u64(valid_bits);
        let term_live = |t: u32, c: u64| -> u64 {
            let cm = c & m;
            let sl = structural_live_bits(cx, t, 6) & m;
            if cm == 1 {
                sl
            } else {
                let tz = cm.trailing_zeros().saturating_add(sl.trailing_zeros());
                if tz >= u32::from(valid_bits) {
                    0
                } else {
                    (!low_u64(tz as u16)) & m
                }
            }
        };
        let mut hi_min = u32::from(valid_bits);
        if (k_in & m) != 0 {
            hi_min = hi_min.min((k_in & m).trailing_zeros());
        }
        let mut any_non_unit = false;
        for &(t, c) in &sorted {
            if (c & m) != 1 {
                any_non_unit = true;
                let lv = term_live(t, c);
                if lv != 0 {
                    hi_min = hi_min.min(lv.trailing_zeros());
                }
            }
        }
        if any_non_unit && hi_min > 0 && hi_min < u32::from(valid_bits) {
            let lo_mask = low_u64(hi_min as u16);
            let mut lo_terms: Vec<u32> = Vec::new();
            let mut hi_terms: Vec<(u32, u64)> = Vec::new();
            let mut acc_lo = 0u64;
            let mut lo_disjoint = true;
            let mut hi_clean = true;
            for &(t, c) in &sorted {
                let lv = term_live(t, c);
                if (c & m) == 1 && (lv & !lo_mask) == 0 {
                    if (acc_lo & lv) != 0 {
                        lo_disjoint = false;
                        break;
                    }
                    acc_lo |= lv;
                    lo_terms.push(t);
                } else {
                    if (lv & lo_mask) != 0 {
                        hi_clean = false;
                        break;
                    }
                    hi_terms.push((t, c));
                }
            }
            if lo_disjoint && hi_clean && !lo_terms.is_empty() && hi_terms.len() >= 2 {
                let old_root_sz = dag_size_u32(cx, id, max_nodes);
                let cp = allow_rollback.then(|| cx.checkpoint());
                let mv = *var_tiers.last().unwrap_or(&STACK_VARS);
                if let Some(hi_res) = run_bit_parallel(
                    cx, id, &hi_terms, k_in, valid_bits, mv, None, true, cfg, work,
                )? {
                    let mut lo_acc = lo_terms[0];
                    for &lt in &lo_terms[1..] {
                        lo_acc = cx.c_bin(BinOp::Or, lo_acc, lt)?;
                    }
                    let combined = if (structural_live_bits(cx, hi_res, 6) & acc_lo) == 0 {
                        cx.c_bin(BinOp::Or, lo_acc, hi_res)?
                    } else {
                        cx.c_bin(BinOp::Add, lo_acc, hi_res)?
                    };
                    if combined != id && dag_size_u32(cx, combined, old_root_sz) < old_root_sz {
                        return Ok(Some(combined));
                    }
                }
                if let Some(cp) = cp {
                    cx.rollback(cp)?;
                    ws.sync_context(cx);
                }
            }
        }
    }

    // Shifted-basis fallback: when a full-width sum mixes a `tz == 0` term containing `RotL(a, S)`
    // with `>= 2` terms having `tz >= S`, shift all `tz >= S` terms up by `out_shift = S` so they
    // align directly with `rotl(a, S)`'s high bits `S..w`.
    if valid_bits == w && cfg.expand_carry_free && *work < cfg.max_work {
        let mut rot_shifts: Vec<u16> = Vec::new();
        for &(t, c) in &sorted {
            if c.trailing_zeros() != 0 {
                continue;
            }
            let mut st = vec![(t, 0u8)];
            while let Some((cur, d)) = st.pop() {
                if d > 8 {
                    continue;
                }
                let cn = cx.node(cur);
                match cn.op {
                    OpCode::RotL | OpCode::RotR if cn.width == w => {
                        if let Some(rc) = const_u64(cx, cn.b) {
                            let r = (rc % u64::from(w)) as u16;
                            let s = if cn.op == OpCode::RotL {
                                r
                            } else {
                                (w - r) % w
                            };
                            if s > 0 && s < w && !rot_shifts.contains(&s) {
                                rot_shifts.push(s);
                            }
                        }
                    }
                    OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not => {
                        for ch in cn.children() {
                            if !cx.is_const(ch) {
                                st.push((ch, d + 1));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for s in rot_shifts {
            let high_count = sorted
                .iter()
                .filter(|&&(_, c)| (c & low_u64(w)).trailing_zeros() >= u32::from(s))
                .count();
            if high_count < 2 || *work >= cfg.max_work {
                continue;
            }
            let cp = allow_rollback.then(|| cx.checkpoint());
            if let Some(res) = run_bit_parallel_shifted(
                cx, id, &sorted, k_in, valid_bits, max_vars, None, true, s, cfg, work,
            )? && res != id
            {
                return Ok(Some(res));
            }
            if let Some(cp) = cp {
                cx.rollback(cp)?;
                ws.sync_context(cx);
            }
        }
    }

    if cfg.frontier_cuts && *work < cfg.max_work {
        let roots: Vec<u32> = sorted.iter().map(|&(t, _)| t).collect();
        for &include_select in expand_modes {
            let Some(cut) = find_frontier(cx, &roots, max_vars, include_select) else {
                continue;
            };
            let cp = allow_rollback.then(|| cx.checkpoint());
            if let Some(res) = run_bit_parallel(
                cx,
                id,
                &sorted,
                k_in,
                valid_bits,
                max_vars,
                Some(&cut),
                include_select,
                cfg,
                work,
            )? && res != id
            {
                return Ok(Some(res));
            }
            if let Some(cp) = cp {
                cx.rollback(cp)?;
                ws.sync_context(cx);
            }
        }
    }
    Ok(None)
}

/// Simplifies `(lhs * rhs)` where one factor has known trailing zero bits `tz > 0` by collapsing
/// the other factor modulo `2^(W - tz)`.
pub(crate) fn simplify_mul_mod_id(
    cx: &mut Context,
    id: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Result<Option<u32>, Error> {
    simplify_mul_mod_inner(cx, id, cfg, ws, work, true)
}

pub(crate) fn simplify_mul_mod_engine(
    cx: &mut Context,
    id: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
) -> Result<Option<u32>, Error> {
    simplify_mul_mod_inner(cx, id, cfg, ws, work, false)
}

fn simplify_mul_mod_inner(
    cx: &mut Context,
    id: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
    work: &mut u64,
    allow_rollback: bool,
) -> Result<Option<u32>, Error> {
    if *work >= cfg.max_work {
        return Ok(None);
    }
    let node = cx.node(id);
    if node.op != OpCode::Mul {
        return Ok(None);
    }
    let w = node.width;
    if !(2..=64).contains(&w) {
        return Ok(None);
    }
    for (shifted, other) in [(node.a, node.b), (node.b, node.a)] {
        if !matches!(cx.node(other).op, OpCode::Add | OpCode::Sub) {
            continue;
        }
        let tz = structural_live_bits(cx, shifted, 6).trailing_zeros() as u16;
        if tz == 0 || tz >= w {
            continue;
        }
        let valid_bits = w - tz;
        if let Some(new_other) =
            normalize_linear_mod_inner(cx, other, valid_bits, cfg, ws, work, allow_rollback)?
            && new_other != other
        {
            let prod = cx.c_bin(BinOp::Mul, shifted, new_other)?;
            let old_sz = dag_size_u32(cx, id, cfg.max_nodes as usize);
            if dag_size_u32(cx, prod, old_sz) < old_sz {
                return Ok(Some(prod));
            }
        }
    }
    Ok(None)
}

pub(crate) fn normalize_linear_id(
    cx: &mut Context,
    id: u32,
    cfg: &LinearConfig,
    ws: &mut LinearWorkspace,
) -> Result<(u32, u64), Error> {
    let mut work = 0u64;
    let w = cx.wid(id);
    if w == 0 || w > 64 || cx.is_const(id) {
        return Ok((id, work));
    }
    ws.sync_context(cx);
    // 1. Direct bit-position constant proof first (covers masks, peels, Reparam, MaskedSums).
    if let Some(v) = prove_linear_constant_u64(cx, id, cfg, ws, &mut work) {
        return Ok((cx.mk_const_u64(w, v)?, work));
    }
    // 2. `(lhs << tz) * rhs` modular reduction.
    if cx.node(id).op == OpCode::Mul
        && let Some(out) = simplify_mul_mod_id(cx, id, cfg, ws, &mut work)?
    {
        return Ok((out, work));
    }
    // 3. Bit-parallel arbitrary-mask linear MBA normalization.
    if let Some(out) = normalize_linear_mod_id(cx, id, w, cfg, ws, &mut work)? {
        return Ok((out, work));
    }
    // 4. Hidden-operand XOR completion (`xorsum`) followed by a single normalization/constant pass.
    if cfg.xorsum
        && work < cfg.max_work
        && let Some(completed) = complete_xorsum_id(cx, id, cfg, ws, &mut work)?
    {
        if let Some(v) = prove_linear_constant_u64(cx, completed, cfg, ws, &mut work) {
            return Ok((cx.mk_const_u64(w, v)?, work));
        }
        if let Some(out) = normalize_linear_mod_id(cx, completed, w, cfg, ws, &mut work)? {
            return Ok((out, work));
        }
        let old_sz = dag_size_u32(cx, id, cfg.max_nodes as usize);
        if dag_size_u32(cx, completed, old_sz) < old_sz {
            return Ok((completed, work));
        }
    }
    Ok((id, work))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ParseOptions;
    use crate::value::Width;

    /// `0x60 - (x & 31)` is `~(x & 31) + 0x61`: the bits above the mask are known 1, and with
    /// bit 5 of the constant they carry out of the chunk `[0, 6)` on their own. That carry is
    /// the constants', not the chunk's: eliminating the chunk must not take `2^6` off again.
    #[test]
    fn chunk_elimination_counts_a_carry_the_constants_make_once() {
        let engine = crate::engine::Engine::deobfuscate();
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        for src in [
            "let %0 = 0x60 - (x & 31); (%0 & y) + (%0 | y) - (%0 & 0x3f)",
            "let %0 = 0x1000000020 - (x & 31); (%0 & y) + (%0 | y) - (%0 & 0x3f)",
        ] {
            let orig = cx.parse(src, &o).unwrap();
            let out = engine.simplify(&mut cx, orig).unwrap();
            for (xv, yv) in [(0, 0), (5, 0x1234), (31, u64::MAX), (0x40, 7)] {
                let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                    let v = match k {
                        crate::SymbolKey::Str(s) if s.as_ref() == "x" => xv,
                        _ => yv,
                    };
                    Some(BitVec::wrapping_from_u64(w, v))
                });
                let vals = cx.eval(&[orig, out.expr], &env).unwrap();
                assert_eq!(vals[0], vals[1], "{src} at x={xv:#x}, y={yv:#x}");
            }
        }
    }

    /// A chain of sums each reading the one below is read to a bounded depth, not one stack
    /// frame set a link (1000 links overflowed a 16 MiB stack).
    #[test]
    fn a_long_chain_is_read_to_a_bounded_depth() {
        let mut src = String::from("let %0 = x ^ y;");
        for i in 1..1000 {
            src.push_str(&format!(" let %{i} = (%{p} + y) ^ %{p};", p = i - 1));
        }
        src.push_str(" %999 + y");
        let mut cx = Context::new();
        let orig = cx.parse(&src, &ParseOptions::width(Width::W64)).unwrap();
        let (mut cx, orig, out) = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn(move || {
                let mut ws = LinearWorkspace::new();
                let id = cx.id(orig).unwrap();
                let cfg = LinearConfig::default().with_xorsum(false);
                let mut work = 0;
                let out = normalize_linear_mod_engine(&mut cx, id, 64, &cfg, &mut ws, &mut work)
                    .unwrap()
                    .map_or(orig, |o| cx.handle(o));
                (cx, orig, out)
            })
            .unwrap()
            .join()
            .unwrap();
        for (xv, yv) in [(0, 1), (0x1234_5678, u64::MAX)] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let v = match k {
                    crate::SymbolKey::Str(s) if s.as_ref() == "x" => xv,
                    _ => yv,
                };
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[orig, out], &env).unwrap();
            assert_eq!(vals[0], vals[1], "x={xv:#x}, y={yv:#x}");
        }
    }

    /// A narrow sum unified with a wider registered word whose operands read the sum again
    /// (`zext<64>(e) - (x + 1 - zext<64>(e)) == e` mod `2^32`) must not recurse without bound.
    #[test]
    fn narrow_sum_unification_does_not_reenter_its_word() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let orig = cx
            .parse(
                "let %0 = zext<64>(trunc<32>(x) + 1); \
                 let %1 = (%0 - ((x + 1) - %0)) & y; \
                 let %2 = (%0 ^ y) & ((y | ~z) ^ (z & ~y) ^ (y ^ (z | (y & ~z))) \
                     ^ ((z ^ y) & (~y | z & y))); \
                 %1 + %2",
                &o,
            )
            .unwrap();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &LinearConfig::default(), &mut ws).unwrap();
        for (xv, yv, zv) in [
            (0, 0, 0),
            (u64::MAX, u64::MAX, u64::MAX),
            (0xffff_ffff, 0x8000_0000_ffff_0000, 0x0f0f),
            (0x1234_5678_ffff_fffe, 0xdead_beef_0000_0001, u64::MAX << 31),
        ] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let v = match k {
                    crate::SymbolKey::Str(s) if s.as_ref() == "x" => xv,
                    crate::SymbolKey::Str(s) if s.as_ref() == "y" => yv,
                    _ => zv,
                };
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[orig, out.expr], &env).unwrap();
            assert_eq!(
                vals[0], vals[1],
                "mismatch at x={xv:#x}, y={yv:#x}, z={zv:#x}"
            );
        }
    }

    #[test]
    fn classifier_charges_failed_walks_and_bounds_descent_before_the_first_leaf() {
        let mut cx = Context::new();
        let mut root = cx.symbol("x", Width::W32).unwrap();
        let mut visits = Vec::new();
        for depth in 1..=1024 {
            let y = cx.symbol(format!("y{depth}"), Width::W32).unwrap();
            root = cx.sub(y, root).unwrap();
            if depth == 16 || depth == 1024 {
                let mut work = 0;
                let cfg = LinearConfig::default().with_max_nodes(1);
                let mut ws = LinearWorkspace::new();
                assert_eq!(
                    prove_linear_constant_u64(&cx, root.index(), &cfg, &mut ws, &mut work),
                    None
                );
                assert!(work > 0 && work < 32);
                visits.push(work);
                assert!(!ws.const_memo.contains_key(&root.index()));
            }
        }
        assert_eq!(visits[0], visits[1]);
        let mut work = 0;
        let mut ws = LinearWorkspace::new();
        let cfg = LinearConfig::default().with_max_work(7);
        assert_eq!(
            prove_linear_constant_u64(&cx, root.index(), &cfg, &mut ws, &mut work),
            None
        );
        assert_eq!(work, 7);
        assert!(!ws.const_memo.contains_key(&root.index()));
    }

    #[test]
    fn masked_sum_candidates_respect_the_node_limit_before_expanding_a_shared_sum() {
        let mut cx = Context::new();
        let mut a = cx.symbol("x", Width::W32).unwrap();
        let mut b = cx.symbol("y", Width::W32).unwrap();
        for _ in 0..16 {
            (a, b) = (cx.sub(a, b).unwrap(), cx.add(a, b).unwrap());
        }
        let m = cx.symbol("mask", Width::W32).unwrap();
        let root = cx.and(a, m).unwrap();
        let cfg = LinearConfig::default()
            .with_max_nodes(1)
            .with_max_proof_depth(1);
        let mut work = 0;
        let mut ws = LinearWorkspace::new();
        assert_eq!(
            prove_linear_constant_u64(&cx, root.index(), &cfg, &mut ws, &mut work),
            None
        );
        assert!(work > 0 && work < 64, "{work}");
    }

    #[test]
    fn a_cut_classifier_can_retry_in_the_same_workspace() {
        let mut cx = Context::new();
        let root = cx
            .parse("(x & y) + (x | y) - x - y", &ParseOptions::width(Width::W8))
            .unwrap();
        let mut ws = LinearWorkspace::new();
        let cfg = LinearConfig::default().with_xorsum(false);
        let id = root.index();
        let mut work = 0;
        let mut polls = 0;
        assert_eq!(
            prove_linear_constant_with(&cx, id, &cfg, &mut ws, &mut work, &mut |_| {
                polls += 1;
                polls <= 6
            }),
            None
        );
        assert_eq!(work, 6);
        assert_eq!(
            decide_linear_const(&mut cx, root, &cfg, &mut ws).unwrap(),
            Some(BitVec::zero(Width::W8))
        );
    }

    #[test]
    fn scaled_terms_and_borrow_free_products_preserve_values() {
        for (width, source, expected) in [
            (
                Width::W64,
                "let k = 0x300000003; let a = x*3; let b = x*k; \
                 ((a | k) << 1) - b - k - (a ^ k)",
                0xffff_fffd_0000_0000,
            ),
            (
                Width::W8,
                "let a = x | 0xfe; let b = y*6; ((a-b) & 2) + ((b << 1) & 2)",
                0,
            ),
        ] {
            let mut cx = Context::new();
            let original = cx.parse(source, &ParseOptions::width(width)).unwrap();
            let normalized = normalize_linear(
                &mut cx,
                original,
                &LinearConfig::default(),
                &mut LinearWorkspace::new(),
            )
            .unwrap()
            .expr;
            let env = crate::FnEnv(|_: &crate::SymbolKey, w| Some(BitVec::one(w)));
            let values = cx.eval(&[original, normalized], &env).unwrap();
            assert_eq!(
                values,
                [BitVec::wrapping_from_u64(width, expected); 2],
                "{source}"
            );
        }
    }

    #[test]
    fn workspace_forgets_reused_node_indices_after_regrowth_or_fork() {
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let mut cx = Context::new();
        let w = Width::W8;
        let x = cx.symbol("x", w).unwrap();
        let y = cx.symbol("y", w).unwrap();
        let cp = cx.checkpoint();
        let mut fork = cx.fork();
        let zero = cx
            .parse("(x & y) + (x | y) - x - y", &ParseOptions::width(w))
            .unwrap();
        let zero_idx = zero.index();
        let replacement = |cx: &mut Context| {
            let mut e = x;
            while e.index() < zero_idx {
                e = cx.add(e, y).unwrap();
            }
            assert_eq!(e.index(), zero_idx);
            e
        };
        assert_eq!(
            decide_linear_const(&mut cx, zero, &cfg, &mut ws).unwrap(),
            Some(BitVec::zero(w))
        );
        let other = replacement(&mut fork);
        assert_eq!(
            decide_linear_const(&mut fork, other, &cfg, &mut ws).unwrap(),
            None
        );
        assert_eq!(
            decide_linear_const(&mut cx, zero, &cfg, &mut ws).unwrap(),
            Some(BitVec::zero(w))
        );
        cx.rollback(cp).unwrap();
        let other = replacement(&mut cx);
        assert_eq!(
            decide_linear_const(&mut cx, other, &cfg, &mut ws).unwrap(),
            None
        );
    }

    #[test]
    fn bitpos_proves_arbitrary_mask_constant_over_six_variables() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        // 6 distinct variables with distinct arbitrary masks, canceling bit-by-bit to a constant.
        let src = "\
            ((a & 0x0123456789abcdef) + (~a & 0x0123456789abcdef)) \
          + ((b & 0xfedcba9876543210) + (~b & 0xfedcba9876543210)) \
          + ((c & 0x5555555555555555) + (~c & 0x5555555555555555)) \
          + ((d & 0xaaaaaaaaaaaaaaaa) + (~d & 0xaaaaaaaaaaaaaaaa)) \
          + ((e & 0x0f0f0f0f0f0f0f0f) + (~e & 0x0f0f0f0f0f0f0f0f)) \
          + ((f & 0xf0f0f0f0f0f0f0f0) + (~f & 0xf0f0f0f0f0f0f0f0))";
        let expr = cx.parse(src, &o64).unwrap();
        let cfg = LinearConfig::default()
            .with_max_proof_leaves(6)
            .with_max_vars(6);
        let mut ws = LinearWorkspace::new();
        // Sum of 3 pairs of complementary full-word masks = 3 * 0xffff_ffff_ffff_ffff = -3.
        let c = decide_linear_const(&mut cx, expr, &cfg, &mut ws).unwrap();
        assert_eq!(
            c,
            Some(BitVec::wrapping_from_u64(Width::W64, (-3i64) as u64))
        );
        let norm = normalize_linear(&mut cx, expr, &cfg, &mut ws).unwrap();
        assert!(norm.changed);
        assert_eq!(
            cx.as_const(norm.expr).unwrap(),
            Some(BitVec::wrapping_from_u64(Width::W64, (-3i64) as u64))
        );
    }

    #[test]
    fn bitpos_constant_soundness_rejects_non_constant_and_reparam_works() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();

        // Non-constant with `(x & 1) * 2 - (x & 2)` must NOT be proved constant.
        let nc = cx.parse("(x & 1) * 2 - (x & 2)", &o64).unwrap();
        assert_eq!(
            decide_linear_const(&mut cx, nc, &cfg, &mut ws).unwrap(),
            None
        );

        // Reparametrization: `u = t + 0x1234`, `~u = -t - 0x1235`.
        let rep = cx
            .parse(
                "((t + 0x1234) & 0x00ff00ff00ff00ff) + ((0xffffffffffffedcb - t) & 0x00ff00ff00ff00ff)",
                &o64,
            )
            .unwrap();
        assert_eq!(
            decide_linear_const(&mut cx, rep, &cfg, &mut ws).unwrap(),
            Some(BitVec::wrapping_from_u64(Width::W64, 0x00ff00ff00ff00ff))
        );

        // MaskedSums: `u = -8 * n`, `~u = 8 * n - 1` under distinct masks.
        let ms = cx
            .parse(
                "((-8 * n) & 0x5555555555555555) + ((8 * n - 1) & 0x5555555555555555)",
                &o64,
            )
            .unwrap();
        assert_eq!(
            decide_linear_const(&mut cx, ms, &cfg, &mut ws).unwrap(),
            Some(BitVec::wrapping_from_u64(Width::W64, 0x5555555555555555))
        );

        // `decide_linear_equal` does not leak nodes into `cx`.
        let a = cx
            .parse("(x & 0xdeadbeef01234567) + (~x & 0xdeadbeef01234567)", &o64)
            .unwrap();
        let b = cx.parse("0xdeadbeef01234567", &o64).unwrap();
        let before = cx.len();
        assert!(decide_linear_equal(&mut cx, a, b, None, &cfg, &mut ws).unwrap());
        assert_eq!(cx.len(), before);
    }

    #[test]
    fn bitpos_xorsum_completes_hidden_operand_and_respects_cycle_guard() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();

        // Hidden-operand XOR completion: `q = zext<64>(trunc<32>(r))`, `p = (w & M) ^ C`,
        // `t = p ^ q`, `S = ~p` (disguised as masked linear MBA on low 32 bits).
        let src = "\
            let q = zext<64>(trunc<32>(r)); \
            let u = -((w ^ q)) + 0x36a251d5461cd0ef; \
            let p_core = (u & 0x7ff7edbefdf7bff6) ^ 0x528b692912c99d39; \
            let t = p_core ^ q; \
            let nq_masked = (~q) & 0xffffffff; \
            let s = (0xb03a620d8210f451 \
                     + (u & 0x8020102084009) * 0x6f8a11d26cc86edb \
                     + (u & 0x2d748496ed3622c6) * 0xef8a11d26cc86eda \
                     + (w ^ q) * 0x6f8a11d26cc86edb \
                     + (u & 0x5283692810c19d30) * 0xff8a11d26cc86edc) & 0xffffffff; \
            let x3 = 0xffffffff + t - nq_masked - 2 * (q & s); \
            0xfff000007c402b37 \
              + (x3 & 0x8008120102084009) * 0xfff800003e20159c \
              - (x3 ^ 0x7ff7edfefdf7bff6) \
              + ((~x3) & 0x7ff7edfefdf7bff6) * 0xfff800003e20159b \
              + (x3 ^ 0x8008120102084009) * 0xfff800003e20159a";
        let e = cx.parse(src, &o64).unwrap();
        let completed = complete_xorsum(&mut cx, e, &cfg, &mut ws).unwrap();
        assert_eq!(
            completed.and_then(|c| cx.as_const(c).ok().flatten()),
            Some(BitVec::wrapping_from_u64(Width::W64, 0x1_4028_15a6))
        );
        let ans = decide_linear_const(&mut cx, e, &cfg, &mut ws).unwrap();
        assert_eq!(
            ans,
            Some(BitVec::wrapping_from_u64(Width::W64, 0x1_4028_15a6))
        );

        // Cycle guard: already-completed product `t & q` beside another xor holding `q`.
        let cyc = cx
            .parse(
                "let q = r1 & 0xffff; let s1 = r2 << 16; let t1 = q ^ s1; \
                 let s2 = r3 << 16; let t2 = q ^ (~q ^ s2); (q & t1) + t2",
                &o64,
            )
            .unwrap();
        assert_eq!(complete_xorsum(&mut cx, cyc, &cfg, &mut ws).unwrap(), None);
    }

    #[test]
    fn bitpos_normalizes_scaled_bitwise_disjoint_slots_and_mul_mod() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();

        // 8-byte concat packed into 1 disjoint `BpSlot` with arbitrary constant masks.
        let concat_src = "\
            let x = concat(b7:8, concat(b6:8, concat(b5:8, concat(b4:8, \
                    concat(b3:8, concat(b2:8, concat(b1:8, b0:8))))))); \
            (x & 0xd45e8a06a619d390) - (~x & 0x2ba175f959e62c6f) * 0x764a54eb3b553b4a \
            - (x & 0x2ba175f959e62c6f) * 0x764a54eb3b553b4b + 0x4e1724930687e7a6";
        let e_cat = cx.parse(concat_src, &o64).unwrap();
        let out_cat = normalize_linear(&mut cx, e_cat, &cfg, &mut ws).unwrap();
        assert!(
            out_cat.changed,
            "expected 8-byte concat masked MBA to collapse"
        );

        // `mba_mul_mod`: `(x << 32) * (1 + ((y & 0xffffffff) + (~y & 0xffffffff) + 1) * 5)` -> `x << 32`.
        let mul_src = "(x << 32) * (1 + ((y & 0xffffffff) + (~y & 0xffffffff) + 1) * 5)";
        let e_mul = cx.parse(mul_src, &o64).unwrap();
        let out_mul = normalize_linear(&mut cx, e_mul, &cfg, &mut ws).unwrap();
        let want_mul = cx.parse("x << 32", &o64).unwrap();
        assert_eq!(out_mul.expr, want_mul);
    }

    #[test]
    fn wide_128_bit_extract_is_conservatively_all_bits_live() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();

        // Extracts out of >64-bit values (e.g. 128-bit wide mul / udiv) must stay all-bits-live
        // in `structural_live_bits` and never fold to 0 in `BpCtx::bp_var`.
        for src in [
            "let h = extract<64, 64>(zext<128>(x) * zext<128>(y)); \
             ((h | 0xf0f0000000000000) << 1) - (h & 0xffffffff00000000) - (h & 0xffffffff) + 1",
            "let h = extract<64, 64>(sext<128>(x) * sext<128>(y)); \
             (h ^ 0x5555555555555555) + ((h & 0x5555555555555555) << 1)",
            "let q = extract<0, 64>(udiv(zext<128>(x), zext<128>(y) | 1:128)); \
             (q | 0x0f0f0f0f0f0f0f0f) + (q & 0x0f0f0f0f0f0f0f0f)",
        ] {
            let e = cx.parse(src, &o64).unwrap();
            let out = normalize_linear(&mut cx, e, &cfg, &mut ws).unwrap();
            assert!(
                cx.as_const(out.expr).unwrap().is_none(),
                "128-bit extract MBA must not collapse to a constant: `{src}` -> `{}`",
                cx.display(out.expr)
            );
        }

        let hi = cx
            .parse("extract<64, 64>(zext<128>(x) * zext<128>(y))", &o64)
            .unwrap();
        assert_eq!(structural_live_bits(&cx, hi.index(), 8), u64::MAX);
        let hi_kb = structural_kb(&cx, hi.index(), 8);
        assert_eq!((hi_kb.zero, hi_kb.one), (0, 0));
        let lo = cx
            .parse("extract<0, 32>(zext<128>(x) * zext<128>(y))", &o64)
            .unwrap();
        assert_eq!(
            structural_live_bits(&cx, lo.index(), 8),
            u64::from(u32::MAX)
        );
    }

    #[test]
    fn add_chunk_post_mobius_elimination_cancels_multi_peer_swar_sums() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();

        // Two shifted affine peers `%1 = x + 0x8f<<32`, `%5 = x + 0x66<<40` whose 64-bit weights
        // sum to 0 (`c0 + c1 + c5 == 0 mod 2^64`) while leaving byte-lane residues at bytes 4 & 5.
        let src = "\
            let %1 = x + 0x8f00000000; \
            let %5 = x + 0x660000000000; \
            let %4 = zext<64>(y:32); \
            let %6 = x & %4; \
            let %7 = %5 & %4; \
            (%1 & %4) * 0xf4875ad04eead6d0 \
            + x * 0x45424bbaa8e64cf0 \
            + (%1 & 0xff00000000) * 0x19e97521c9e68e93 \
            + (%5 & 0xff0000000000) * 0xa0d43f238d33247b \
            + (%1 & %6) * 0x4800d9a5d7ba88e5 \
            + (%5 & 0x3fff00ffffffffff) * 0xa0d43f238d33247c \
            + (%1 & 0x3fffff00ffffffff) * 0x19e97521c9e68e94 \
            + %6 * 0x207039833c2e95d4 \
            + (%5 & x & %4) * 0x60389cc8d1b23207 \
            + (%1 & %7) * 0xcbc6a9932379fedb \
            + %7 * 0x77084baaa7ffd995 \
            + zext<64>(~y) \
            + 0xd7acf35300000000";
        let orig = cx.parse(src, &o64).unwrap();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert!(out.changed, "expected multi-peer AddChunk MBA to collapse");
        let new_sz = dag_size_u32(&cx, out.expr.index(), 256);
        assert!(
            new_sz <= 30,
            "expected compact bitwise splice, got {new_sz} nodes: {}",
            cx.display(out.expr)
        );
        assert_eq!(
            cx.meta[out.expr.index() as usize].ops & (1u128 << (OpCode::Mul as u8)),
            0,
            "expected zero Mul ops after AddChunk elimination: {}",
            cx.display(out.expr)
        );

        // Verify semantic equivalence across boundary and random inputs, plus `decide_linear_equal`.
        let mut s = 0x1234_5678_9abc_def1u64;
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        for (xv, yv) in [
            (0, 0),
            (u64::MAX, u64::MAX),
            (0x0000_00ff_ffff_ffff, 0xdead_beef),
            (0x00ff_ff00_0000_0000, 0x1234_5678),
        ]
        .into_iter()
        .chain((0..32).map(|_| (next(), next())))
        {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let v = if matches!(k, crate::SymbolKey::Str(s) if s.as_ref() == "x") {
                    xv
                } else {
                    yv
                };
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[orig, out.expr], &env).unwrap();
            assert_eq!(vals[0], vals[1], "mismatch at x={xv:#x}, y={yv:#x}");
        }
        assert!(
            decide_linear_equal(&mut cx, orig, out.expr, None, &cfg, &mut ws).unwrap(),
            "decide_linear_equal must prove AddChunk collapse"
        );
    }

    #[test]
    fn bitpos_unifies_negated_mul_rotl_slices_and_modular_non_constant() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();

        // 1. Negated-mul minus constant + narrowed mul + rotl/lshr alignment.
        let src = "\
            let %0 = rotl(v:64, 37); \
            let %1 = %0 ^ 0xbbcc501256c771ae; \
            let %2 = %1 >>u 8; \
            let %3 = %2 * 0x2469110b4082eb00; \
            let %7 = v >>u 27; \
            let %8 = %2 * 0xdb96eef4bf7d1500 - 225; \
            let %9 = (rotl(v, 29) ^ 0xbbcc501256c771) * 0x2469110b4082eb00; \
            (%3 & 0x00000000ffffffff) \
            + (%8 & 0x00000000ffffffff) \
            + ((%9 ^ 0xa3a8c5694c260000) >>u 13) \
            - ((%3 ^ 0xa3a8c5694c260000) >>u 13) \
            + (%7 & 0x7f) \
            - (%0 & 0x7f)";
        let orig = cx.parse(src, &o64).unwrap();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert!(
            cx.as_const(out.expr).unwrap() == Some(BitVec::wrapping_from_u64(Width::W64, 0xffff_ff1f)),
            "expected constant 0xffffff1f, got {}",
            cx.display(out.expr)
        );

        // 2. Modular non-constant normalization (`valid_bits = 9 < root_w = 32`):
        //    `(a ^ b) * 7 + (a & b) * 14 + (a | b) * 505 == 0` mod 512 (since `7 + 505 == 512`),
        //    leaving `(a & b) * 7`? Better: `(a ^ b) * 435 + (a & b) * 870 - (a | b) * 435 + (a ^ b) * 513`
        //    equiv `a ^ b` mod 512 (not constant!).
        let o32 = ParseOptions::width(Width::W32);
        let mod_src = "(a ^ b) * 435 + (a & b) * 870 - (a | b) * 435 + ((a ^ b) & 0x1ff) * 513";
        let mod_orig = cx.parse(mod_src, &o32).unwrap();
        let mod_out = normalize_linear_mod(&mut cx, mod_orig, 9, &cfg, &mut ws)
            .unwrap()
            .expect("expected modular non-constant collapse mod 2^9");
        assert!(cx.as_const(mod_out).unwrap().is_none());
        assert!(
            dag_size_u32(&cx, mod_out.index(), 64) < dag_size_u32(&cx, mod_orig.index(), 64),
            "expected strictly smaller modular expression, got {}",
            cx.display(mod_out)
        );
        for (av, bv) in [(0u64, 0u64), (0x1ff, 0x155), (0xdead_beef, 0x1234_5678)] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let v = if matches!(k, crate::SymbolKey::Str(s) if s.as_ref() == "a") {
                    av
                } else {
                    bv
                };
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[mod_orig, mod_out], &env).unwrap();
            assert_eq!(vals[0].limbs()[0] & 0x1ff, vals[1].limbs()[0] & 0x1ff);
        }
    }

    #[test]
    fn bitpos_collapses_6290313a_inner() {
        let mut cx = Context::new();
        let src = "let %0 = rotl(v539:64, 37); \
             let %1 = %0 ^ 0xbbcc501256c771ae; \
             let %2 = %1 >>u 8; \
             let %3 = %2 * 0x2469110b4082eb00; \
             let %4 = %3 & (%0 ^ 413); \
             let %5 = %4 ^ -212; \
             let %6 = ~%1; \
             let %7 = v539 >>u 27; \
             let %8 = %3 ^ 2847; \
             let %9 = %8 & 2943; \
             let %10 = %0 ^ 3761; \
             let %11 = ~%3; \
             let %12 = %1 & 2847; \
             (%5 & 2943) * 0x56b0000000000000 + (%2 << 60) + ((%0 & 1024) << 52) + (%6 & (%3 & 2816 ^ 2943)) * 0x7d58000000000000 + (%7 & 128) * 0x73b0000000000000 + (%3 & 2560) * 0x7258000000000000 + %9 * 0x5048000000000000 + %4 * 0x4e10000000000000 + (%1 & 96) * 0x4c80000000000000 + (%6 & 1152) * 0x1a70000000000000 + (%6 & (%3 ^ -225)) * 0x5c58000000000000 + ((%4 ^ 128) & 1152) * 0x7090000000000000 + (%9 | %1) * 0x39e8000000000000 + (%3 >>u 13 ^ 0xfffae2b9d4b59ecf) + (%0 ^ 1326) * 0x74a8000000000000 + (%3 ^ %7 & 1823 ^ 270) * 0x3220000000000000 + (%0 & 96 ^ 64) * 0x49a8000000000000 + %1 * 0x69c0000000000000 + %10 * 0x4e10000000000000 + (%3 ^ 5312) * 0x49a8000000000000 + (((rotl(v539, 29) ^ 0xbbcc501256c771) * 0x2469110b4082eb00 ^ 0xa3a8c5694c260000) >>u 13 << 1) - (%8 & %1 & 2943) * 0x5e88000000000000 - (%3 & (%1 & 3999 ^ 1152)) * 0x70b0000000000000 - (%10 & 2943) * 0x2b58000000000000 - (%3 & 2828) * 0xb90000000000000 - (%11 & (%6 & 383 ^ 415)) * 0x3f80000000000000 - %12 * 0xb90000000000000 - (%5 & 2847) * 0xb90000000000000 - (~%0 & 128) * 0xf8000000000000 - (%3 & 1024) * 0x690000000000000 - (%3 & %0 & 2816 ^ 256) * 0x7258000000000000 - (%3 ^ %12) * 0x2830000000000000 - (%3 ^ 8108) * 0x2b58000000000000 - zext<64>(trunc<32>(%1 & 7967) & trunc<32>(%11)) * 0x4258000000000000 + 0x1938000000000001";
        let orig = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert!(
            out.changed && dag_size_u32(&cx, out.expr.index(), 256) <= 32,
            "expected 6290313a inner sum to collapse, got changed={} size={} expr={}",
            out.changed,
            dag_size_u32(&cx, out.expr.index(), 256),
            cx.display(out.expr)
        );
    }

    #[test]
    fn bitpos_collapses_shifted_basis_rotl_mix() {
        // `rotl(a, 51)` mixed with `tz >= 51` terms over `a`, `a >>u 8`, and `(v & hi_mask) << 24`.
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let src = "let %0 = rotl(v, 37) ^ 0xbbcc501256c771ae; \
            let %1 = (%0 >>u 8) * 0x9ab1b336d91c3d00; \
            let %2 = zext<64>(extract<8, 32>(%0) * 0xd91c3d00); \
            let %3 = (%0 >>u 8) * 0x654e4cc926e3c300 - 225; \
            rotl(%1 ^ 0x123456789abcdef0, 51) + (%1 & 0x1fff) * 0x18000000000000 \
            + (%2 & 0x1fff) * 0x28000000000000 + (~%3 & 0x1fff) * 0x40000000000000 \
            + ((v & 0x8c00000000) << 24) * 0x3 - ((rotl(v, 37) << 51) & 0x8c00000000000000) * 0x3";
        let orig = cx.parse(src, &o64).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        let old_sz = dag_size_u32(&cx, orig.index(), 256);
        let new_sz = dag_size_u32(&cx, out.expr.index(), 256);
        assert!(
            out.changed && new_sz < old_sz,
            "expected shifted-basis rotl mix to shrink: changed={} {old_sz} -> {new_sz}, expr={}",
            out.changed,
            cx.display(out.expr)
        );
        for v in [0u64, 1, 0x123456789abcdef0, 0xdeadbeefcafebabe, u64::MAX] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let _ = k;
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[orig, out.expr], &env).unwrap();
            assert_eq!(vals[0], vals[1], "mismatch at v={v:#x}");
        }
    }

    #[test]
    fn bitpos_collapses_or_narrowed_select_repeel_and_3var_bool() {
        // `Or(_, 0xffff00ffffffffff)` narrows `valid_bits` to 48 so `(x ^ K1) + 0x66<<40`
        // re-peels against `(x ^ select(c, K1, K2)) + 0x66<<40` where byte 5 agrees in both arms,
        // and 3-variable factored `build_bool_wide` emits `a | (b ^ c)`.
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let src = "let %0 = extract<4, 1>(c); \
            let %1 = select(%0, 0x73d7d33a14252123:64, 0x73c1d33a14258123) ^ x; \
            let %2 = %1 + 0x660000000000; \
            let %3 = (x ^ 0x73d7d33a14252123) + 0x660000000000 | 0xffff00ffffffffff; \
            let %4 = (%2 & 0xff0000000000) | (x & 0xffff00ffffffffff); \
            (%2 & 0xff0000000000) * 3 - (%3 & 0xff0000000000) * 2 \
            + ((y | (x ^ %4)) & 0xff0000000000) + ((y & (x ^ %4)) & 0xff0000000000) \
            - ((y & (x ^ %4)) & 0xff0000000000)";
        let orig = cx.parse(src, &o64).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        let old_sz = dag_size_u32(&cx, orig.index(), 256);
        let new_sz = dag_size_u32(&cx, out.expr.index(), 256);
        assert!(
            out.changed && new_sz < old_sz,
            "expected Or-narrowed Select re-peel + 3-var bool to shrink: {old_sz} -> {new_sz}, expr={}",
            cx.display(out.expr)
        );
        for (xv, yv, cv) in [
            (0u64, 0u64, 0u64),
            (0x123456789abcdef0, 0x0fedcba987654321, 0),
            (0x123456789abcdef0, 0x0fedcba987654321, 16),
            (u64::MAX, 0x5555555555555555, 16),
        ] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let v = match k {
                    crate::SymbolKey::Str(s) if s.as_ref() == "x" => xv,
                    crate::SymbolKey::Str(s) if s.as_ref() == "y" => yv,
                    _ => cv,
                };
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[orig, out.expr], &env).unwrap();
            assert_eq!(vals[0], vals[1], "mismatch at ({xv:#x}, {yv:#x}, {cv:#x})");
        }
    }

    #[test]
    fn bitpos_collapses_add_and_xor_mod_low_and_select_shift() {
        // `(rotl(v, 53) + sel) * C + ((v >>u 11) & sel) * (-2*C) == ((v >>u 11) ^ sel) * C`
        // when `tz(C) >= 12` (so bits 53..63 of `rotl(v, 53)` are shifted out), and `Select`
        // inside `Xor` aligns cleanly via `term_align_shift` onto `((v >>u 11) ^ sel) << 11`.
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let src = "let %0 = extract<4, 1>(c); \
            let %1 = select(%0, 0xe7afa674284a4:64, 0xe783a674284b0); \
            let %2 = (v >>u 11) ^ %1; \
            let %3 = %2 << 11; \
            (rotl(v, 53) + %1) * 0x452421f831d83000 + ((v >>u 11) & %1) * 0x75b7bc0f9c4fa000 \
            + (%2 ^ 0x1fe000000000) * 0x4f64ec072a7f6800 \
            - %3 * 0x8a4843f063b06 - (%3 ^ 0xff000000000000) * 0x9ec9d80e54fed";
        let orig = cx.parse(src, &o64).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert_eq!(
            cx.as_const(out.expr).unwrap().and_then(|bv| bv.to_u64()),
            Some(0),
            "expected Add+And->Xor mod low + Select shift to cancel to 0, got {}",
            cx.display(out.expr)
        );
    }

    #[test]
    fn bitpos_collapses_and_const_shifted_extract_and_subword_chunk() {
        // 1. `((a & b) & extract<16, 32>(x)) & 0x58b70000` unifies with `extract<32, 32>(x) << 16`.
        let mut cx = Context::new();
        let o32 = ParseOptions::width(Width::W32);
        let src = "let %0 = trunc<32>(x:64); \
            let %1 = extract<32, 32>(x:64) << 16; \
            let %2 = ~%0 & y & %1 & 0x58b70000; \
            (%2) * 0x5a38e891 - (~%0 & y & extract<16, 32>(x:64) & 0x58b70000) * 0x5a38e891 + %0";
        let orig = cx.parse(src, &o32).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert!(
            out.changed && dag_size_u32(&cx, out.expr.index(), 64) <= 4,
            "expected shifted extract under And-const to cancel to trunc<32>(x), got {}",
            cx.display(out.expr)
        );
        for (xv, yv) in [(0u64, 0u64), (0x123456789abcdef0, 0xdeadbeef), (u64::MAX, 0x55555555)] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let v = match k {
                    crate::SymbolKey::Str(s) if s.as_ref() == "x" => xv,
                    _ => yv,
                };
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[orig, out.expr], &env).unwrap();
            assert_eq!(vals[0], vals[1]);
        }

        // 2. Sub-word `valid_bits = 32` clamps Subcase C `AddChunk` hi to 32 so `eliminate_add_chunks`
        //    collapses multi-peer 64-bit sums modulo `2^32`.
        let mut cx2 = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let src2 = "let %0 = (v ^ 0x1424a123) + 38400; \
            let %1 = (v ^ 0x1424a123) + 48; \
            (v & 0x7fff0000) + %0 * 0x55555555 + %1 * 0xaaaaaab0 - (v ^ 0x1424a123) * 5";
        let orig2 = cx2.parse(src2, &o64).unwrap();
        let mut ws2 = LinearWorkspace::new();
        let mut work = 0u64;
        let out2 = normalize_linear_mod_id(&mut cx2, orig2.index(), 32, &cfg, &mut ws2, &mut work)
            .unwrap()
            .expect("expected 32-bit mod AddChunk collapse");
        for v in [0u64, 1, 0x1424a123, 0xdeadbeefcafebabe, u64::MAX] {
            let env = crate::FnEnv(|_: &crate::SymbolKey, w| Some(BitVec::wrapping_from_u64(w, v)));
            let vals = cx2.eval(&[orig2, cx2.handle(out2)], &env).unwrap();
            assert_eq!(
                vals[0].to_u64().unwrap() & 0xffff_ffff,
                vals[1].to_u64().unwrap() & 0xffff_ffff
            );
        }
    }

    #[test]
    fn bitpos_commutes_high_add_through_low_xor_mask() {
        // `((x + 0xc0<<56) ^ 0x3fffffffffffffff) + 0xbfd9<<48 == (x ^ 0x3fffffffffffffff) + 0x7fd9<<48`
        // across all 64 bits.
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let src = "let %0 = x ^ 0x33d7d33a14252123; \
            let %1 = ((%0 + 0xc000000000000000) ^ 0x3fffffffffffffff) + 0xbfd9000000000000; \
            let %2 = (x ^ 0x0c282cc5ebdadedc) + 0x7fd9000000000000; \
            (%1 & 0xffff000000000000) * 0x3dfc767deccdeb23 - (%2 & 0xffff000000000000) * 0x3dfc767deccdeb23";
        let orig = cx.parse(src, &o64).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert_eq!(
            cx.as_const(out.expr).unwrap().and_then(|bv| bv.to_u64()),
            Some(0),
            "expected commuted high-add XOR peer to cancel to 0, got {}",
            cx.display(out.expr)
        );
    }

    #[test]
    fn bitpos_eliminates_byte_lane_carry_with_g_minus_one() {
        // `c1e1aa4ee8` inner sum: `9388*(%0&b6) + 9387*(~%0&b6) + 86*(%0&0x7f<<56) - 85*(%0&b7) + K`
        // collapses via `g_c = 9387 (≡ -85 mod 256)` to pure unit coefficients across bytes 6..7.
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let src = "let %0 = (v29 ^ 0x73ded33a1425e123) + 0x7c000000000000; \
            (%0 & 0xff000000000000) * 9388 + (v29 & 0xff000000000000 ^ 0x21000000000000) * 9387 \
            + (v29 & 0x7f00000000000000 ^ 0x7300000000000000) * 86 - (%0 & 0xff00000000000000) * 85 \
            + 0xb6d7000000000000";
        let orig = cx.parse(src, &o64).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert!(out.changed, "expected c1e1aa4ee8 inner sum to collapse");
        assert!(
            (cx.meta[out.expr.index() as usize].ops & (1u128 << (OpCode::Mul as u8))) == 0,
            "expected zero Mul ops after g-1 elimination, got {}",
            cx.display(out.expr)
        );
        for v in [0u64, 0x123456789abcdef0, 0x8080000000000000, u64::MAX] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                if matches!(k, crate::SymbolKey::Str(s) if s.as_ref() == "v29") {
                    Some(BitVec::wrapping_from_u64(w, v))
                } else {
                    None
                }
            });
            let vals = cx.eval(&[orig, out.expr], &env).unwrap();
            assert_eq!(vals[0], vals[1], "mismatch at v29={v:#x}");
        }
    }

    #[test]
    fn bitpos_collapses_shifted_add_and_nested_disjoint_or() {
        // `d501af59` core sum: `((%0 >>u 48) + 124 & 255) * 0x435d<<48` unified with
        // `%0 + 0x7c<<48` through nested disjoint `Or` and `g_c = 17244`.
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let src = "let %0 = select(extract<4, 1>(v5), 0x73ded33a1425e123:64, 0x73acd33a1424a123) ^ v516; \
            ((((%0 >>u 48) + 124 & 255) * 0x435d000000000000 \
              + (%0 + 0x660000000000 & 0xff0000000000 \
                 | ((%0 + 0x7c000000000000 & 0xff00000000000000) * 17244 \
                    | %0 + 0x8f00000000 & 0xff00000000)) \
              | (%0 & 0x7f7f7f7f) + 0x59371608 ^ v516 & 0x80808080) \
             - (%0 & 0xff000000000000) * 17244 \
             - (v516 & 0xff00000000000000 ^ 0x7300000000000000) * 91 \
             + 0x9070000000000000)";
        let orig = cx.parse(src, &o64).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert!(out.changed, "expected d501af59 core sum to collapse");
        assert!(
            (cx.meta[out.expr.index() as usize].ops & (1u128 << (OpCode::Mul as u8))) == 0,
            "expected zero Mul ops after collapse, got {}",
            cx.display(out.expr)
        );
        for (v5, v516) in [
            (0u64, 0u64),
            (0, 0x123456789abcdef0),
            (16, 0x123456789abcdef0),
            (16, 0xdeadbeefcafebabe),
        ] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let v = if matches!(k, crate::SymbolKey::Str(s) if s.as_ref() == "v5") {
                    v5
                } else {
                    v516
                };
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[orig, out.expr], &env).unwrap();
            assert_eq!(vals[0], vals[1], "mismatch at v5={v5} v516={v516:#x}");
        }
    }

    #[test]
    fn bitpos_linearizes_high_only_product_and_small_bit_xor() {
        // `83e6219f` middle sum: high-only product (`48 + 48 >= 64`) + 3-bit affine XOR-of-mul.
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);
        let src = "let %0 = extract<4, 1>(v32); \
            let %1 = select(%0, 0x73d7d33a14252123:64, 0x73c1d33a14258123) ^ v46; \
            let %2 = %1 + 0x27000000000000; \
            let %3 = (%2 & (select(%0, 0xc4000000000000:64, 0xd2000000000000) ^ v46) & 0xff000000000000) * 9362; \
            (v46 & 0x4200000000000000) * 37 + %3 + (v46 & 0xc00000000000000) * 27 \
            + (v46 & 0xb000000000000000) * 3 \
            + ~((%1 & 0x7f7f000000000000) + 0x3127000000000000 ^ %1 & 0x8080000000000000) \
              * (%3 - (((v46 & 0x2100000000000000) - (v46 & 0x1000000000000000)) * 30 ^ 0x2e00000000000000) * 0x4924924924924925 \
                 - (v46 & 0x3100000000000000 ^ 0x1000000000000000) * 36 + 0xadb6db6db6db6dc) \
            - (%2 & 0xff000000000000) * 0x4924924924924925 \
            - (v46 & 0x100000000000000) * 73 + 0x70db6db6db6db6db";
        let orig = cx.parse(src, &o64).unwrap();
        let cfg = LinearConfig::default();
        let mut ws = LinearWorkspace::new();
        let out = normalize_linear(&mut cx, orig, &cfg, &mut ws).unwrap();
        assert!(out.changed, "expected 83e6219f sum to collapse");
        assert!(
            (cx.meta[out.expr.index() as usize].ops & (1u128 << (OpCode::Mul as u8))) == 0,
            "expected zero Mul ops after high-only product + 3-bit affine collapse, got {}",
            cx.display(out.expr)
        );
        for (v32, v46) in [
            (0u64, 0u64),
            (0, 0x123456789abcdef0),
            (16, 0x123456789abcdef0),
            (16, 0xdeadbeefcafebabe),
            (16, u64::MAX),
        ] {
            let env = crate::FnEnv(|k: &crate::SymbolKey, w| {
                let v = if matches!(k, crate::SymbolKey::Str(s) if s.as_ref() == "v32") {
                    v32
                } else {
                    v46
                };
                Some(BitVec::wrapping_from_u64(w, v))
            });
            let vals = cx.eval(&[orig, out.expr], &env).unwrap();
            assert_eq!(vals[0], vals[1], "mismatch at v32={v32} v46={v46:#x}");
        }
    }

}
