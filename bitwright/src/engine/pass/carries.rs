//! The carries pass: exact width-polymorphic (`1..=512`) 3:2 carry-save and borrow-save
//! compressor networks fold directly to their linear sums across multi-operand `Add`/`Sub` bags
//! and cascaded Wallace/Dadda trees, and general carry/borrow networks (parallel-prefix adders
//! and subtractors, ripple chains, and mixed carry-save sums) over at most [`MAX_ATOMS`] atoms
//! become the affine form `c + Σ aᵢ·xᵢ` they compute when the native prover proves them equal.
//!
//! The region below a node is its `& | ^ ~` and constant left shifts down to atoms (constants
//! are leaves); it is read when a bitwise operator in it reads a shift (what carries are), or
//! when it is only shifts of one atom, `a << k = 2^k·a` exactly (one shift is its own form).
//! Otherwise, read as a function `f` of its atoms, the only affine form it can be is
//! `c = f(0, …, 0)`, `aᵢ = f(eᵢ) − c` (atom `i` 1, the others 0). The form
//! is compared with `f` at a fixed set of points (boundary values, points near the region's
//! constants, where a sum with one carries far, and seeded pseudo-random ones; a quarter of
//! them first), which rejects almost every region that is not affine, a truncated or miswired
//! prefix tree and the partial sums of a chain among them; it is costed against the region
//! before anything is proved, and only a form that would make the DAG smaller is proved. The
//! proof is of the region copied into a scratch context with a fresh symbol for each atom (an
//! identity over free symbols holds at any values of the atoms), by the native prover without
//! the engine's simplification (so no recursion into the engine), within an AIG-node cap and a
//! propagation cap and within what is left of the pass work. Only a proof commits: a network
//! that differs from the form at inputs the points miss is refuted, and one the prover does not
//! decide within its caps (a ripple chain of 48 bits or more) is left as it is, and so is every
//! region holding it.
//!
//! Below a `concat`, the region is instead read through slices: `+ − neg`, `concat`, `extract`,
//! `zext`, `sext` and `<u` as well, down to atoms of the `concat`'s own width. A sum split at a
//! boundary of any width, its two halves added apart and the carry between them written out
//! (`concat(extract<17, 47>(x) + extract<17, 47>(y) + zext<47>(c), trunc<17>(s))`, with `s` the
//! 18-bit sum of the low halves and `c` its top bit), is fitted, proved and becomes `x + y`.
//! Such a region is read only when it takes a slice and adds. The halves joined with a shift
//! instead (`(hi << k) | lo`, `+`, `^` or `-` for the `concat`, a constant `>>u` for a slice)
//! are read the same way where the plain reading fits nothing, and only when the region also
//! compares (the carry written `lo(s) <u lo(x)`). Atoms are of any width up to 64 bits, each
//! a symbol of its own width in the proof and resized to the node's in the form.
//!
//! A sum that fits no such form but holds carries written as comparisons of low digits is
//! handed to [`super::borrows`], which reads each carry as the high digits it completes; so is
//! the sum under a read of its low bits (`trunc<j>(s)`, `s & (2^j − 1)`, and `s << k`, which
//! reads the low `W − k`: a high limb on its way into a word), at those bits, which may be
//! few enough for a carry the whole sum is too wide for. Where that reads nothing, the value
//! (the low read, or what of the sum is not known to be 0) is looked for as a slice of a word
//! below it and proved ([`super::slices`]): the limb of a word some handler also computes
//! whole.
//!
//! A limb read as the slice of a node there already may leave the DAG one node larger (the
//! slice and its extension for one node freed): the limb code it frees is shared with the
//! other limbs, each of which frees it only once all are read, and what reads the slice
//! (a narrowing, a join of two slices) takes it away again.
//!
//! A right shift by a constant or a mask whose region is one value through `& | ^ ~ + − neg *`
//! and constant shifts (at least [`MIN_COUNT_REGION`] nodes, multiplying, or shifting right and
//! adding: how bits are counted in parallel) is compared at the same points with `popcnt`,
//! `ctz` and `clz` of that value, and becomes the one that agrees everywhere once the prover
//! proves it: the SWAR population count is `popcnt(x)`, and counted after a smear or a mask of
//! the trailing zeros, `clz(x)` or `ctz(x)`.

use super::slices::Read;
use super::{
    Counts, Fin, PassKind, Runner, Step, Stop, finish, finish_within, linear, worth_building,
};
use crate::engine::Exhausted;
use crate::engine::budget::Counter;
use crate::engine::oracle::{EqualityCaps, EqualityVerdict};
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, Error, SymbolKey};

/// The most atoms.
const MAX_ATOMS: usize = 6;

/// The fewest interior nodes of a region read as a bit count (a count spelled out is long; a
/// short region is no smaller than its count).
const MIN_COUNT_REGION: usize = 6;

/// The most region nodes (interior nodes, atoms and constants) examined per node.
const MAX_REGION: u32 = 256;

/// Points per evaluation: the fit's `1 + t` (all atoms 0, then each alone 1) and the filter's
/// samples after them.
const LANES: usize = 64;

/// The lanes evaluated first (the fit's and the first points): a region that fails the filter
/// there is not evaluated at the others.
const QUICK: usize = 16;

/// Lanes evaluated per unit of pass work: a node's 64 lanes are one tight loop (measured at
/// 5 ns a unit so counted, against 20 to 40 ns a unit of the other passes: the charge errs
/// high).
const LANES_PER_UNIT: u64 = 8;

/// The most AIG nodes a proof may build (then the prover answers `TooLarge`). A 64-bit
/// prefix subtractor against `x − y` takes 2,544.
pub(super) const MAX_AIG_NODES: usize = 1 << 16;

/// The most SAT propagations a proof may take: 3.4 times what the 64-bit prefix subtractor
/// against `x − y` takes (1,237,226; the adder 537,328), about 0.4 s. A ripple chain written
/// out is harder: the 40-bit adder takes about 3.2 M, and from 48 bits on it is past the cap.
const PROPAGATIONS: u64 = 1 << 22;

/// Units of pass work charged per SAT propagation: what one costs in units of the other
/// passes' work (measured on the prefix adders and subtractors of 8 to 64 bits: 85 to 100 ns a
/// propagation, blasting and encoding included, against 20 to 40 ns a unit of the linear pass
/// and of this one with its proofs so charged). An AIG node built costs one unit.
const PROPAGATION_RATE: u64 = 4;

/// The region's constants that get points of their own, at most: `c`, `−c`, `c + 1` and `~c`,
/// near which a sum with `c` carries far (none of the other points need be).
const MAX_CONSTS: usize = 4;

/// The fewest bits of a value made with `|`, `^` or `concat` that is looked for as limbs joined
/// into their word (see [`super::slices`]).
const MIN_JOIN: u16 = 8;

/// The walk's and evaluation's buffers, kept by the runner and reused, and what the call's
/// proofs left undecided.
#[derive(Default)]
pub(crate) struct Scratch {
    /// Per region node reached: its row in `rows` once rows are assigned (atoms first, in the
    /// canonical order, then the interior nodes in post-order).
    seen: Counts,
    stack: Vec<(u32, bool)>,
    /// The interior nodes, operands first.
    order: Vec<u32>,
    atoms: Vec<u32>,
    /// Per atom, in `atoms`' order, the bits its facts say are 0 (see [`known_zeros`]): the
    /// points and the proof hold them at 0. Empty where no atom has any.
    zero: Vec<u64>,
    /// The region's constants but 0 and all-ones, sorted, at most [`MAX_CONSTS`].
    consts: Vec<u64>,
    /// `LANES` values per row.
    rows: Vec<u64>,
    /// Nodes whose proof was not decided within the pass's caps: a region holding one is larger
    /// still, and is not read.
    undecided: IdMap<u32, ()>,
    /// Values no slice of a word below them was proved equal to (see [`super::slices`]): not
    /// asked again in the call.
    pub(super) unfit: IdMap<u32, ()>,
    /// Values for which a word that is no node agrees at the samples, left to the late stage
    /// of the rounds (see [`super::slices`]): not looked at again before it.
    pub(super) waiting: IdMap<u32, ()>,
    /// The slice proofs of the call that were proved, and those left undecided at their caps:
    /// of the reads the limbs are first looked for at, and of the others (see
    /// [`super::slices::Read`]).
    pub(super) fits: [(u32, u32); 2],
    /// The sums and comparisons the slice proofs left undecided had of their own: the limb
    /// code a question is not asked about again (see [`super::slices`]).
    pub(super) hard: IdMap<u32, ()>,
    /// The shapes of the questions left undecided (see [`super::slices`]).
    pub(super) shapes: IdMap<u64, ()>,
    /// The products a slice proof could not take for fresh symbols (see [`super::slices`]).
    pub(super) uncut: IdMap<u32, ()>,
}

fn interior(cx: &Context, i: u32) -> bool {
    let n = cx.node(i);
    match n.op {
        OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not => true,
        OpCode::Shl => cx.is_const(n.b),
        _ => false,
    }
}

/// How a region is read: through bitwise operators and left shifts (carry networks), through
/// additive + bitwise/shifted networks at `<= 64` bits ([`Mode::Mixed`]), through slices as
/// well (below a `concat`), or as a function of one value through arithmetic and shifts both
/// ways (bit counts).
#[derive(Copy, Clone, PartialEq, Eq)]
enum Mode {
    Bitwise,
    Mixed,
    Slices,
    Counts,
}

/// Whether `cv` is `±2^k` (`k >= 1`), i.e., a non-unit power-of-two carry scale.
fn is_pow2_carry_scale(cv: &BitVec) -> bool {
    if cv.is_zero() || cv.bit(0) == Some(true) {
        return false;
    }
    if crate::facts::known::count_ones(cv) == 1 {
        return true;
    }
    let neg = BitVec::un_unchecked(UnOp::Neg, cv);
    crate::facts::known::count_ones(&neg) == 1
}

/// Whether `i` is interior to a mixed additive + bitwise carry region of at most 64 bits.
fn mixed(cx: &Context, i: u32) -> bool {
    let n = cx.node(i);
    if n.width > 64 {
        return false;
    }
    match n.op {
        OpCode::Add | OpCode::Sub | OpCode::Neg => true,
        OpCode::Mul => cx
            .const_val(n.a)
            .or_else(|| cx.const_val(n.b))
            .is_some_and(|cv| is_pow2_carry_scale(&cv)),
        _ => interior(cx, i),
    }
}

/// Whether `i` is interior to a region read as a bit count: `& | ^ ~ + − neg *` and shifts by
/// constants, of at most 64 bits.
fn counted(cx: &Context, i: u32) -> bool {
    let n = cx.node(i);
    match n.op {
        OpCode::Shl | OpCode::LShr | OpCode::AShr => cx.is_const(n.b) && cx.wid(i) <= 64,
        OpCode::And
        | OpCode::Or
        | OpCode::Xor
        | OpCode::Not
        | OpCode::Add
        | OpCode::Sub
        | OpCode::Neg
        | OpCode::Mul => cx.wid(i) <= 64,
        _ => false,
    }
}

/// Whether `i` is interior to a region read through slices (below a `concat`): the bitwise
/// region's operators, and `+ − neg`, `concat`, `extract`, `zext`, `sext` and `<u` of at most
/// 64 bits, whose values a lane holds.
fn sliced(cx: &Context, i: u32) -> bool {
    let n = cx.node(i);
    let small = |j: u32| cx.wid(j) <= 64;
    match n.op {
        OpCode::Add
        | OpCode::Sub
        | OpCode::Neg
        | OpCode::Concat
        | OpCode::Extract
        | OpCode::Zext
        | OpCode::Sext => small(i) && small(n.a),
        OpCode::Ult => small(n.a),
        OpCode::LShr => small(i) && cx.is_const(n.b),
        _ => interior(cx, i),
    }
}

/// The region below `n` into `s.order`, `s.atoms` and `s.consts`: whether it is within the
/// caps, holds no node left undecided, and either a bitwise operator reads a shift or it is
/// only shifts of an atom, and which of the two (only shifts: a chain); with the nodes
/// reached. Otherwise it is a bitwise function
/// (which the bitwise pass decides) or one shifted, `g << k`, affine only when `g` is an atom's
/// complement or a constant (forms the other passes give) or when only its lowest bit is kept
/// (`k = W − 1`, where the form is no smaller than a minimal `g << k`).
///
/// In [`Mode::Slices`], the region is read through [`sliced`] nodes instead, down to atoms of
/// at most 64 bits, and fits when it both takes a slice (an `extract`, a constant `>>u`) and
/// adds (`+ −` or `<u`, a carry written out), and where its halves are joined without a
/// `concat` also compares; never a chain. In [`Mode::Counts`], through [`counted`] nodes
/// down to one atom of `n`'s width, and fits when it multiplies, or shifts right and adds (how
/// bits are counted in parallel), over at least [`MIN_COUNT_REGION`] nodes.
fn walk(cx: &Context, n: u32, s: &mut Scratch, mode: Mode) -> (bool, bool, u32) {
    let slices = mode == Mode::Slices;
    let joined = slices && cx.node(n).op != OpCode::Concat;
    s.seen.begin(cx.len());
    s.order.clear();
    s.atoms.clear();
    s.zero.clear();
    s.consts.clear();
    s.stack.clear();
    s.stack.push((n, false));
    let mut reached = 0u32;
    let (mut carried, mut bitwise) = (false, false);
    let (mut sliced_any, mut added, mut compared) = (false, false, false);
    let (mut multiplied, mut lowered) = (false, false);
    let w = cx.wid(n);
    while let Some((i, expanded)) = s.stack.pop() {
        if expanded {
            s.order.push(i);
            continue;
        }
        if s.seen.get(i).is_some() {
            continue;
        }
        s.seen.set(i, u32::MAX);
        reached += 1;
        if reached > MAX_REGION {
            return (false, false, reached);
        }
        if let Some(v) = cx.const_val(i) {
            if !v.is_zero() && !v.is_ones() {
                s.consts.push(v.limbs()[0]);
            }
            continue;
        }
        if !(match mode {
            Mode::Slices => sliced(cx, i),
            Mode::Counts => counted(cx, i),
            Mode::Mixed => mixed(cx, i),
            Mode::Bitwise => interior(cx, i),
        }) {
            s.atoms.push(i);
            let most = match mode {
                Mode::Counts => 1,
                Mode::Slices => 3,
                Mode::Bitwise | Mode::Mixed => MAX_ATOMS,
            };
            if s.atoms.len() > most
                || ((slices || mode == Mode::Mixed) && cx.wid(i) > 64)
                || (mode == Mode::Counts && cx.wid(i) != w)
            {
                return (false, false, reached);
            }
            continue;
        }
        if s.undecided.contains_key(&i) {
            return (false, false, reached);
        }
        s.stack.push((i, true));
        let node = cx.node(i);
        if mode == Mode::Counts {
            multiplied |= node.op == OpCode::Mul;
            lowered |= matches!(node.op, OpCode::LShr | OpCode::AShr);
            added |= matches!(node.op, OpCode::Add | OpCode::Sub);
            if matches!(node.op, OpCode::Shl | OpCode::LShr | OpCode::AShr) {
                s.stack.push((node.a, false));
            } else {
                for c in node.children() {
                    s.stack.push((c, false));
                }
            }
        } else if slices {
            sliced_any |= matches!(node.op, OpCode::Extract | OpCode::LShr);
            added |= matches!(node.op, OpCode::Add | OpCode::Sub | OpCode::Ult);
            compared |= node.op == OpCode::Ult;
            for c in node.children() {
                s.stack.push((c, false));
            }
        } else if mode == Mode::Mixed {
            added |= matches!(node.op, OpCode::Add | OpCode::Sub);
            if node.op == OpCode::Shl {
                let a_op = cx.node(node.a).op;
                carried |= matches!(a_op, OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not);
                s.stack.push((node.a, false));
            } else if node.op == OpCode::Mul {
                let (x, c_id) = if cx.is_const(node.b) {
                    (node.a, node.b)
                } else {
                    (node.b, node.a)
                };
                let even = cx.const_val(c_id).is_some_and(|v| v.limbs()[0] & 1 == 0);
                let x_op = cx.node(x).op;
                carried |=
                    even && matches!(x_op, OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not);
                s.stack.push((x, false));
            } else {
                let is_bw = matches!(
                    node.op,
                    OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not
                );
                bitwise |= is_bw;
                for c in node.children() {
                    if is_bw {
                        carried |= cx.node(c).op == OpCode::Shl && interior(cx, c);
                    }
                    s.stack.push((c, false));
                }
            }
        } else if node.op == OpCode::Shl {
            s.stack.push((node.a, false));
        } else {
            bitwise = true;
            for c in node.children() {
                carried |= cx.node(c).op == OpCode::Shl && interior(cx, c);
                s.stack.push((c, false));
            }
        }
    }
    s.consts.sort_unstable();
    s.consts.dedup();
    s.consts.truncate(MAX_CONSTS);
    if slices {
        let fits = sliced_any && added && (compared || !joined) && !s.atoms.is_empty();
        return (fits, false, reached);
    }
    if mode == Mode::Mixed {
        let fits = added && bitwise && carried && !s.atoms.is_empty();
        return (fits, false, reached);
    }
    if mode == Mode::Counts {
        let fits = s.atoms.len() == 1
            && s.order.len() >= MIN_COUNT_REGION
            && (multiplied || (lowered && added));
        return (fits, false, reached);
    }
    (
        (carried || !bitwise) && !s.atoms.is_empty(),
        !bitwise,
        reached,
    )
}

/// splitmix64.
fn mix(z: u64) -> u64 {
    let mut z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Atom `j`'s value (of `t` atoms) in lane `k`: lane 0 all atoms 0, lane `1 + j` atom `j` 1 and
/// the others 0 (the fit), then the boundary values 0, 1, all-ones, the sign bit and all-ones
/// without it (a grid of them over two atoms or three), then the points near each of the
/// region's constants `consts` (`c`, `−c`, `c + 1`, `~c` on one atom, the others 0, where a
/// sum with `c` carries far), then seeded pseudo-random values, plain, sparse (the conjunction
/// of two) and dense (the disjunction of two), so long runs of ones and of zeros (long carries
/// and borrows) are among them.
fn lane_value(t: usize, j: usize, k: usize, mask: u64, consts: &[u64]) -> u64 {
    if k <= t {
        return u64::from(k == j + 1);
    }
    let m = k - t - 1;
    let sign = (mask >> 1) + 1;
    let boundary = [0, 1, mask, sign, mask >> 1];
    let grid = if t == 1 { 5 } else { 25 };
    if m < grid {
        let digit = match j {
            0 => m % 5,
            1 => m / 5,
            2 => (m % 5 + m / 5) % 5,
            _ => (m % 5 + (j - 1) * (m / 5) + j) % 5,
        };
        return boundary[digit];
    }
    let q = m - grid;
    if q < 4 * consts.len() {
        let c = consts[q / 4];
        let v = [c, c.wrapping_neg(), c.wrapping_add(1), !c][q % 4] & mask;
        return if j == q % t { v } else { 0 };
    }
    let seed = (k as u64) << 8 | j as u64;
    let (a, b) = (mix(seed), mix(seed ^ 0x5555_0000));
    (match m % 3 {
        0 => a,
        1 => a & b,
        _ => a | b,
    }) & mask
}

/// Evaluates the region (left by [`walk`]) at `lanes`, the rows assigned and sized when they
/// start at 0 (atoms in `s.atoms`' order): the root's values are the last row.
fn evaluate(cx: &Context, s: &mut Scratch, lanes: core::ops::Range<usize>) {
    let t = s.atoms.len();
    if lanes.start == 0 {
        s.rows.clear();
        s.rows.resize((t + s.order.len()) * LANES, 0);
        for (j, &a) in s.atoms.iter().enumerate() {
            s.seen.set(a, j as u32);
        }
        for (row, &i) in s.order.iter().enumerate() {
            s.seen.set(i, (t + row) as u32);
        }
    }
    for j in 0..t {
        // An atom's values are of its own width: a region read through slices mixes them.
        let own = u64::MAX >> (64 - u64::from(cx.wid(s.atoms[j])));
        let open = !s.zero.get(j).copied().unwrap_or(0);
        for k in lanes.clone() {
            s.rows[j * LANES + k] = lane_value(t, j, k, own, &s.consts) & open;
        }
    }
    for (row, &i) in s.order.iter().enumerate() {
        let row = t + row;
        let n = cx.node(i);
        // The node's own width: a region read through slices mixes them.
        let bits = u64::from(n.width);
        let mask = u64::MAX >> (64 - bits);
        let (done, rest) = s.rows.split_at_mut(row * LANES);
        let out = &mut rest[lanes.clone()];
        // An operand's values: its row, or a constant (lane-independent).
        let operand = |x: u32| -> Result<&[u64], u64> {
            match cx.const_val(x) {
                Some(v) => Err(v.limbs()[0]),
                None => {
                    let r = s.seen.get(x).unwrap_or(0) as usize * LANES;
                    Ok(&done[r + lanes.start..r + lanes.end])
                }
            }
        };
        match n.op {
            OpCode::Not => match operand(n.a) {
                Ok(a) => out.iter_mut().zip(a).for_each(|(o, &x)| *o = !x & mask),
                Err(c) => out.fill(!c & mask),
            },
            OpCode::Shl => {
                let c = cx.const_val(n.b).map_or(bits, |v| v.limbs()[0]);
                match operand(n.a) {
                    Ok(a) if c < bits => out
                        .iter_mut()
                        .zip(a)
                        .for_each(|(o, &x)| *o = (x << c) & mask),
                    Err(x) if c < bits => out.fill((x << c) & mask),
                    _ => out.fill(0),
                }
            }
            OpCode::Add
            | OpCode::Sub
            | OpCode::Neg
            | OpCode::Mul
            | OpCode::LShr
            | OpCode::AShr
            | OpCode::Concat
            | OpCode::Extract
            | OpCode::Zext
            | OpCode::Sext
            | OpCode::Ult => {
                let at = |x: u32, k: usize| match operand(x) {
                    Ok(a) => a[k - lanes.start],
                    Err(c) => c,
                };
                let wa = u64::from(cx.wid(n.a));
                for k in lanes.clone() {
                    let x = at(n.a, k);
                    let v = match n.op {
                        OpCode::Add => x.wrapping_add(at(n.b, k)),
                        OpCode::Sub => x.wrapping_sub(at(n.b, k)),
                        OpCode::Neg => x.wrapping_neg(),
                        OpCode::Mul => x.wrapping_mul(at(n.b, k)),
                        OpCode::LShr => {
                            let c = at(n.b, k);
                            if c >= bits { 0 } else { x >> c }
                        }
                        OpCode::AShr => {
                            // The value read as signed at its width, shifted by at most W - 1.
                            let signed = ((x << (64 - bits)) as i64) >> (64 - bits);
                            (signed >> at(n.b, k).min(bits - 1)) as u64
                        }
                        // The low part is narrower than the 64 bits of the whole.
                        OpCode::Concat => (x << cx.wid(n.b)) | at(n.b, k),
                        OpCode::Extract => x >> n.b,
                        OpCode::Sext if x >> (wa - 1) & 1 == 1 => x | !(u64::MAX >> (64 - wa)),
                        OpCode::Ult => u64::from(x < at(n.b, k)),
                        _ => x,
                    };
                    out[k - lanes.start] = v & mask;
                }
            }
            op => {
                let f: fn(u64, u64) -> u64 = match op {
                    OpCode::And => |x, y| x & y,
                    OpCode::Or => |x, y| x | y,
                    _ => |x, y| x ^ y,
                };
                match (operand(n.a), operand(n.b)) {
                    (Ok(a), Ok(b)) => out
                        .iter_mut()
                        .zip(a.iter().zip(b))
                        .for_each(|(o, (&x, &y))| *o = f(x, y)),
                    (Ok(a), Err(c)) | (Err(c), Ok(a)) => {
                        out.iter_mut().zip(a).for_each(|(o, &x)| *o = f(x, c));
                    }
                    (Err(x), Err(y)) => out.fill(f(x, y) & mask),
                }
            }
        }
    }
}

fn count<'x>(r: &'x mut Runner<'_, '_>) -> &'x mut crate::engine::PassCounts {
    r.stats.passes.entry(PassKind::Carries.name()).or_default()
}

/// What the prover said about the region and the form.
enum Verdict {
    Proved,
    /// Not proved: refuted, or not decided within the pass's own caps (the same under any
    /// budget).
    No,
    /// Not decided for lack of pass work: not started, or stopped by what was left.
    Unpaid,
}

/// `a` at `to` bits: truncated, or zero-extended.
fn resized(cx: &mut Context, a: u32, to: u16) -> Result<u32, Error> {
    match cx.wid(a) {
        w if w > to => cx.c_extract(a, 0, to),
        w if w < to => cx.c_zext(a, to),
        _ => Ok(a),
    }
}

/// The region (left by [`walk`] and [`evaluate`]) and the form `konst + Σ coeffs[j]·atom j`
/// built in `scx`, atom `j` the fresh symbol `j`.
/// What a region is proved equal to.
#[derive(Clone, Copy)]
enum Target<'a> {
    /// `konst + Σ coeffs[j]·atom j`.
    Affine(u64, &'a [u64]),
    /// A bit count of the one atom.
    Count(UnOp),
}

fn copy(
    cx: &Context,
    s: &Scratch,
    scx: &mut Context,
    w: crate::Width,
    target: Target<'_>,
) -> Result<(u32, u32), Error> {
    let mut map: Vec<u32> = Vec::with_capacity(s.atoms.len() + s.order.len());
    for (j, &a) in s.atoms.iter().enumerate() {
        let e = scx.symbol(SymbolKey::from(j as u64), cx.width_of(a))?;
        let mut x = scx.id(e)?;
        // The bits the atom's facts say are 0 are 0 here too: the identity is proved where
        // the facts hold, which is everywhere the atom is.
        if let Some(&z) = s.zero.get(j).filter(|&&z| z != 0) {
            let open = scx.mk_const(&BitVec::wrapping_from_u64(cx.width_of(a), !z))?;
            x = scx.c_bin(BinOp::And, x, open)?;
        }
        map.push(x);
    }
    let operand = |scx: &mut Context, map: &[u32], x: u32| -> Result<u32, Error> {
        match cx.const_val(x) {
            Some(v) => scx.mk_const(&v),
            None => Ok(map[s.seen.get(x).unwrap_or(0) as usize]),
        }
    };
    for &i in &s.order {
        let node = cx.node(i);
        let a = operand(scx, &map, node.a)?;
        let e = match node.op {
            OpCode::Not => scx.c_un(UnOp::Not, a)?,
            OpCode::Neg => scx.c_un(UnOp::Neg, a)?,
            OpCode::Extract => scx.c_extract(a, node.b as u16, node.width)?,
            OpCode::Zext => scx.c_zext(a, node.width)?,
            OpCode::Sext => scx.c_sext(a, node.width)?,
            op => {
                let b = operand(scx, &map, node.b)?;
                match op {
                    OpCode::Concat => scx.c_concat(a, b)?,
                    OpCode::Ult => scx.c_cmp(CmpOp::Ult, a, b)?,
                    op => {
                        let bop = match op {
                            OpCode::And => BinOp::And,
                            OpCode::Or => BinOp::Or,
                            OpCode::Xor => BinOp::Xor,
                            OpCode::Add => BinOp::Add,
                            OpCode::Sub => BinOp::Sub,
                            OpCode::Mul => BinOp::Mul,
                            OpCode::LShr => BinOp::LShr,
                            OpCode::AShr => BinOp::AShr,
                            _ => BinOp::Shl,
                        };
                        scx.c_bin(bop, a, b)?
                    }
                }
            }
        };
        map.push(e);
    }
    let lhs = *map.last().unwrap_or(&0);
    let rhs = match target {
        Target::Count(op) => scx.c_un(op, map[0])?,
        Target::Affine(konst, coeffs) => {
            let mut rhs = scx.mk_const(&BitVec::wrapping_from_u64(w, konst))?;
            for (j, &k) in coeffs.iter().enumerate() {
                if k != 0 {
                    let k = scx.mk_const(&BitVec::wrapping_from_u64(w, k))?;
                    let x = resized(scx, map[j], w.bits())?;
                    let term = scx.c_bin(BinOp::Mul, x, k)?;
                    rhs = scx.c_bin(BinOp::Add, rhs, term)?;
                }
            }
            rhs
        }
    };
    Ok((lhs, rhs))
}

/// Whether the region of `n` (left by [`walk`] and [`evaluate`]) equals `konst + Σ coeffs[j]·atom
/// j`, by the native prover over a scratch copy with a fresh symbol per atom: within the pass's
/// caps and what is left of the pass work, and charged its AIG nodes and [`PROPAGATION_RATE`] per
/// propagation.
fn proved(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    n: u32,
    target: Target<'_>,
) -> Result<Verdict, Stop> {
    let left = r.meter.left_in(|b| b.pass_work);
    let propagations =
        PROPAGATIONS.min(left.saturating_sub(MAX_AIG_NODES as u64) / PROPAGATION_RATE);
    if propagations == 0 {
        return Ok(Verdict::Unpaid);
    }
    count(r).proofs += 1;
    let w = cx.width_of(n);
    let mut scx = Context::new();
    let (lhs, rhs) = copy(cx, &r.carries, &mut scx, w, target).map_err(Stop::Error)?;
    let caps = EqualityCaps {
        samples: 0,
        max_nodes: MAX_AIG_NODES,
        max_propagations: propagations,
    };
    let (lhs, rhs) = (scx.handle(lhs), scx.handle(rhs));
    let out = (crate::circuit_equality())(&mut scx, lhs, rhs, &caps).map_err(Stop::Error)?;
    let nodes = out.nodes;
    let cost = (nodes as u64)
        .saturating_add(out.propagations.saturating_mul(PROPAGATION_RATE))
        .min(left);
    r.meter.charge(Counter::PassWork, cost)?;
    let c = count(r);
    Ok(match out.verdict {
        EqualityVerdict::Proved => {
            c.proved += 1;
            Verdict::Proved
        }
        EqualityVerdict::Refuted => {
            c.refuted += 1;
            Verdict::No
        }
        // Stopped short of the pass's own cap: more pass work may decide it.
        EqualityVerdict::Budget if propagations < PROPAGATIONS => {
            c.unknown += 1;
            Verdict::Unpaid
        }
        EqualityVerdict::Budget | EqualityVerdict::Unknown => {
            c.unknown += 1;
            r.carries.undecided.insert(n, ());
            Verdict::No
        }
    })
}

/// The bits of each atom (left by [`walk`], in its order) that its facts say are 0, into
/// `zero`, and what that relied on. An atom whose lowest bit is known 0 is read whole: the
/// fit's point for it is 1.
fn known_zeros(r: &mut Runner<'_, '_>, cx: &mut Context) -> Result<Fin, Stop> {
    let mut fin = Fin::FINAL;
    let mut zero = core::mem::take(&mut r.carries.zero);
    zero.clear();
    for j in 0..r.carries.atoms.len() {
        let (known, f) = super::known_words(r, cx, r.carries.atoms[j])?;
        let z = known.map_or(0, |[z, _]| z);
        if z & 1 != 0 {
            zero.push(0);
            continue;
        }
        if z != 0 || !f.done {
            fin = fin.and(f);
        }
        zero.push(z);
    }
    if zero.iter().all(|&z| z == 0) {
        zero.clear();
    }
    r.carries.zero = zero;
    Ok(fin)
}

/// The affine form the region (left by [`walk`]) can only be, `konst + Σ coeffs[j]·atom j`,
/// and what it relies on; `None` otherwise. For limbs joined by a `concat` (`facts`), where
/// no form agrees with the region at every point, the points are taken again with the bits
/// the atoms' facts say are 0 held at 0 (see [`known_zeros`]), and the proof then holds them
/// at 0 too: limbs the facts have folded (the term of a limb they know is 0 gone) are read as
/// the word they are where they hold. The high limb of `(x << 3) + y` with the top digit of
/// `x` known 0 adds no `x` at all, which is `(x << 3) + y` only there. A region that is a
/// form everywhere is read as before, without the facts. (Other regions are not: an XOR of
/// values with no bit in common, their sum under the facts, is the bitwise passes'.)
fn fit(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    mask: u64,
    facts: bool,
) -> Result<Option<(u64, Vec<u64>, Fin)>, Stop> {
    r.carries.zero.clear();
    if let Some((konst, coeffs)) = fit_at(r, cx, mask)? {
        return Ok(Some((konst, coeffs, Fin::FINAL)));
    }
    if !facts {
        return Ok(None);
    }
    let known = known_zeros(r, cx)?;
    if r.carries.zero.is_empty() {
        return Ok(None);
    }
    Ok(fit_at(r, cx, mask)?.map(|(konst, coeffs)| (konst, coeffs, known)))
}

/// The affine form the region (left by [`walk`]) can only be at the points (the atoms held
/// to `zero`), when it agrees with the region at every one; `None` otherwise.
fn fit_at(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    mask: u64,
) -> Result<Option<(u64, Vec<u64>)>, Stop> {
    let t = r.carries.atoms.len();
    let rows = (t + r.carries.order.len()) as u64;
    let first_check = (t + 2).min(QUICK);
    // The fit `(0..=t)` and the very first filter lane `(t + 1)`: almost every non-affine
    // region rejects on that first check before evaluating the remaining quick lanes.
    r.meter.charge(
        Counter::PassWork,
        (rows * first_check as u64).div_ceil(LANES_PER_UNIT),
    )?;
    evaluate(cx, &mut r.carries, 0..first_check);
    let s = &r.carries;
    let f = (t + s.order.len() - 1) * LANES;
    let konst = s.rows[f];
    let coeffs: Vec<u64> = (0..t)
        .map(|j| s.rows[f + 1 + j].wrapping_sub(konst) & mask)
        .collect();
    // The filter: the form at every point.
    let affine = |s: &Scratch, mut lanes: core::ops::Range<usize>| {
        lanes.all(|k| {
            let v = coeffs.iter().enumerate().fold(konst, |acc, (j, &a)| {
                acc.wrapping_add(a.wrapping_mul(s.rows[j * LANES + k]))
            });
            v & mask == s.rows[f + k]
        })
    };
    if !affine(s, t + 1..first_check) {
        return Ok(None);
    }
    if first_check < QUICK {
        r.meter.charge(
            Counter::PassWork,
            (rows * (QUICK - first_check) as u64).div_ceil(LANES_PER_UNIT),
        )?;
        evaluate(cx, &mut r.carries, first_check..QUICK);
        if !affine(&r.carries, first_check..QUICK) {
            return Ok(None);
        }
    }
    r.meter.charge(
        Counter::PassWork,
        (rows * (LANES - QUICK) as u64).div_ceil(LANES_PER_UNIT),
    )?;
    evaluate(cx, &mut r.carries, QUICK..LANES);
    Ok(affine(&r.carries, QUICK..LANES).then_some((konst, coeffs)))
}

/// The bit count of its one atom the region (left by [`walk`] in [`Mode::Counts`]) can only
/// be: `popcnt`, `ctz` or `clz`, when it agrees with the region at every point; `None`
/// otherwise.
fn fit_count(r: &mut Runner<'_, '_>, cx: &Context, bits: u16) -> Result<Option<UnOp>, Stop> {
    let mask = u64::MAX >> (64 - u32::from(bits));
    let rows = (1 + r.carries.order.len()) as u64;
    let w = u32::from(bits);
    let count = |op: UnOp, v: u64| -> u64 {
        match op {
            UnOp::Popcnt => u64::from(v.count_ones()),
            UnOp::Ctz if v == 0 => u64::from(w),
            UnOp::Ctz => u64::from(v.trailing_zeros()),
            UnOp::Clz if v == 0 => u64::from(w),
            _ => u64::from(v.leading_zeros() - (64 - w)),
        }
    };
    let agree = |s: &Scratch, op: UnOp, lanes: core::ops::Range<usize>| {
        let f = s.order.len() * LANES;
        lanes
            .into_iter()
            .all(|k| count(op, s.rows[k] & mask) == s.rows[f + k] & mask)
    };
    r.meter.charge(
        Counter::PassWork,
        (rows * QUICK as u64).div_ceil(LANES_PER_UNIT),
    )?;
    evaluate(cx, &mut r.carries, 0..QUICK);
    let Some(op) = [UnOp::Popcnt, UnOp::Ctz, UnOp::Clz]
        .into_iter()
        .find(|&op| agree(&r.carries, op, 0..QUICK))
    else {
        return Ok(None);
    };
    r.meter.charge(
        Counter::PassWork,
        (rows * (LANES - QUICK) as u64).div_ceil(LANES_PER_UNIT),
    )?;
    evaluate(cx, &mut r.carries, QUICK..LANES);
    Ok(agree(&r.carries, op, QUICK..LANES).then_some(op))
}

/// The carries pass at `n` for a region read as a bit count ([`Mode::Counts`]): replaced by
/// `popcnt`, `ctz` or `clz` of its atom when the fit says so and the prover proves it.
fn step_count(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    use crate::engine::dispatch::bit;
    let ops = cx.meta[n as usize].ops;
    let may_count = ops & bit(OpCode::Mul) != 0
        || (ops & (bit(OpCode::LShr) | bit(OpCode::AShr)) != 0
            && ops & (bit(OpCode::Add) | bit(OpCode::Sub)) != 0);
    if !may_count {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let bits = cx.wid(n);
    let (fits, _, reached) = walk(cx, n, &mut r.carries, Mode::Counts);
    r.meter.charge(Counter::PassWork, u64::from(reached))?;
    if !fits {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let Some(op) = fit_count(r, cx, bits)? else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let atoms = r.carries.atoms.clone();
    if let Some(fin) = worth_building(r, cx, n, &atoms, 1)? {
        count(r).rejected_cost += 1;
        return Ok(Step::Normal(fin));
    }
    match proved(r, cx, n, Target::Count(op))? {
        Verdict::Proved => {}
        Verdict::No => return Ok(Step::Normal(Fin::FINAL)),
        Verdict::Unpaid => return Ok(Step::Normal(Fin::capped(Exhausted::PassWork))),
    }
    let before = cx.len() as u32;
    let x = atoms[0];
    let e = r.build(cx, |cx| cx.c_un(op, x))?;
    finish(r, cx, PassKind::Carries, n, e, before, &atoms, Fin::FINAL)
}

/// Whether node `n` can end a bit count spelled out: a right shift by a constant (the counts
/// gathered into the top byte, shifted down) or a mask (a count kept in the low bits).
fn ends_count(cx: &Context, n: u32) -> bool {
    let node = cx.node(n);
    matches!(node.op, OpCode::LShr | OpCode::And) && cx.is_const(node.b)
}

/// The sum `s`, `j` and `k` when `n` reads the low `j` bits of `s` and no others, and holds
/// them `k` bits up: a truncation of it or a mask of its low bits (`k = 0`), or its shift
/// left by a constant `k` (a high limb on its way into a word, `hi << k | lo`).
fn low_read(cx: &Context, n: u32) -> Option<(u32, u16, u16)> {
    let node = cx.node(n);
    let (s, j, k) = match node.op {
        OpCode::Extract if node.b == 0 => (node.a, node.width, 0),
        OpCode::And if node.width <= 64 => {
            let (s, c) = match (cx.const_val(node.a), cx.const_val(node.b)) {
                (Some(c), None) => (node.b, c.limbs()[0]),
                (None, Some(c)) => (node.a, c.limbs()[0]),
                _ => return None,
            };
            let j = c.trailing_ones() as u16;
            if j == 0 || j >= node.width || c >> j != 0 {
                return None;
            }
            (s, j, 0)
        }
        OpCode::Shl if node.width <= 64 => {
            let k = cx.const_val(node.b)?.limbs()[0];
            if k == 0 || k >= u64::from(node.width) {
                return None;
            }
            (node.a, node.width - k as u16, k as u16)
        }
        _ => return None,
    };
    (cx.wid(s) <= 64 && matches!(cx.node(s).op, OpCode::Add | OpCode::Sub)).then_some((s, j, k))
}

/// How far a sum with its carries read may leave the DAG larger than what it frees (see
/// [`finish_within`]): by one node where it is a slice of a node that was there, or the zero
/// extension of one (a limb as the slice of its word, which every other reader of the limb's
/// arithmetic becomes too); otherwise not at all, and only for a smaller tree.
pub(super) fn slack(cx: &Context, n: u32, e: u32, before: u32) -> u32 {
    let mut outer = cx.node(e);
    // (Held up as the limb was: `slice << k`.)
    if outer.op == OpCode::Shl && cx.const_val(outer.b).is_some() {
        outer = cx.node(outer.a);
    }
    let slice = if outer.op == OpCode::Zext {
        cx.node(outer.a)
    } else {
        outer
    };
    if slice.op == OpCode::Extract && slice.a < before {
        return 2;
    }
    let tree = |i: u32| cx.meta[i as usize].tree;
    u32::from(tree(n) != u32::MAX && tree(e) < tree(n))
}

/// A signed, shifted term `sign * (expr << shift)` inside an `Add`/`Sub` carry-save bag.
#[derive(Clone, Copy)]
struct CsaTerm {
    sign: i8,
    expr: u32,
    shift: u16,
}

const MAX_CSA_INITIAL: usize = 128;
const MAX_CSA_BAG: usize = 256;

fn are_const_complements(cx: &Context, a: u32, b: u32) -> bool {
    if cx.are_bitwise_complements(a, b) {
        return true;
    }
    if let (Some(va), Some(vb)) = (cx.const_val(a), cx.const_val(b))
        && va.width() == vb.width()
    {
        return BitVec::bin_unchecked(BinOp::Xor, &va, &vb).is_ones();
    }
    false
}

/// Evaluates `id` as a uniform 3-variable boolean truth table over `leaves` (`len <= 3`), where
/// row `r` (`0..8`) assigns `(r >> j) & 1` to `leaves[j]`. Returns `None` if `id` leaves the
/// pure uniform boolean cone (`And`, `Or`, `Xor`, `Not`, `0`, `ones`) over `leaves` or exceeds
/// `budget` visits.
fn eval_bool_tt(cx: &Context, id: u32, leaves: &[u32], budget: &mut u32) -> Option<u8> {
    const LEAF_TT: [u8; 3] = [0xaa, 0xcc, 0xf0];
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    for (j, &leaf) in leaves.iter().enumerate() {
        if id == leaf {
            return Some(LEAF_TT[j]);
        }
        if are_const_complements(cx, id, leaf) {
            return Some(!LEAF_TT[j]);
        }
    }
    if let Some(v) = cx.const_val(id) {
        if v.is_zero() {
            return Some(0x00);
        }
        if v.is_ones() {
            return Some(0xff);
        }
        return None;
    }
    let n = cx.node(id);
    match n.op {
        OpCode::Not => Some(!eval_bool_tt(cx, n.a, leaves, budget)?),
        OpCode::And => {
            let a = eval_bool_tt(cx, n.a, leaves, budget)?;
            let b = eval_bool_tt(cx, n.b, leaves, budget)?;
            Some(a & b)
        }
        OpCode::Or => {
            let a = eval_bool_tt(cx, n.a, leaves, budget)?;
            let b = eval_bool_tt(cx, n.b, leaves, budget)?;
            Some(a | b)
        }
        OpCode::Xor => {
            let a = eval_bool_tt(cx, n.a, leaves, budget)?;
            let b = eval_bool_tt(cx, n.b, leaves, budget)?;
            Some(a ^ b)
        }
        OpCode::Select if n.width == 1 => {
            let c = eval_bool_tt(cx, n.a, leaves, budget)?;
            let t = eval_bool_tt(cx, n.b, leaves, budget)?;
            let e = eval_bool_tt(cx, n.c, leaves, budget)?;
            Some((c & t) | (!c & e))
        }
        _ => None,
    }
}

/// Collects up to 3 distinct non-uniform-constant boolean-cone leaves reachable from `roots`.
fn collect_bool_cone_leaves(cx: &Context, roots: [u32; 2]) -> Option<(usize, [u32; 3])> {
    let mut leaves = [0u32; 3];
    let mut len = 0usize;
    let mut stack = [0u32; 24];
    stack[0] = roots[0];
    stack[1] = roots[1];
    let mut top = 2usize;
    let mut visits = 0u32;
    while top > 0 {
        top -= 1;
        let id = stack[top];
        visits += 1;
        if visits > 24 {
            return None;
        }
        if let Some(v) = cx.const_val(id) {
            if v.is_zero() || v.is_ones() {
                continue;
            }
            if leaves[..len]
                .iter()
                .any(|&l| l == id || are_const_complements(cx, id, l))
            {
                continue;
            }
            if len == 3 {
                return None;
            }
            leaves[len] = id;
            len += 1;
            continue;
        }
        let n = cx.node(id);
        match n.op {
            OpCode::Not => {
                if top == stack.len() {
                    return None;
                }
                stack[top] = n.a;
                top += 1;
            }
            OpCode::And | OpCode::Or | OpCode::Xor => {
                if top + 2 > stack.len() {
                    return None;
                }
                stack[top] = n.b;
                stack[top + 1] = n.a;
                top += 2;
            }
            _ => {
                if leaves[..len]
                    .iter()
                    .any(|&l| l == id || are_const_complements(cx, id, l))
                {
                    continue;
                }
                if len == 3 {
                    return None;
                }
                leaves[len] = id;
                len += 1;
            }
        }
    }
    (len >= 2).then_some((len, leaves))
}

/// Checks whether `bt_s` (at shift `k`) and `bt_m` (at shift `k + 1`) form an exact 3:2 or 2:2
/// carry-save / borrow-save compressor pair over `t` (`2` or `3`) leaves, returning
/// `(t, leaves, delta, weights)` where for every truth-table row `r in 0..(1 << t)`:
/// `bt_s.sign * s_r + 2 * bt_m.sign * m_r == delta + Σ weights[j] * r_j` with `weights[j] in {-1, 1}`.
fn match_csa_pair(
    cx: &Context,
    bt_s: CsaTerm,
    bt_m: CsaTerm,
) -> Option<(usize, [u32; 3], i32, [i32; 3])> {
    let is_bw = |id: u32| {
        matches!(
            cx.node(id).op,
            OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not
        )
    };
    if !is_bw(bt_s.expr) || !is_bw(bt_m.expr) {
        return None;
    }
    let peel_not = |id: u32| {
        let n = cx.node(id);
        if n.op == OpCode::Not { n.a } else { id }
    };
    let mut cands = [(0usize, [0u32; 3]); 4];
    let mut num_cands = 0usize;
    let s0 = peel_not(bt_s.expr);
    if cx.node(s0).op == OpCode::Xor {
        let sn = cx.node(s0);
        let (u0, v0) = (peel_not(sn.a), peel_not(sn.b));
        if cx.node(u0).op == OpCode::Xor {
            let un = cx.node(u0);
            cands[num_cands] = (3, [peel_not(un.a), peel_not(un.b), v0]);
            num_cands += 1;
        }
        if cx.node(v0).op == OpCode::Xor {
            let vn = cx.node(v0);
            cands[num_cands] = (3, [u0, peel_not(vn.a), peel_not(vn.b)]);
            num_cands += 1;
        }
        cands[num_cands] = (2, [u0, v0, 0]);
        num_cands += 1;
    }
    if let Some(cone_cand) = collect_bool_cone_leaves(cx, [bt_s.expr, bt_m.expr]) {
        cands[num_cands] = cone_cand;
        num_cands += 1;
    }
    for &(raw_len, raw_leaves) in &cands[..num_cands] {
        let mut leaves = [0u32; 3];
        let mut t = 0usize;
        for &cand_leaf in &raw_leaves[..raw_len] {
            if let Some(v) = cx.const_val(cand_leaf)
                && (v.is_zero() || v.is_ones())
            {
                continue;
            }
            if leaves[..t]
                .iter()
                .any(|&prev| prev == cand_leaf || are_const_complements(cx, prev, cand_leaf))
            {
                continue;
            }
            leaves[t] = cand_leaf;
            t += 1;
        }
        if t < 2 {
            continue;
        }
        let mut b1 = 32u32;
        let Some(s_tt) = eval_bool_tt(cx, bt_s.expr, &leaves[..t], &mut b1) else {
            continue;
        };
        let mut b2 = 32u32;
        let Some(m_tt) = eval_bool_tt(cx, bt_m.expr, &leaves[..t], &mut b2) else {
            continue;
        };
        let rows = 1usize << t;
        let mask_t = if rows == 8 { 0xffu8 } else { (1u8 << rows) - 1 };
        let m_masked = m_tt & mask_t;
        if m_masked == 0 || m_masked == mask_t {
            continue;
        }
        let val = |r: usize| -> i32 {
            i32::from(bt_s.sign) * i32::from((s_tt >> r) & 1)
                + 2 * i32::from(bt_m.sign) * i32::from((m_tt >> r) & 1)
        };
        let delta = val(0);
        let mut w = [0i32; 3];
        for (j, wj) in w.iter_mut().enumerate().take(t) {
            *wj = val(1 << j) - delta;
        }
        if w[..t].iter().any(|&wj| wj != 1 && wj != -1) {
            continue;
        }
        let exact = (0..rows).all(|r| {
            let mut want = delta;
            for (j, &wj) in w[..t].iter().enumerate() {
                if (r >> j) & 1 == 1 {
                    want += wj;
                }
            }
            val(r) == want
        });
        if exact {
            return Some((t, leaves, delta, w));
        }
    }
    None
}

/// Pushes `sign * (id << sh)` into `bag` (or `konst` when constant), unwrapping `Add`, `Sub`,
/// `Neg`, constant `Shl`, `±2^k` `Mul`, and `Not` over arithmetic/shifted subexpressions.
fn push_csa_term(
    cx: &Context,
    bag: &mut Vec<CsaTerm>,
    konst: &mut BitVec,
    sign: i8,
    id: u32,
    sh: u16,
    max_bag: usize,
) {
    let w = konst.width();
    let bits = w.bits();
    let mut stack = vec![(sign, id, sh)];
    let mut steps = 0usize;
    while let Some((sg, cur, cur_sh)) = stack.pop() {
        if cur_sh >= bits {
            continue;
        }
        steps += 1;
        if steps > 256 {
            bag.push(CsaTerm {
                sign: sg,
                expr: cur,
                shift: cur_sh,
            });
            continue;
        }
        if let Some(cv) = cx.const_val(cur) {
            let scaled = crate::facts::known::bv_shl(&cv, u32::from(cur_sh));
            *konst = if sg > 0 {
                BitVec::bin_unchecked(BinOp::Add, konst, &scaled)
            } else {
                BitVec::bin_unchecked(BinOp::Sub, konst, &scaled)
            };
            continue;
        }
        let nd = cx.node(cur);
        if nd.op == OpCode::Shl
            && let Some(sv) = cx.const_val(nd.b)
        {
            if let Some(extra) = sv.to_u64()
                && u64::from(cur_sh) + extra < u64::from(bits)
            {
                stack.push((sg, nd.a, cur_sh + extra as u16));
            }
            continue;
        }
        if nd.op == OpCode::Mul && (cx.is_const(nd.a) || cx.is_const(nd.b)) {
            let (x, c_id) = if cx.is_const(nd.b) {
                (nd.a, nd.b)
            } else {
                (nd.b, nd.a)
            };
            if let Some(cv) = cx.const_val(c_id) {
                if cv.is_zero() {
                    continue;
                }
                if crate::facts::known::count_ones(&cv) == 1 {
                    let extra = crate::facts::known::trailing_zeros(&cv);
                    if u32::from(cur_sh) + extra < u32::from(bits) {
                        stack.push((sg, x, cur_sh + extra as u16));
                    }
                    continue;
                }
                let neg_cv = BitVec::un_unchecked(UnOp::Neg, &cv);
                if crate::facts::known::count_ones(&neg_cv) == 1 {
                    let extra = crate::facts::known::trailing_zeros(&neg_cv);
                    if u32::from(cur_sh) + extra < u32::from(bits) {
                        stack.push((-sg, x, cur_sh + extra as u16));
                    }
                    continue;
                }
            }
        }
        let can_split = bag.len() + stack.len() + 1 < max_bag;
        match nd.op {
            OpCode::Add if can_split => {
                stack.push((sg, nd.b, cur_sh));
                stack.push((sg, nd.a, cur_sh));
            }
            OpCode::Sub if can_split => {
                stack.push((-sg, nd.b, cur_sh));
                stack.push((sg, nd.a, cur_sh));
            }
            OpCode::Neg => {
                stack.push((-sg, nd.a, cur_sh));
            }
            OpCode::Not
                if matches!(
                    cx.node(nd.a).op,
                    OpCode::Shl | OpCode::Mul | OpCode::Add | OpCode::Sub | OpCode::Neg
                ) =>
            {
                // `~u << sh == -(2^sh) - (u << sh)` modulo `2^W`.
                let pow = crate::facts::known::bv_shl(&BitVec::one(w), u32::from(cur_sh));
                *konst = if sg > 0 {
                    BitVec::bin_unchecked(BinOp::Sub, konst, &pow)
                } else {
                    BitVec::bin_unchecked(BinOp::Add, konst, &pow)
                };
                stack.push((-sg, nd.a, cur_sh));
            }
            _ => bag.push(CsaTerm {
                sign: sg,
                expr: cur,
                shift: cur_sh,
            }),
        }
    }
}

/// Combines identical `(expr, shift)` entries in `bag` (`+x - x -> 0`, `±x ± x -> ±(x << 1)`).
fn normalize_csa_bag(bag: &mut Vec<CsaTerm>, bits: u16) {
    let mut changed = true;
    while changed {
        changed = false;
        'outer: for i in 0..bag.len() {
            for j in (i + 1)..bag.len() {
                if bag[i].expr == bag[j].expr && bag[i].shift == bag[j].shift {
                    let s1 = bag[i].sign;
                    let s2 = bag[j].sign;
                    let expr = bag[i].expr;
                    let sh = bag[i].shift;
                    bag.swap_remove(j);
                    bag.swap_remove(i);
                    if s1 == s2 && sh + 1 < bits {
                        bag.push(CsaTerm {
                            sign: s1,
                            expr,
                            shift: sh + 1,
                        });
                    }
                    changed = true;
                    break 'outer;
                }
            }
        }
    }
}

/// Width-polymorphic (`1..=512`) exact 3:2 / 2:2 carry-save and borrow-save compressor folding
/// across `Add`/`Sub` bags and multi-layer Wallace/Dadda trees.
fn step_csa(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let bits = cx.wid(n);
    if bits < 2 || !matches!(cx.node(n).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let w = cx.width_of(n);
    let mut konst = BitVec::zero(w);
    let mut bag: Vec<CsaTerm> = Vec::new();
    push_csa_term(cx, &mut bag, &mut konst, 1, n, 0, MAX_CSA_INITIAL);
    let is_bw = |id: u32| {
        matches!(
            cx.node(id).op,
            OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not
        )
    };
    if bag.len() < 2 || !bag.iter().any(|t| t.shift > 0 && is_bw(t.expr)) {
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, bag.len() as u64)?;

    let mut reduced = 0usize;
    for _ in 0..128 {
        normalize_csa_bag(&mut bag, bits);
        let mut matched = None;
        'search: for i in 0..bag.len() {
            let k = bag[i].shift;
            if k + 1 >= bits {
                continue;
            }
            for j in 0..bag.len() {
                if i != j
                    && bag[j].shift == k + 1
                    && let Some(m) = match_csa_pair(cx, bag[i], bag[j])
                {
                    matched = Some((i, j, k, m));
                    break 'search;
                }
            }
        }
        let Some((i, j, k, (t, leaves, delta, weights))) = matched else {
            break;
        };
        reduced += 1;
        r.meter.charge(Counter::PassWork, 4)?;
        if delta != 0 {
            let pow_k = crate::facts::known::bv_shl(&BitVec::one(w), u32::from(k));
            let mag = BitVec::wrapping_from_u64(w, u64::from(delta.unsigned_abs()));
            let term = BitVec::bin_unchecked(BinOp::Mul, &mag, &pow_k);
            // `(-delta) * 2^k` modulo `2^W`.
            konst = if delta > 0 {
                BitVec::bin_unchecked(BinOp::Sub, &konst, &term)
            } else {
                BitVec::bin_unchecked(BinOp::Add, &konst, &term)
            };
        }
        let (hi_idx, lo_idx) = if i > j { (i, j) } else { (j, i) };
        bag.swap_remove(hi_idx);
        bag.swap_remove(lo_idx);
        for idx in 0..t {
            push_csa_term(
                cx,
                &mut bag,
                &mut konst,
                weights[idx] as i8,
                leaves[idx],
                k,
                MAX_CSA_BAG,
            );
        }
    }
    if reduced == 0 {
        return Ok(None);
    }

    let one = BitVec::one(w);
    let mut raw_terms: Vec<(u32, BitVec)> = Vec::with_capacity(bag.len());
    for bt in &bag {
        let mut scale = crate::facts::known::bv_shl(&one, u32::from(bt.shift));
        if bt.sign < 0 {
            scale = BitVec::un_unchecked(UnOp::Neg, &scale);
        }
        raw_terms.push((bt.expr, scale));
    }
    let form = linear::Form::of(konst, &raw_terms);
    let (f_konst, f_terms) = form.konst_terms();
    let stops: Vec<u32> = f_terms.iter().map(|&(a, _)| a).collect();
    let before = cx.len() as u32;

    // Factor a common shift `g > 0` across `(±a ± b ± ...) << g` when cheaper than individual shifts.
    let mut common_shift = if f_terms.len() >= 2 {
        let mut g = u32::from(bits);
        for (_, coef) in f_terms {
            g = g.min(crate::facts::known::trailing_zeros(coef));
        }
        if !f_konst.is_zero() {
            g = g.min(crate::facts::known::trailing_zeros(f_konst));
        }
        if g > 0 && g < u32::from(bits) { g } else { 0 }
    } else {
        0
    };

    let e = if common_shift > 0 {
        let sh_bv = BitVec::wrapping_from_u64(w, u64::from(common_shift));
        let unscale = |v: &BitVec| -> BitVec {
            if v.is_zero() {
                BitVec::zero(w)
            } else if common_shift == u32::from(bits) - 1 {
                BitVec::one(w)
            } else {
                BitVec::bin_unchecked(BinOp::AShr, v, &sh_bv)
            }
        };
        let u_terms: Vec<(u32, BitVec)> =
            f_terms.iter().map(|&(a, ref k)| (a, unscale(k))).collect();
        let unshifted = linear::Form::of(unscale(f_konst), &u_terms);
        let est_sh = linear::estimate(&unshifted).saturating_add(2);
        let est_plain = linear::estimate(&form);
        if est_sh < est_plain {
            if let Some(fin) = worth_building(r, cx, n, &stops, est_sh)? {
                count(r).rejected_cost += 1;
                return Ok(Some(Step::Normal(fin)));
            }
            let inner = linear::emit(r, cx, &unshifted)?;
            r.build(cx, |cx| {
                let sh_c = cx.mk_const(&sh_bv)?;
                cx.c_bin(BinOp::Shl, inner, sh_c)
            })?
        } else {
            common_shift = 0;
            0
        }
    } else {
        0
    };

    let e = if common_shift > 0 {
        e
    } else {
        if let Some(fin) = worth_building(r, cx, n, &stops, linear::estimate(&form))? {
            count(r).rejected_cost += 1;
            return Ok(Some(Step::Normal(fin)));
        }
        linear::emit(r, cx, &form)?
    };

    let explain_konst = *f_konst;
    let explain_terms: Vec<_> = f_terms.iter().map(|&(a, k)| (cx.handle(a), k)).collect();
    r.explain_with(|| crate::engine::Explanation::Carries {
        konst: explain_konst,
        terms: explain_terms,
        proved: false,
    });
    Ok(Some(finish(
        r,
        cx,
        PassKind::Carries,
        n,
        e,
        before,
        &stops,
        Fin::FINAL,
    )?))
}

/// The carries pass at `n`.
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let bits = cx.wid(n);
    let op = cx.node(n).op;
    let mut csa_declined = Fin::FINAL;
    if matches!(op, OpCode::Add | OpCode::Sub)
        && let Some(step) = step_csa(r, cx, n)?
    {
        match step {
            Step::Normal(f) => csa_declined = f,
            done => return Ok(done),
        }
    }
    // A sum read on its low bits only (`trunc<j>(s)`, `s & (2^j − 1)`): its carries are
    // completed there, where `j` bits may be few enough for a carry the whole sum is too
    // wide for; or it is the slice of a word below it.
    if let Some((s, j, k)) = low_read(cx, n) {
        let before = cx.len() as u32;
        let mut own = Fin::FINAL;
        if let Some((e, fin, stops, _)) = super::borrows::expanded(r, cx, s, j, false)? {
            let e = r.build(cx, |cx| super::slices::held(cx, e, bits, k))?;
            let slack = slack(cx, n, e, before);
            match finish_within(r, cx, PassKind::Carries, n, e, before, &stops, fin, slack)? {
                Step::Normal(f) => own = f,
                step => return Ok(step),
            }
        }
        let read = Read {
            n,
            s,
            lo: 0,
            len: j,
            k,
            apart: false,
        };
        match super::slices::fitted(r, cx, read)? {
            Ok(step) => return Ok(step),
            Err(f) => own = own.and(f),
        }
        // Declined for a reason more budget or less sharing may lift: asked again.
        if !own.done {
            return Ok(Step::Normal(own));
        }
    }
    // A slice of a sum above its low bits (the upper digits of a limb, read apart).
    if op == OpCode::Extract {
        let node = cx.node(n);
        let s = node.a;
        if node.b > 0 && cx.wid(s) <= 64 && matches!(cx.node(s).op, OpCode::Add | OpCode::Sub) {
            let read = Read {
                n,
                s,
                lo: node.b as u16,
                len: bits,
                k: 0,
                apart: true,
            };
            return Ok(match super::slices::fitted(r, cx, read)? {
                Ok(step) => step,
                Err(f) => Step::Normal(f),
            });
        }
    }
    let slices = op == OpCode::Concat;
    // Where a sum's digits are joined without a `concat`: `hi << k | lo`, or a sum of them.
    let joined = matches!(op, OpCode::Or | OpCode::Xor | OpCode::Add | OpCode::Sub);
    if bits > 64 {
        return Ok(Step::Normal(csa_declined));
    }
    if !(slices || joined || interior(cx, n)) {
        if ends_count(cx, n) {
            return step_count(r, cx, n);
        }
        return Ok(Step::Normal(csa_declined));
    }
    let mask = u64::MAX >> (64 - bits);
    let ops = cx.meta[n as usize].ops;
    use crate::engine::dispatch::bit;
    let may_slices = |is_concat: bool| {
        let has_slice = ops & (bit(OpCode::Extract) | bit(OpCode::LShr)) != 0;
        let has_add = ops & (bit(OpCode::Add) | bit(OpCode::Sub) | bit(OpCode::Ult)) != 0;
        has_slice && has_add && (is_concat || ops & bit(OpCode::Ult) != 0)
    };
    // The form, and whether it is exact by construction.
    let mut found = None;
    if (slices && may_slices(true))
        || (!slices && interior(cx, n) && (op == OpCode::Shl || ops & bit(OpCode::Shl) != 0))
    {
        let mode = if slices { Mode::Slices } else { Mode::Bitwise };
        let (fits, chain, reached) = walk(cx, n, &mut r.carries, mode);
        r.meter.charge(Counter::PassWork, u64::from(reached))?;
        if fits {
            // The canonical order of the atoms, independent of node indices: the points do
            // not depend on how the input was built.
            r.carries.atoms.sort_by(|a, b| cx.order(*a, *b));
            if chain {
                // Shifts of one atom: `a << k` is `2^k·a`, and 0 once `k` reaches the width.
                let k = r.carries.order.iter().fold(0u64, |k, &i| {
                    let c = cx.const_val(cx.node(i).b);
                    k.saturating_add(c.map_or(u64::from(bits), |v| v.limbs()[0]))
                });
                // One shift is its own form (`a << k`).
                if r.carries.order.len() == 1 && (1..u64::from(bits)).contains(&k) {
                    return Ok(Step::Normal(csa_declined));
                }
                let coeff = if k < u64::from(bits) { 1u64 << k } else { 0 };
                found = Some((0, vec![coeff], true, Fin::FINAL));
            } else {
                found = fit(r, cx, mask, slices)?
                    .map(|(konst, coeffs, known)| (konst, coeffs, false, known));
            }
        }
    }
    if found.is_none()
        && matches!(op, OpCode::Add | OpCode::Sub)
        && ops & (bit(OpCode::And) | bit(OpCode::Or) | bit(OpCode::Xor) | bit(OpCode::Not)) != 0
        && ops & (bit(OpCode::Shl) | bit(OpCode::Mul)) != 0
    {
        let nd = cx.node(n);
        let may_carry = |id: u32| {
            matches!(
                cx.node(id).op,
                OpCode::Add
                    | OpCode::Sub
                    | OpCode::Neg
                    | OpCode::Shl
                    | OpCode::And
                    | OpCode::Or
                    | OpCode::Xor
                    | OpCode::Not
            ) || (cx.node(id).op == OpCode::Mul && mixed(cx, id))
        };
        if may_carry(nd.a) && may_carry(nd.b) {
            let (fits, _, reached) = walk(cx, n, &mut r.carries, Mode::Mixed);
            if fits {
                r.meter.charge(Counter::PassWork, u64::from(reached))?;
                r.carries.atoms.sort_by(|a, b| cx.order(*a, *b));
                found = fit(r, cx, mask, false)?
                    .map(|(konst, coeffs, known)| (konst, coeffs, false, known));
            }
        }
    }
    if found.is_none() && joined && may_slices(false) {
        let (fits, _, reached) = walk(cx, n, &mut r.carries, Mode::Slices);
        r.meter.charge(Counter::PassWork, u64::from(reached))?;
        if fits {
            r.carries.atoms.sort_by(|a, b| cx.order(*a, *b));
            found = fit(r, cx, mask, false)?
                .map(|(konst, coeffs, known)| (konst, coeffs, false, known));
        }
    }
    let Some((konst, coeffs, exact, known)) = found else {
        // A sum of digits and the carries between them, written as comparisons.
        let mut own = csa_declined;
        if matches!(op, OpCode::Add | OpCode::Sub) {
            let before = cx.len() as u32;
            if let Some((e, fin, stops, _)) = super::borrows::expanded(r, cx, n, bits, false)? {
                let slack = slack(cx, n, e, before);
                match finish_within(r, cx, PassKind::Carries, n, e, before, &stops, fin, slack)? {
                    Step::Normal(f) => own = f,
                    step => return Ok(step),
                }
            }
        } else if bits < MIN_JOIN || !matches!(op, OpCode::Or | OpCode::Concat) {
            // (`^` and a read of the value above its low zeros were measured: no gain.)
            if ends_count(cx, n) {
                return step_count(r, cx, n);
            }
            return Ok(Step::Normal(Fin::FINAL));
        }
        // A limb held at a register's width, or limbs joined into a word (`lo | hi << k`):
        // what of the value is not known to be 0.
        let (known, fk) = super::known_words(r, cx, n)?;
        let open = known.map_or(mask, |[zero, _]| !zero & mask);
        if open == 0 {
            return Ok(Step::Normal(own.and(fk)));
        }
        let read = Read {
            n,
            s: n,
            lo: 0,
            len: (64 - open.leading_zeros()) as u16,
            k: 0,
            apart: !matches!(op, OpCode::Add | OpCode::Sub),
        };
        return Ok(match super::slices::fitted(r, cx, read)? {
            Ok(Step::To(e, f)) => Step::To(e, f.and(fk)),
            Ok(Step::Normal(f)) => Step::Normal(f.and(fk)),
            Err(f) => Step::Normal(own.and(f).and(fk)),
        });
    };
    let w = cx.width_of(n);
    let atoms = r.carries.atoms.clone();
    let before = cx.len() as u32;
    // An atom of another width enters the form truncated or zero-extended.
    let mut terms: Vec<(u32, BitVec)> = Vec::with_capacity(atoms.len());
    for (&a, &k) in atoms.iter().zip(&coeffs) {
        if k != 0 {
            let x = r.build(cx, |cx| resized(cx, a, bits))?;
            terms.push((x, BitVec::wrapping_from_u64(w, k)));
        }
    }
    let form = linear::Form::of(BitVec::wrapping_from_u64(w, konst), &terms);
    // Cheap before expensive: a form the commit rule would refuse is not proved.
    if let Some(fin) = worth_building(r, cx, n, &atoms, linear::estimate(&form))? {
        count(r).rejected_cost += 1;
        return Ok(Step::Normal(fin));
    }
    if !exact {
        match proved(r, cx, n, Target::Affine(konst, &coeffs))? {
            Verdict::Proved => {}
            // Refuted, too large, or undecided within the pass's own caps, which no budget
            // changes: final.
            Verdict::No => return Ok(Step::Normal(Fin::FINAL)),
            // Not asked for lack of pass work: more budget may prove it, so not final.
            Verdict::Unpaid => return Ok(Step::Normal(Fin::capped(Exhausted::PassWork))),
        }
    }
    let e = linear::emit(r, cx, &form)?;
    r.explain_with(|| crate::engine::Explanation::Carries {
        konst: BitVec::wrapping_from_u64(w, konst),
        terms: terms.iter().map(|&(a, k)| (cx.handle(a), k)).collect(),
        proved: !exact,
    });
    finish(r, cx, PassKind::Carries, n, e, before, &atoms, known)
}
