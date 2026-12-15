//! The shuffle pass: bit provenance of values assembled from pieces of other values.
//!
//! For a node of at most [`MAX_WIDTH`] bits, every output bit is traced to a constant or to one
//! bit of a *source* (an atom): through `&` with a constant, `|`, `^` and `+` of pieces whose
//! traced bits do not overlap (so no carry and no cancellation can occur), `a + a` (a shift by
//! one, as the linear pass writes it), shifts and rotations by constants, zero and sign
//! extension, `extract`, `concat` and `bswap`. When every bit is traced, the node is
//! re-emitted as the source itself, a rotation, a byte swap, one source in
//! place with constant bits (`(s & ~zeros) | ones`), or a `concat` of slices and constant runs,
//! and replaced when that is smaller. Limb recompositions, shifted-and-masked byte shuffles and
//! identity round trips collapse this way.

use super::{Fin, PassKind, Runner, Step, Stop};
use crate::BitVec;
use crate::engine::budget::Counter;
use crate::engine::dispatch::bit;
use crate::expr::{Context, OpCode};
use crate::ops::{BinOp, CmpOp, UnOp};

/// The widest value traced.
pub(crate) const MAX_WIDTH: u16 = 512;

/// The most distinct sources and runs in one emission (covers 512-bit 64-byte SIMD shuffles).
const MAX_PIECES: usize = 64;

/// Where one bit comes from.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Prov {
    Zero,
    One,
    /// Bit `j` of source node `s`, inverted when the third field is `true`.
    Bit(u32, u16, bool),
}

impl Prov {
    #[inline]
    pub(crate) fn invert(self) -> Prov {
        match self {
            Prov::Zero => Prov::One,
            Prov::One => Prov::Zero,
            Prov::Bit(s, j, inv) => Prov::Bit(s, j, !inv),
        }
    }
}

/// Canonical run-encoded bit provenance of a node, low bits first.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum BitRun {
    Const {
        val: bool,
        len: u16,
    },
    Slice {
        src: u32,
        lo: u16,
        len: u16,
        inv: bool,
    },
}

/// A node's bits, low first; `None` when some bit cannot be traced (then the node is a source
/// for its users).
pub(crate) type Bits = Option<Vec<Prov>>;

/// A traced operand, or an untraced node whose bits are its own. In
/// particular extracting one bit of a wide source needs no source vector.
#[derive(Clone, Copy)]
enum Input<'a> {
    Traced(&'a [Prov]),
    Source(u32),
}

impl Input<'_> {
    #[inline]
    fn at(self, bit: usize) -> Prov {
        match self {
            Self::Traced(bits) => bits[bit],
            Self::Source(id) => Prov::Bit(id, bit as u16, false),
        }
    }

    fn copy_to(self, dst: &mut [Prov], offset: usize) {
        match self {
            Self::Traced(bits) => dst.copy_from_slice(&bits[offset..offset + dst.len()]),
            Self::Source(id) => {
                for (j, p) in dst.iter_mut().enumerate() {
                    *p = Prov::Bit(id, (j + offset) as u16, false);
                }
            }
        }
    }
}

fn traced_op_emit(op: OpCode) -> bool {
    matches!(
        op,
        OpCode::And
            | OpCode::Or
            | OpCode::Xor
            | OpCode::Add
            | OpCode::Mul
            | OpCode::Shl
            | OpCode::LShr
            | OpCode::AShr
            | OpCode::RotL
            | OpCode::RotR
            | OpCode::Pdep
            | OpCode::Pext
            | OpCode::Zext
            | OpCode::Sext
            | OpCode::Extract
            | OpCode::Concat
            | OpCode::Bswap
            | OpCode::BitRev
            | OpCode::Const
    )
}

fn traced_op_full(op: OpCode) -> bool {
    traced_op_emit(op) || matches!(op, OpCode::Not | OpCode::Sub)
}

fn source(i: u32, w: u16) -> Vec<Prov> {
    (0..w).map(|j| Prov::Bit(i, j, false)).collect()
}

fn and_prov(x: Prov, y: Prov) -> Option<Prov> {
    match (x, y) {
        (Prov::Zero, _) | (_, Prov::Zero) => Some(Prov::Zero),
        (Prov::One, p) | (p, Prov::One) => Some(p),
        (p, q) if p == q => Some(p),
        (Prov::Bit(s1, j1, i1), Prov::Bit(s2, j2, i2)) if s1 == s2 && j1 == j2 && i1 != i2 => {
            Some(Prov::Zero)
        }
        _ => None,
    }
}

fn or_prov(x: Prov, y: Prov) -> Option<Prov> {
    match (x, y) {
        (Prov::One, _) | (_, Prov::One) => Some(Prov::One),
        (Prov::Zero, p) | (p, Prov::Zero) => Some(p),
        (p, q) if p == q => Some(p),
        (Prov::Bit(s1, j1, i1), Prov::Bit(s2, j2, i2)) if s1 == s2 && j1 == j2 && i1 != i2 => {
            Some(Prov::One)
        }
        _ => None,
    }
}

fn xor_prov(x: Prov, y: Prov) -> Option<Prov> {
    match (x, y) {
        (Prov::Zero, p) | (p, Prov::Zero) => Some(p),
        (Prov::One, p) | (p, Prov::One) => Some(p.invert()),
        (p, q) if p == q => Some(Prov::Zero),
        (Prov::Bit(s1, j1, i1), Prov::Bit(s2, j2, i2)) if s1 == s2 && j1 == j2 && i1 != i2 => {
            Some(Prov::One)
        }
        _ => None,
    }
}

fn add_prov(x: Prov, y: Prov) -> Option<Prov> {
    match (x, y) {
        (Prov::Zero, p) | (p, Prov::Zero) => Some(p),
        // `b + ~b == 1` with zero carry out at every input.
        (Prov::Bit(s1, j1, i1), Prov::Bit(s2, j2, i2)) if s1 == s2 && j1 == j2 && i1 != i2 => {
            Some(Prov::One)
        }
        _ => None,
    }
}

fn sub_prov(x: Prov, y: Prov) -> Option<Prov> {
    match (x, y) {
        (p, Prov::Zero) => Some(p),
        // `1 - p == ~p` with zero borrow out at every input.
        (Prov::One, p) => Some(p.invert()),
        (p, q) if p == q => Some(Prov::Zero),
        _ => None,
    }
}

fn small_const(cx: &Context, i: u32) -> Option<u64> {
    cx.const_val(i).and_then(|v| v.to_u64())
}

/// The bits of `i` from its operands' (already traced) bits. Full traces
/// also admit complements, XOR bit flips and borrow-free subtractions.
/// The caller discards the entire row when any bit is untraceable.
fn trace_into<'a>(
    cx: &Context,
    get: impl Fn(u32) -> Input<'a>,
    i: u32,
    full: bool,
    out: &mut [Prov],
) -> Option<()> {
    let n = cx.node(i);
    let w = out.len();
    match n.op {
        OpCode::Const => {
            let k = cx.const_val(i)?;
            let limbs = k.limbs();
            for (j, p) in out.iter_mut().enumerate() {
                *p = if (limbs.get(j / 64).copied().unwrap_or(0) >> (j % 64)) & 1 == 0 {
                    Prov::Zero
                } else {
                    Prov::One
                };
            }
        }
        OpCode::Not if full => {
            let a = get(n.a);
            for (j, p) in out.iter_mut().enumerate() {
                *p = a.at(j).invert();
            }
        }
        OpCode::And if !full => {
            let (x, m) = match (cx.is_const(n.a), cx.is_const(n.b)) {
                (true, false) => (get(n.b), get(n.a)),
                (false, true) => (get(n.a), get(n.b)),
                _ => return None,
            };
            for (j, p) in out.iter_mut().enumerate() {
                *p = if m.at(j) == Prov::One {
                    x.at(j)
                } else {
                    Prov::Zero
                };
            }
        }
        OpCode::Add if n.a == n.b => {
            out[0] = Prov::Zero;
            get(n.a).copy_to(&mut out[1..], 0);
        }
        OpCode::Mul => {
            // Non-overlapping broadcast/shift multiply `a * Σ 2^(s_j)` where every gap
            // `s_{j+1} - s_j >= used(a)` produces zero carries and exact bit copies.
            let (src, k) = match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => (n.a, k),
                (Some(k), None) => (n.b, k),
                _ => return None,
            };
            if k.is_zero() {
                out.fill(Prov::Zero);
                return Some(());
            }
            let a = get(src);
            let mut used = 0usize;
            for j in (0..w).rev() {
                if a.at(j) != Prov::Zero {
                    used = j + 1;
                    break;
                }
            }
            if used == 0 {
                out.fill(Prov::Zero);
                return Some(());
            }
            let mut shifts: Vec<usize> = Vec::new();
            for (li, &limb) in k.limbs().iter().enumerate() {
                let mut set = limb;
                while set != 0 {
                    let pos = li * 64 + set.trailing_zeros() as usize;
                    if pos >= w {
                        break;
                    }
                    if let Some(&prev) = shifts.last()
                        && pos < prev + used
                    {
                        return None;
                    }
                    shifts.push(pos);
                    set &= set - 1;
                }
            }
            out.fill(Prov::Zero);
            for s in shifts {
                let take = used.min(w - s);
                a.copy_to(&mut out[s..s + take], 0);
            }
        }
        OpCode::Sub if full && n.a == n.b => out.fill(Prov::Zero),
        OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Add | OpCode::Sub if full => {
            let (a, b) = (get(n.a), get(n.b));
            let f = match n.op {
                OpCode::And => and_prov,
                OpCode::Or => or_prov,
                OpCode::Xor => xor_prov,
                OpCode::Add => add_prov,
                _ => sub_prov,
            };
            for (j, p) in out.iter_mut().enumerate() {
                *p = f(a.at(j), b.at(j))?;
            }
        }
        OpCode::Or | OpCode::Xor | OpCode::Add => {
            let (a, b) = (get(n.a), get(n.b));
            for (j, p) in out.iter_mut().enumerate() {
                *p = match (a.at(j), b.at(j)) {
                    (Prov::One, _) | (_, Prov::One) if n.op == OpCode::Or => Prov::One,
                    (Prov::Zero, v) | (v, Prov::Zero) => v,
                    _ => return None,
                };
            }
        }
        OpCode::Shl | OpCode::LShr | OpCode::AShr => {
            let k = small_const(cx, n.b)?.min(w as u64) as usize;
            let a = get(n.a);
            if n.op == OpCode::Shl {
                out[..k].fill(Prov::Zero);
                a.copy_to(&mut out[k..], 0);
            } else {
                a.copy_to(&mut out[..w - k], k);
                out[w - k..].fill(if n.op == OpCode::AShr {
                    a.at(w - 1)
                } else {
                    Prov::Zero
                });
            }
        }
        OpCode::RotL | OpCode::RotR => {
            let c = cx.const_val(n.b)?;
            let wv = BitVec::wrapping_from_u64(c.width(), w as u64);
            let k = BitVec::bin_unchecked(BinOp::URem, &c, &wv)
                .to_u64()
                .unwrap_or(0) as usize;
            let split = if n.op == OpCode::RotL { k } else { w - k };
            let a = get(n.a);
            a.copy_to(&mut out[..split], w - split);
            a.copy_to(&mut out[split..], 0);
        }
        OpCode::Zext | OpCode::Sext => {
            let a = get(n.a);
            let len = cx.wid(n.a) as usize;
            a.copy_to(&mut out[..len], 0);
            out[len..].fill(if n.op == OpCode::Sext {
                a.at(len - 1)
            } else {
                Prov::Zero
            });
        }
        OpCode::Extract => get(n.a).copy_to(out, n.b as usize),
        OpCode::Concat => {
            let len = cx.wid(n.b) as usize;
            get(n.b).copy_to(&mut out[..len], 0);
            get(n.a).copy_to(&mut out[len..], 0);
        }
        OpCode::Bswap => {
            let a = get(n.a);
            for (j, chunk) in out.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                a.copy_to(chunk, w - 8 * (j + 1));
            }
        }
        OpCode::BitRev => {
            let a = get(n.a);
            for (j, p) in out.iter_mut().enumerate() {
                *p = a.at(w - 1 - j);
            }
        }
        OpCode::Pdep | OpCode::Pext => {
            let m = cx.const_val(n.b)?;
            let a = get(n.a);
            let mut k = 0;
            out.fill(Prov::Zero);
            for j in 0..w {
                if m.bit(j as u16) == Some(true) {
                    if n.op == OpCode::Pdep {
                        out[j] = a.at(k);
                    } else {
                        out[k] = a.at(j);
                    }
                    k += 1;
                }
            }
        }
        _ => return None,
    }
    Some(())
}

fn trace(cx: &Context, bits: &crate::hash::IdMap<u32, Bits>, i: u32, full: bool) -> Bits {
    let get = |j| match bits.get(&j) {
        Some(Some(b)) => Input::Traced(b),
        _ => Input::Source(j),
    };
    let mut out = vec![Prov::Zero; cx.wid(i) as usize];
    trace_into(cx, get, i, full, &mut out)?;
    Some(out)
}

pub(super) fn bits_of(r: &mut Runner<'_, '_>, cx: &Context, root: u32) -> Result<Bits, Stop> {
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((i, expanded)) = stack.pop() {
        if r.shuffle.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        if node.width == 0
            || node.width > MAX_WIDTH
            || !traced_op_emit(node.op)
            || (node.op == OpCode::Mul && !cx.is_const(node.a) && !cx.is_const(node.b))
        {
            r.shuffle.insert(i, None);
            continue;
        }
        if !expanded {
            stack.push((i, true));
            for c in node.children() {
                if !r.shuffle.contains_key(&c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        r.meter.charge(Counter::PassWork, u64::from(node.width))?;
        let b = trace(cx, &r.shuffle, i, false);
        r.shuffle.insert(i, b);
    }
    Ok(r.shuffle[&root].clone())
}

/// Keep the traced rows of this one bounded walk in a single buffer.
/// No row may be reused across roots because the traversal limit can
/// turn an otherwise traced ancestor into an opaque source.
fn runs_bounded(cx: &Context, root: u32, max_nodes: usize) -> Option<Vec<BitRun>> {
    let w = cx.wid(root);
    if w == 0 || w > MAX_WIDTH || !traced_op_full(cx.node(root).op) {
        return None;
    }
    let mut memo: crate::hash::IdMap<u32, Option<usize>> = crate::hash::IdMap::default();
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    let mut visited = 0usize;
    let mut rows = Vec::new();
    while let Some((i, expanded)) = stack.pop() {
        if memo.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        if node.width == 0
            || node.width > MAX_WIDTH
            || !traced_op_full(node.op)
            || (node.op == OpCode::Mul && !cx.is_const(node.a) && !cx.is_const(node.b))
        {
            memo.insert(i, None);
            continue;
        }
        if !expanded {
            if visited >= max_nodes {
                memo.insert(i, None);
                continue;
            }
            visited += 1;
            stack.push((i, true));
            for c in node.children() {
                if !memo.contains_key(&c) && traced_op_full(cx.node(c).op) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let start = rows.len();
        rows.resize(start + node.width as usize, Prov::Zero);
        let (old, out) = rows.split_at_mut(start);
        let old = &*old;
        let get = |j| match memo.get(&j) {
            Some(Some(offset)) => Input::Traced(&old[*offset..*offset + cx.wid(j) as usize]),
            _ => Input::Source(j),
        };
        let row = if trace_into(cx, get, i, true, out).is_some() {
            Some(start)
        } else {
            rows.truncate(start);
            None
        };
        memo.insert(i, row);
    }
    let start = memo.get(&root).copied().flatten()?;
    Some(bit_runs(&rows[start..]))
}

/// Coalesces per-bit provenance into maximal contiguous runs, low bits first.
pub(crate) fn bit_runs(bits: &[Prov]) -> Vec<BitRun> {
    let mut out: Vec<BitRun> = Vec::new();
    for &p in bits {
        match (out.last_mut(), p) {
            (Some(BitRun::Const { val, len }), Prov::Zero) if !*val => *len += 1,
            (Some(BitRun::Const { val, len }), Prov::One) if *val => *len += 1,
            (
                Some(BitRun::Slice {
                    src,
                    lo,
                    len,
                    inv: r_inv,
                }),
                Prov::Bit(s2, j, inv2),
            ) if *src == s2 && *r_inv == inv2 && *lo + *len == j => *len += 1,
            (_, Prov::Zero) => out.push(BitRun::Const { val: false, len: 1 }),
            (_, Prov::One) => out.push(BitRun::Const { val: true, len: 1 }),
            (_, Prov::Bit(src, lo, inv)) => out.push(BitRun::Slice {
                src,
                lo,
                len: 1,
                inv,
            }),
        }
    }
    out
}

/// Pure `Context`-only bounded bit-provenance run canonicalization (`1..=512` bits).
/// Always returns `Some` for valid widths `1..=512` (untraced nodes become a single whole-word
/// `BitRun::Slice` of themselves).
pub(crate) fn bit_runs_of(cx: &Context, root: u32, max_nodes: usize) -> Option<Vec<BitRun>> {
    let w = cx.wid(root);
    if w == 0 || w > MAX_WIDTH {
        return None;
    }
    match runs_bounded(cx, root, max_nodes) {
        Some(runs) => Some(runs),
        None => Some(vec![BitRun::Slice {
            src: root,
            lo: 0,
            len: w,
            inv: false,
        }]),
    }
}

/// Pure `Context`-only bounded equality / disequality check via canonical bit-provenance runs
/// (`1..=512` bits). Returns `Some(true)` when bit-for-bit identical, `Some(false)` when at least
/// one bit position is provably opposite (`0` vs `1` or `bit_j` vs `~bit_j`), else `None`.
pub(crate) fn decide_eq_by_runs(cx: &Context, a: u32, b: u32, max_nodes: usize) -> Option<bool> {
    let w = cx.wid(a);
    if w == 0 || w > MAX_WIDTH || cx.wid(b) != w {
        return None;
    }
    let ra = bit_runs_of(cx, a, max_nodes)?;
    let rb = bit_runs_of(cx, b, max_nodes)?;
    if ra == rb {
        return Some(true);
    }
    let (mut ia, mut ib) = (0usize, 0usize);
    let mut ca = ra.first().copied()?;
    let mut cb = rb.first().copied()?;
    loop {
        let step = run_len(ca).min(run_len(cb));
        let (ha, next_a) = split_run(ca, step);
        let (hb, next_b) = split_run(cb, step);
        let opposite = match (ha, hb) {
            (BitRun::Const { val: va, .. }, BitRun::Const { val: vb, .. }) => va != vb,
            (
                BitRun::Slice {
                    src: sa,
                    lo: la,
                    inv: inv_a,
                    ..
                },
                BitRun::Slice {
                    src: sb,
                    lo: lb,
                    inv: inv_b,
                    ..
                },
            ) => sa == sb && la == lb && inv_a != inv_b,
            _ => false,
        };
        if opposite {
            return Some(false);
        }
        ca = if run_len(next_a) == 0 {
            ia += 1;
            if ia == ra.len() {
                break;
            }
            ra[ia]
        } else {
            next_a
        };
        cb = if run_len(next_b) == 0 {
            ib += 1;
            if ib == rb.len() {
                break;
            }
            rb[ib]
        } else {
            next_b
        };
    }
    None
}

/// Number of low bit positions `[0..k)` on which `a` and `b` have provably identical bit
/// provenance (`a === b (mod 2^k)` for every input).
pub(crate) fn common_low_bits(cx: &Context, a: u32, b: u32, max_nodes: usize) -> u32 {
    let w = cx.wid(a);
    if w == 0 || w > MAX_WIDTH || cx.wid(b) != w {
        return 0;
    }
    let (Some(ra), Some(rb)) = (bit_runs_of(cx, a, max_nodes), bit_runs_of(cx, b, max_nodes))
    else {
        return 0;
    };
    let (mut ia, mut ib) = (0usize, 0usize);
    let (Some(mut ca), Some(mut cb)) = (ra.first().copied(), rb.first().copied()) else {
        return 0;
    };
    let mut matched = 0u32;
    loop {
        let step = run_len(ca).min(run_len(cb));
        let (ha, next_a) = split_run(ca, step);
        let (hb, next_b) = split_run(cb, step);
        if ha != hb {
            break;
        }
        matched += u32::from(step);
        ca = if run_len(next_a) == 0 {
            ia += 1;
            if ia == ra.len() {
                break;
            }
            ra[ia]
        } else {
            next_a
        };
        cb = if run_len(next_b) == 0 {
            ib += 1;
            if ib == rb.len() {
                break;
            }
            rb[ib]
        } else {
            next_b
        };
    }
    matched
}

/// Bitwise complement of a canonical run list.
pub(crate) fn runs_invert(runs: &[BitRun]) -> Vec<BitRun> {
    runs.iter()
        .map(|&r| match r {
            BitRun::Const { val, len } => BitRun::Const { val: !val, len },
            BitRun::Slice { src, lo, len, inv } => BitRun::Slice {
                src,
                lo,
                len,
                inv: !inv,
            },
        })
        .collect()
}

fn run_len(r: BitRun) -> u16 {
    match r {
        BitRun::Const { len, .. } | BitRun::Slice { len, .. } => len,
    }
}

fn split_run(r: BitRun, take: u16) -> (BitRun, BitRun) {
    match r {
        BitRun::Const { val, len } => (
            BitRun::Const { val, len: take },
            BitRun::Const {
                val,
                len: len - take,
            },
        ),
        BitRun::Slice { src, lo, len, inv } => (
            BitRun::Slice {
                src,
                lo,
                len: take,
                inv,
            },
            BitRun::Slice {
                src,
                lo: lo + take,
                len: len - take,
                inv,
            },
        ),
    }
}

#[cfg(feature = "mba")]
fn set_bit_range(limbs: &mut [u64; 8], off: u16, len: u16) {
    if len == 0 {
        return;
    }
    let start = usize::from(off);
    let end = start + usize::from(len);
    let mut pos = start;
    while pos < end {
        let word = pos / 64;
        let bit = pos % 64;
        let chunk = (end - pos).min(64 - bit);
        let mask = if chunk == 64 {
            u64::MAX
        } else {
            ((1u64 << chunk) - 1) << bit
        };
        limbs[word] |= mask;
        pos += chunk;
    }
}

/// When `a ^ b` is identically a constant `c` at every bit (`b == a ^ c`), returns `Some(c)`.
#[cfg(feature = "mba")]
pub(crate) fn runs_xor_diff(a: &[BitRun], b: &[BitRun], w: crate::Width) -> Option<BitVec> {
    let (mut ia, mut ib) = (0usize, 0usize);
    let mut ra = a.first().copied()?;
    let mut rb = b.first().copied()?;
    let mut off = 0u16;
    let mut limbs = [0u64; 8];
    loop {
        let step = run_len(ra).min(run_len(rb));
        let (ha, next_ra) = split_run(ra, step);
        let (hb, next_rb) = split_run(rb, step);
        let diff = match (ha, hb) {
            (BitRun::Const { val: va, .. }, BitRun::Const { val: vb, .. }) => va ^ vb,
            (
                BitRun::Slice {
                    src: sa,
                    lo: la,
                    inv: ia_inv,
                    ..
                },
                BitRun::Slice {
                    src: sb,
                    lo: lb,
                    inv: ib_inv,
                    ..
                },
            ) if sa == sb && la == lb => ia_inv ^ ib_inv,
            _ => return None,
        };
        if diff {
            set_bit_range(&mut limbs, off, step);
        }
        off += step;
        ra = if run_len(next_ra) == 0 {
            ia += 1;
            if ia == a.len() {
                ib += usize::from(run_len(next_rb) == 0);
                if ib != b.len() {
                    return None;
                }
                break;
            }
            a[ia]
        } else {
            next_ra
        };
        rb = if run_len(next_rb) == 0 {
            ib += 1;
            if ib == b.len() {
                return None;
            }
            b[ib]
        } else {
            next_rb
        };
    }
    Some(BitVec::wrapping_from_limbs(w, &limbs))
}

/// Checks whether `sub` is `(sup & mask)` (`inv = false`) or `(~sup & mask)` (`inv = true`) for
/// some non-zero constant `mask`.
#[cfg(feature = "mba")]
pub(crate) fn runs_masked_sub(
    sub: &[BitRun],
    sup: &[BitRun],
    w: crate::Width,
) -> Option<(BitVec, bool)> {
    let (mut ia, mut ib) = (0usize, 0usize);
    let mut ra = sub.first().copied()?;
    let mut rb = sup.first().copied()?;
    let mut off = 0u16;
    let mut limbs = [0u64; 8];
    let mut polarity: Option<bool> = None;
    let mut any_active = false;
    loop {
        let step = run_len(ra).min(run_len(rb));
        let (ha, next_ra) = split_run(ra, step);
        let (hb, next_rb) = split_run(rb, step);
        match (ha, hb) {
            (BitRun::Const { val: false, .. }, _) => {}
            (BitRun::Const { val: true, .. }, BitRun::Const { val: vb, .. }) => {
                let want_inv = !vb;
                if let Some(p) = polarity
                    && p != want_inv
                {
                    return None;
                }
                polarity = Some(want_inv);
                set_bit_range(&mut limbs, off, step);
                any_active = true;
            }
            (
                BitRun::Slice {
                    src: sa,
                    lo: la,
                    inv: ia_inv,
                    ..
                },
                BitRun::Slice {
                    src: sb,
                    lo: lb,
                    inv: ib_inv,
                    ..
                },
            ) if sa == sb && la == lb => {
                let want_inv = ia_inv != ib_inv;
                if let Some(p) = polarity
                    && p != want_inv
                {
                    return None;
                }
                polarity = Some(want_inv);
                set_bit_range(&mut limbs, off, step);
                any_active = true;
            }
            _ => return None,
        }
        off += step;
        ra = if run_len(next_ra) == 0 {
            ia += 1;
            if ia == sub.len() {
                ib += usize::from(run_len(next_rb) == 0);
                if ib != sup.len() {
                    return None;
                }
                break;
            }
            sub[ia]
        } else {
            next_ra
        };
        rb = if run_len(next_rb) == 0 {
            ib += 1;
            if ib == sup.len() {
                return None;
            }
            sup[ib]
        } else {
            next_rb
        };
    }
    if !any_active {
        return None;
    }
    Some((
        BitVec::wrapping_from_limbs(w, &limbs),
        polarity.unwrap_or(false),
    ))
}

/// Checks whether `u == a | b` identically at every bit across `1..=512`.
pub(crate) fn runs_is_or(u: &[BitRun], a: &[BitRun], b: &[BitRun]) -> bool {
    let (mut iu, mut ia, mut ib) = (0usize, 0usize, 0usize);
    let (Some(mut ru), Some(mut ra), Some(mut rb)) =
        (u.first().copied(), a.first().copied(), b.first().copied())
    else {
        return false;
    };
    loop {
        let step = run_len(ru).min(run_len(ra)).min(run_len(rb));
        let (hu, next_ru) = split_run(ru, step);
        let (ha, next_ra) = split_run(ra, step);
        let (hb, next_rb) = split_run(rb, step);
        let ok = match (ha, hb) {
            (BitRun::Const { val: true, .. }, _) | (_, BitRun::Const { val: true, .. }) => {
                matches!(hu, BitRun::Const { val: true, .. })
            }
            (BitRun::Const { val: false, .. }, x) | (x, BitRun::Const { val: false, .. }) => {
                hu == x
            }
            (x, y) if x == y => hu == x,
            (
                BitRun::Slice {
                    src: sa,
                    lo: la,
                    inv: ia_inv,
                    ..
                },
                BitRun::Slice {
                    src: sb,
                    lo: lb,
                    inv: ib_inv,
                    ..
                },
            ) if sa == sb && la == lb && ia_inv != ib_inv => {
                matches!(hu, BitRun::Const { val: true, .. })
            }
            _ => false,
        };
        if !ok {
            return false;
        }
        ru = if run_len(next_ru) == 0 {
            iu += 1;
            if iu == u.len() {
                ia += usize::from(run_len(next_ra) == 0);
                ib += usize::from(run_len(next_rb) == 0);
                return ia == a.len() && ib == b.len();
            }
            u[iu]
        } else {
            next_ru
        };
        ra = if run_len(next_ra) == 0 {
            ia += 1;
            if ia == a.len() {
                return false;
            }
            a[ia]
        } else {
            next_ra
        };
        rb = if run_len(next_rb) == 0 {
            ib += 1;
            if ib == b.len() {
                return false;
            }
            b[ib]
        } else {
            next_rb
        };
    }
}

fn bits_of_full(r: &mut Runner<'_, '_>, cx: &Context, root: u32) -> Result<Bits, Stop> {
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((i, expanded)) = stack.pop() {
        if r.shuffle_full.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        if node.width == 0
            || node.width > MAX_WIDTH
            || !traced_op_full(node.op)
            || (node.op == OpCode::Mul && !cx.is_const(node.a) && !cx.is_const(node.b))
        {
            r.shuffle_full.insert(i, None);
            continue;
        }
        if !expanded {
            stack.push((i, true));
            for c in node.children() {
                if !r.shuffle_full.contains_key(&c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        r.meter.charge(Counter::PassWork, u64::from(node.width))?;
        let b = trace(cx, &r.shuffle_full, i, true);
        r.shuffle_full.insert(i, b);
    }
    Ok(r.shuffle_full[&root].clone())
}

/// Decides `a op b` directly when per-bit provenance determines the comparison for every input.
pub(super) fn decide_cmp_by_bits(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    op: CmpOp,
    a: u32,
    b: u32,
) -> Result<Option<bool>, Stop> {
    let w = cx.wid(a);
    if w == 0 || w > MAX_WIDTH || cx.wid(b) != w {
        return Ok(None);
    }
    let (oa, ob) = (cx.node(a).op, cx.node(b).op);
    if (!traced_op_full(oa) && !traced_op_full(ob))
        || (oa == OpCode::Const && !traced_op_full(ob))
        || (ob == OpCode::Const && !traced_op_full(oa))
    {
        return Ok(None);
    }
    let b_a = bits_of_full(r, cx, a)?.unwrap_or_else(|| source(a, w));
    let b_b = bits_of_full(r, cx, b)?.unwrap_or_else(|| source(b, w));
    if b_a == b_b {
        return Ok(Some(matches!(op, CmpOp::Eq | CmpOp::Ule | CmpOp::Sle)));
    }
    match op {
        CmpOp::Eq | CmpOp::Ne => {
            let guaranteed_diff = b_a.iter().zip(&b_b).any(|(&pa, &pb)| {
                matches!((pa, pb), (Prov::Zero, Prov::One) | (Prov::One, Prov::Zero))
                    || matches!(
                        (pa, pb),
                        (Prov::Bit(s1, j1, i1), Prov::Bit(s2, j2, i2))
                            if s1 == s2 && j1 == j2 && i1 != i2
                    )
            });
            if guaranteed_diff {
                return Ok(Some(op == CmpOp::Ne));
            }
            Ok(None)
        }
        CmpOp::Ult | CmpOp::Ule | CmpOp::Slt | CmpOp::Sle => {
            let Some(msb_diff) = (0..b_a.len()).rev().find(|&k| b_a[k] != b_b[k]) else {
                return Ok(None);
            };
            let (pa, pb) = (b_a[msb_diff], b_b[msb_diff]);
            let a_lt_b = match (pa, pb) {
                (Prov::Zero, Prov::One) => true,
                (Prov::One, Prov::Zero) => false,
                _ => return Ok(None),
            };
            let signed_flip = matches!(op, CmpOp::Slt | CmpOp::Sle) && msb_diff + 1 == b_a.len();
            Ok(Some(a_lt_b ^ signed_flip))
        }
    }
}

fn emit(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    owner: u32,
    bits: &[Prov],
) -> Result<(Option<u32>, Fin), Stop> {
    let w = bits.len() as u16;
    let width = crate::Width::new(w).map_err(|e| Stop::Error(e.into()))?;
    if bits.iter().all(|p| matches!(p, Prov::Zero | Prov::One)) {
        let mut limbs = [0u64; 8];
        for (i, &p) in bits.iter().enumerate() {
            if p == Prov::One {
                limbs[i / 64] |= 1u64 << (i % 64);
            }
        }
        let kv = BitVec::wrapping_from_limbs(width, &limbs);
        let c = r.build(cx, |cx| cx.mk_const(&kv))?;
        return Ok((Some(c), Fin::FINAL));
    }
    let rs = bit_runs(bits);
    if rs.len() > MAX_PIECES {
        return Ok((None, Fin::FINAL));
    }
    // A whole source, possibly rotated, byte-swapped, bit-reversed, and/or uniformly complemented.
    if let Some(&Prov::Bit(s, _, inv0)) = bits.first()
        && cx.node(s).width == w
        && bits
            .iter()
            .all(|p| matches!(*p, Prov::Bit(t, _, inv) if t == s && inv == inv0))
    {
        let j = |i: usize| match bits[i] {
            Prov::Bit(_, j, _) => j as usize,
            _ => 0,
        };
        let wu = w as usize;
        let k = (wu - j(0)) % wu;
        let wrap_inv = |r: &mut Runner<'_, '_>, cx: &mut Context, x: u32| -> Result<u32, Stop> {
            if inv0 {
                r.build(cx, |cx| cx.c_un(UnOp::Not, x))
            } else {
                Ok(x)
            }
        };
        if (0..wu).all(|i| j(i) == (i + wu - k) % wu) {
            let base = if k == 0 {
                s
            } else {
                let kv = BitVec::wrapping_from_u64(width, k as u64);
                r.build(cx, |cx| {
                    let kc = cx.mk_const(&kv)?;
                    cx.c_bin(BinOp::RotL, s, kc)
                })?
            };
            return Ok((Some(wrap_inv(r, cx, base)?), Fin::FINAL));
        }
        if w.is_multiple_of(8) && (0..wu).all(|i| j(i) == (wu / 8 - 1 - i / 8) * 8 + i % 8) {
            let bs = r.build(cx, |cx| cx.c_un(UnOp::Bswap, s))?;
            return Ok((Some(wrap_inv(r, cx, bs)?), Fin::FINAL));
        }
        if wu > 1 && (0..wu).all(|i| j(i) == wu - 1 - i) {
            let br = r.build(cx, |cx| cx.c_un(UnOp::BitRev, s))?;
            return Ok((Some(wrap_inv(r, cx, br)?), Fin::FINAL));
        }
    }
    // One source in place with some bits constant or inverted.
    if let Some(&Prov::Bit(s, _, _)) = bits.iter().find(|p| matches!(p, Prov::Bit(..)))
        && cx.node(s).width == w
        && bits
            .iter()
            .enumerate()
            .all(|(i, p)| !matches!(*p, Prov::Bit(t, j, _) if t != s || usize::from(j) != i))
    {
        let mut z_limbs = [0u64; 8];
        let mut o_limbs = [0u64; 8];
        let mut f_limbs = [0u64; 8];
        for (i, &p) in bits.iter().enumerate() {
            match p {
                Prov::Zero => z_limbs[i / 64] |= 1u64 << (i % 64),
                Prov::One => o_limbs[i / 64] |= 1u64 << (i % 64),
                Prov::Bit(_, _, true) => f_limbs[i / 64] |= 1u64 << (i % 64),
                Prov::Bit(_, _, false) => {}
            }
        }
        let mut zeros = BitVec::wrapping_from_limbs(width, &z_limbs);
        let mut ones = BitVec::wrapping_from_limbs(width, &o_limbs);
        let flips = BitVec::wrapping_from_limbs(width, &f_limbs);
        let mut fin = Fin::FINAL;
        if flips.is_zero() {
            if (!zeros.is_zero() || !ones.is_zero())
                && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(owner)))
                && let (Some(kb), kfin) = super::known(r, cx, s)?
            {
                let next_zeros = crate::facts::known::bv_and(
                    &zeros,
                    &crate::facts::known::bv_not(&kb.known_zero()),
                );
                let next_ones = crate::facts::known::bv_and(
                    &ones,
                    &crate::facts::known::bv_not(&kb.known_one()),
                );
                if next_zeros != zeros || next_ones != ones {
                    zeros = next_zeros;
                    ones = next_ones;
                    fin = fin.and(kfin);
                } else {
                    fin = fin.and(kfin.unchanged());
                }
            }
            r.meter.charge(Counter::PassWork, u64::from(w))?;
            let built = r.build(cx, |cx| {
                let mut x = s;
                if !zeros.is_zero() {
                    let c = cx.mk_const(&crate::facts::known::bv_not(&zeros))?;
                    x = cx.c_bin(BinOp::And, x, c)?;
                }
                if !ones.is_zero() {
                    let c = cx.mk_const(&ones)?;
                    x = cx.c_bin(BinOp::Or, x, c)?;
                }
                Ok(x)
            })?;
            return Ok((Some(built), fin));
        }
        r.meter.charge(Counter::PassWork, u64::from(w))?;
        let all_bits_inverted = !bits.iter().any(|p| matches!(p, Prov::Bit(_, _, false)));
        let built = r.build(cx, |cx| {
            if all_bits_inverted {
                let mut x = cx.c_un(UnOp::Not, s)?;
                if !zeros.is_zero() {
                    let c = cx.mk_const(&crate::facts::known::bv_not(&zeros))?;
                    x = cx.c_bin(BinOp::And, x, c)?;
                }
                if !ones.is_zero() {
                    let c = cx.mk_const(&ones)?;
                    x = cx.c_bin(BinOp::Or, x, c)?;
                }
                Ok(x)
            } else {
                let clear = crate::facts::known::bv_or(&zeros, &ones);
                let mut x = s;
                if !clear.is_zero() {
                    let c = cx.mk_const(&crate::facts::known::bv_not(&clear))?;
                    x = cx.c_bin(BinOp::And, x, c)?;
                }
                let xor_mask = crate::facts::known::bv_or(&flips, &ones);
                if !xor_mask.is_zero() {
                    let c = cx.mk_const(&xor_mask)?;
                    x = cx.c_bin(BinOp::Xor, x, c)?;
                }
                Ok(x)
            }
        })?;
        return Ok((Some(built), fin));
    }
    // If the top bits are all zero, build the low concat first and wrap in one outer `zext`
    // so adjacent slices stay contiguous inside `concat` instead of hiding the top slice in `zext`.
    let has_top_zero = rs.len() >= 2 && matches!(rs.last(), Some(BitRun::Const { val: false, .. }));
    let low_runs = if has_top_zero {
        &rs[..rs.len() - 1]
    } else {
        &rs[..]
    };
    // A concat of the runs, high first.
    let mut acc: Option<u32> = None;
    for run in low_runs.iter().rev() {
        r.meter.charge(Counter::PassWork, 1)?;
        let piece = match *run {
            BitRun::Const { val, len } => {
                let lw = crate::Width::new(len).map_err(|e| Stop::Error(e.into()))?;
                let c = if val {
                    BitVec::ones(lw)
                } else {
                    BitVec::zero(lw)
                };
                r.build(cx, |cx| cx.mk_const(&c))?
            }
            BitRun::Slice { src, lo, len, inv } => r.build(cx, |cx| {
                let sl = cx.c_extract(src, lo, len)?;
                if inv { cx.c_un(UnOp::Not, sl) } else { Ok(sl) }
            })?,
        };
        acc = Some(match acc {
            None => piece,
            Some(h) => r.build(cx, |cx| cx.c_concat(h, piece))?,
        });
    }
    if has_top_zero && let Some(low) = acc {
        acc = Some(r.build(cx, |cx| cx.c_zext(low, w))?);
    }
    r.meter.check()?;
    Ok((acc, Fin::FINAL))
}

/// Cheap structural lower bound on trailing zero bits (`<= 64`) of `x`.
fn low_zero_mask(cx: &Context, x: u32, depth: u8) -> u64 {
    fn tz(cx: &Context, x: u32, depth: u8) -> u32 {
        if depth == 0 {
            return 0;
        }
        if let Some(v) = cx.const_val(x) {
            return v.limbs()[0].trailing_zeros();
        }
        let n = cx.node(x);
        match n.op {
            OpCode::Mul => tz(cx, n.a, depth - 1)
                .saturating_add(tz(cx, n.b, depth - 1))
                .min(64),
            OpCode::Shl => cx
                .const_val(n.b)
                .and_then(|v| v.to_u64())
                .map(|k| {
                    tz(cx, n.a, depth - 1)
                        .saturating_add(k.min(64) as u32)
                        .min(64)
                })
                .unwrap_or(0),
            OpCode::Add | OpCode::Sub | OpCode::Or | OpCode::Xor => {
                tz(cx, n.a, depth - 1).min(tz(cx, n.b, depth - 1))
            }
            OpCode::And => tz(cx, n.a, depth - 1).max(tz(cx, n.b, depth - 1)),
            OpCode::Neg | OpCode::Zext | OpCode::Sext => tz(cx, n.a, depth - 1),
            OpCode::Extract if n.b == 0 => tz(cx, n.a, depth - 1).min(u32::from(n.width)),
            _ => 0,
        }
    }
    let k = tz(cx, x, depth);
    if k >= 64 { u64::MAX } else { (1u64 << k) - 1 }
}

/// Strip a redundant low mask or slice/extension wrapper from a rotation count at a power-of-two
/// width `w`.
pub(super) fn strip_rot_mask(cx: &Context, mut s: u32, w: u16) -> u32 {
    if !w.is_power_of_two() || w < 2 {
        return s;
    }
    let logw = w.trailing_zeros() as u16;
    let want = u64::from(w - 1);
    loop {
        let n = cx.node(s);
        if n.op == OpCode::And {
            if cx
                .const_val(n.b)
                .and_then(|v| v.to_u64())
                .is_some_and(|m| (m | low_zero_mask(cx, n.a, 4)) & want == want)
            {
                s = n.a;
                continue;
            }
            if cx
                .const_val(n.a)
                .and_then(|v| v.to_u64())
                .is_some_and(|m| (m | low_zero_mask(cx, n.b, 4)) & want == want)
            {
                s = n.b;
                continue;
            }
        }
        if matches!(n.op, OpCode::Zext | OpCode::Sext) {
            let e = cx.node(n.a);
            if e.op == OpCode::Extract && e.b == 0 && e.width >= logw && cx.wid(e.a) == w {
                s = e.a;
                continue;
            }
        }
        break;
    }
    s
}

/// Peel wrappers (`And` preserving low `logw` bits, `Zext`/`Sext`, and low `Extract`s of width
/// `>= logw`) so congruences modulo `2^logw` can be tested on the underlying arithmetic width.
pub(super) fn peel_mod_pow2(cx: &Context, mut s: u32, logw: u16) -> u32 {
    let want = if logw >= 64 {
        u64::MAX
    } else {
        (1u64 << logw) - 1
    };
    for _ in 0..8 {
        let n = cx.node(s);
        match n.op {
            OpCode::And => {
                if cx
                    .const_val(n.b)
                    .map(|v| v.limbs()[0])
                    .is_some_and(|m| (m | low_zero_mask(cx, n.a, 4)) & want == want)
                {
                    s = n.a;
                } else if cx
                    .const_val(n.a)
                    .map(|v| v.limbs()[0])
                    .is_some_and(|m| (m | low_zero_mask(cx, n.b, 4)) & want == want)
                {
                    s = n.b;
                } else {
                    break;
                }
            }
            OpCode::Zext | OpCode::Sext if cx.wid(n.a) >= logw => s = n.a,
            OpCode::Extract if n.b == 0 && n.width >= logw => s = n.a,
            _ => break,
        }
    }
    s
}

/// Recognize variable-count rotations:
/// - complementary logical shifts by k = a % w and w - k at irregular widths;
/// - `(x << s1) | (x >>u s2)` (or their shared low truncation) where `0 <= s1, s2 < w` and
///   `(s1 + s2) ≡ 0 (mod w)` at power-of-two width `w <= 64` -> `rotr(x, s2)` or `rotl(x, s1)`;
/// - chained rotations `rot(rot(x, s1), s2)` at power-of-two width `w` -> `rot(x, s1 ± s2)`;
/// - redundant `& (w - 1)` mask on a rotation count at power-of-two width `w`.
fn var_rotate(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let w = node.width;
    if matches!(node.op, OpCode::RotL | OpCode::RotR) && w.is_power_of_two() && w >= 8 {
        let s = strip_rot_mask(cx, node.b, w);
        let inner = cx.node(node.a);
        if matches!(inner.op, OpCode::RotL | OpCode::RotR)
            && (cx.const_val(node.b).is_none() || cx.const_val(inner.b).is_none())
        {
            let before = cx.len() as u32;
            let s1 = strip_rot_mask(cx, inner.b, w);
            let same_dir = node.op == inner.op;
            let combined = r.build(cx, |cx| {
                if same_dir {
                    cx.c_bin(BinOp::Add, s1, s)
                } else {
                    cx.c_bin(BinOp::Sub, s, s1)
                }
            })?;
            let rop = if node.op == OpCode::RotL {
                BinOp::RotL
            } else {
                BinOp::RotR
            };
            let e = r.build(cx, |cx| cx.c_bin(rop, inner.a, combined))?;
            // Combining two nested rotates into one with summed count breaks the chain cleanly.
            return super::finish_with(
                r,
                cx,
                PassKind::Shuffle,
                n,
                e,
                before,
                &[inner.a, s1, s],
                Fin::FINAL,
                true,
            )
            .map(Some);
        }
        if s != node.b {
            let before = cx.len() as u32;
            let rop = if node.op == OpCode::RotL {
                BinOp::RotL
            } else {
                BinOp::RotR
            };
            let e = r.build(cx, |cx| cx.c_bin(rop, node.a, s))?;
            return super::finish(
                r,
                cx,
                PassKind::Shuffle,
                n,
                e,
                before,
                &[node.a, s],
                Fin::FINAL,
            )
            .map(Some);
        }
        return Ok(None);
    }
    if !matches!(node.op, OpCode::Or | OpCode::Xor | OpCode::Add) {
        return Ok(None);
    }
    let unwrap_low = |id: u32| -> (u32, bool) {
        let m = cx.node(id);
        if m.op == OpCode::Extract && m.b == 0 {
            (m.a, true)
        } else {
            (id, false)
        }
    };
    let (la, ta) = unwrap_low(node.a);
    let (lb, tb) = unwrap_low(node.b);
    if ta != tb {
        return Ok(None);
    }
    let (na, nb) = (cx.node(la), cx.node(lb));
    let (x, s1, s2) = match (na.op, nb.op) {
        (OpCode::Shl, OpCode::LShr) if na.a == nb.a => (na.a, na.b, nb.b),
        (OpCode::LShr, OpCode::Shl) if na.a == nb.a => (na.a, nb.b, na.b),
        _ => return Ok(None),
    };
    if cx.const_val(s1).is_some() && cx.const_val(s2).is_some() {
        return Ok(None);
    }
    let wx = cx.wid(x);
    if !wx.is_power_of_two() || wx < 8 {
        // With k = a % W the shifts k and W-k cover disjoint bits even
        // at k = 0, where the second shift drops the entire word.
        let count = |s, other| {
            let rem = cx.node(s);
            if rem.op != OpCode::URem || cx.const_val(rem.b)?.to_u64() != Some(u64::from(wx)) {
                return None;
            }
            let mut q = cx.node(other);
            // Reducing W-k again makes both counts zero at k = 0.
            // Only OR still returns the input in that case.
            if node.op == OpCode::Or && q.op == OpCode::URem && q.b == rem.b {
                q = cx.node(q.a);
            }
            let exact = match q.op {
                OpCode::Sub => q.a == rem.b && q.b == s,
                // On a low mask W, W-k and W XOR k coincide for k < W.
                OpCode::Xor if (wx + 1).is_power_of_two() => {
                    (q.a == rem.b && q.b == s) || (q.b == rem.b && q.a == s)
                }
                _ => false,
            };
            exact.then_some(rem.a)
        };
        let (op, raw) = if let Some(a) = count(s1, s2) {
            (BinOp::RotL, a)
        } else if let Some(a) = count(s2, s1) {
            (BinOp::RotR, a)
        } else {
            return Ok(None);
        };
        let before = cx.len() as u32;
        // A later batch can retain both shifts. Recheck the cost on reuse.
        let rot = r.build(cx, |cx| cx.c_bin(op, x, raw))?;
        let e = if ta {
            r.build(cx, |cx| cx.c_extract(rot, 0, w))?
        } else {
            rot
        };
        return super::finish(
            r,
            cx,
            PassKind::Shuffle,
            n,
            e,
            before,
            &[x, raw],
            if super::alone(r) {
                Fin::FINAL
            } else {
                Fin::PROVISIONAL
            },
        )
        .map(Some);
    }
    let logw = wx.trailing_zeros() as u16;
    let count_w = cx.width_of(s1);
    let hi_mask =
        crate::facts::known::bv_not(&crate::facts::known::low_mask(count_w, u32::from(logw)));
    let (facts1, f1) = super::facts(r, cx, s1)?;
    let (facts2, f2) = super::facts(r, cx, s2)?;
    let bounded = |f: Option<crate::facts::Facts>| {
        f.is_some_and(|fa| {
            crate::facts::known::bv_and(&fa.known().known_zero(), &hi_mask) == hi_mask
        })
    };
    let nonzero = |f: Option<crate::facts::Facts>| {
        f.is_some_and(|fa| !fa.urange().lo().is_zero() || !fa.known().known_one().is_zero())
    };
    let b1 = bounded(facts1);
    let b2 = bounded(facts2);
    if !(b1 || b2) {
        return Ok(None);
    }
    let mut fin = f1.and(f2);
    let before = cx.len() as u32;
    let mut matched = false;
    let mut choose_left_only = false;
    let mut choose_right_only = false;
    if b1 && b2 && (node.op == OpCode::Or || nonzero(facts1) || nonzero(facts2)) {
        // Masked complementary counts `s1, s2 < W` with `s1 + s2 ≡ 0 (mod W)`. For `^` and `+`,
        // `s1 == s2 == 0` would double/cancel `x`, so nonzero is required.
        let p1 = peel_mod_pow2(cx, s1, logw);
        let p2 = peel_mod_pow2(cx, s2, logw);
        let (u1, u2) = if cx.wid(p1) == cx.wid(p2) {
            (p1, p2)
        } else {
            (s1, s2)
        };
        let sum_u = r.build(cx, |cx| cx.c_bin(BinOp::Add, u1, u2))?;
        let sum_form = super::linear::form_of(r, cx, sum_u)?;
        let low_m = crate::facts::known::low_mask(cx.width_of(u1), u32::from(logw));
        let (konst_u, terms_u) = sum_form.konst_terms();
        let mut complementary = crate::facts::known::bv_and(konst_u, &low_m).is_zero()
            && terms_u
                .iter()
                .all(|(_, k)| crate::facts::known::bv_and(k, &low_m).is_zero());
        if complementary {
            fin = fin.and(sum_form.fin);
        } else {
            let neg_u2 = r.build(cx, |cx| cx.c_un(UnOp::Neg, u2))?;
            complementary = super::poly::equal_mod(r, cx, u1, neg_u2, logw)?;
            #[cfg(feature = "mba")]
            if !complementary {
                complementary = super::mba::equal_lanes(r, cx, u1, neg_u2, logw)?;
            }
        }
        matched = complementary;
    }
    if !matched && count_w.bits() > logw {
        // Exact unmasked complementary counts `s1 + s2 == W` with one side bounded `< W`: when
        // the bounded count is `0`, the opposite shift count is `W` (producing `0`), so `|`, `^`,
        // and `+` all agree with rotation without needing `s != 0`.
        let sum_s = r.build(cx, |cx| cx.c_bin(BinOp::Add, s1, s2))?;
        let sum_form = super::linear::form_of(r, cx, sum_s)?;
        let (konst_s, terms_s) = sum_form.konst_terms();
        if terms_s.is_empty() && *konst_s == BitVec::wrapping_from_u64(count_w, u64::from(wx)) {
            fin = fin.and(sum_form.fin);
            matched = true;
            if b1 && !b2 {
                choose_left_only = true;
            } else if b2 && !b1 {
                choose_right_only = true;
            }
        }
    }
    if !matched {
        super::discard(r, cx, before);
        return Ok(None);
    }
    let tree = |i: u32| cx.meta[i as usize].tree;
    let (rop, chosen_s) = if choose_left_only {
        (BinOp::RotL, strip_rot_mask(cx, s1, wx))
    } else if choose_right_only || tree(s2) <= tree(s1) {
        (BinOp::RotR, strip_rot_mask(cx, s2, wx))
    } else {
        (BinOp::RotL, strip_rot_mask(cx, s1, wx))
    };
    let rot = r.build(cx, |cx| cx.c_bin(rop, x, chosen_s))?;
    let e = if ta {
        r.build(cx, |cx| cx.c_extract(rot, 0, w))?
    } else {
        rot
    };
    super::finish(r, cx, PassKind::Shuffle, n, e, before, &[x, chosen_s], fin).map(Some)
}

/// A logical shift zeros exactly the bits wrapping around in a rotation
/// with the same count. AND removes those bits. At counts >= W the shift
/// zeros the whole word, so the result must keep the original shift count.
fn masked_rotation(cx: &Context, id: u32) -> Option<(BinOp, u32, u32, u32)> {
    let n = cx.node(id);
    let (a, b) = (cx.node(n.a), cx.node(n.b));
    let (rot, shift) = match (a.op, b.op) {
        (OpCode::RotL | OpCode::RotR, OpCode::Shl | OpCode::LShr) => (a, b),
        (OpCode::Shl | OpCode::LShr, OpCode::RotL | OpCode::RotR) => (b, a),
        _ => return None,
    };
    let w = u64::from(n.width);
    let count = |id| {
        let v = cx.node(id);
        let divisor = match v.op {
            OpCode::URem => w,
            OpCode::And if w.is_power_of_two() => w - 1,
            _ => return id,
        };
        if cx.const_val(v.b).and_then(|k| k.to_u64()) == Some(divisor) {
            v.a
        } else {
            id
        }
    };
    let op = match (rot.op, shift.op) {
        (OpCode::RotL, OpCode::Shl) => BinOp::Shl,
        (OpCode::RotR, OpCode::LShr) => BinOp::LShr,
        // Construction stores constant right rotations as left rotations.
        (OpCode::RotL, OpCode::LShr) => {
            let k = cx.const_val(shift.b)?.to_u64()?;
            if k >= w || cx.const_val(rot.b)?.to_u64()? != w - k {
                return None;
            }
            return Some((BinOp::LShr, rot.a, shift.a, shift.b));
        }
        _ => return None,
    };
    // Only the rotation uses counts modulo W. Compare residues, then
    // preserve shift.b even if one spelling has an explicit reduction.
    (rot.b == shift.b || count(rot.b) == count(shift.b)).then_some((op, rot.a, shift.a, shift.b))
}

/// The shuffle pass at `n`.
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    if let Some(step) = var_rotate(r, cx, n)? {
        return Ok(step);
    }
    let node = cx.node(n);
    if node.op == OpCode::And
        && cx.meta[n as usize].ops & (bit(OpCode::RotL) | bit(OpCode::RotR)) != 0
        && let Some((op, x, y, count)) = masked_rotation(cx, n)
    {
        let before = cx.len() as u32;
        // A later batch can retain the original rotation and shift.
        let masked = r.build(cx, |cx| cx.c_bin(BinOp::And, x, y))?;
        let e = r.build(cx, |cx| cx.c_bin(op, masked, count))?;
        return super::finish(
            r,
            cx,
            PassKind::Shuffle,
            n,
            e,
            before,
            &[x, y, count],
            if super::alone(r) {
                Fin::FINAL
            } else {
                Fin::PROVISIONAL
            },
        );
    }
    if node.op == OpCode::Popcnt {
        let mut word = node.a;
        while matches!(
            cx.node(word).op,
            OpCode::RotL | OpCode::RotR | OpCode::BitRev | OpCode::Bswap
        ) {
            r.meter.charge(Counter::PassWork, 1)?;
            word = cx.node(word).a;
        }
        if cx.node(word).op == OpCode::Pext {
            let pn = cx.node(word);
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let masked = cx.c_bin(BinOp::And, pn.a, pn.b)?;
                cx.c_un(UnOp::Popcnt, masked)
            })?;
            return super::finish_with(
                r,
                cx,
                PassKind::Shuffle,
                n,
                e,
                before,
                &[pn.a, pn.b],
                Fin::FINAL,
                true,
            );
        }
        if word != node.a {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| cx.c_un(UnOp::Popcnt, word))?;
            return super::finish_with(
                r,
                cx,
                PassKind::Shuffle,
                n,
                e,
                before,
                &[word],
                Fin::FINAL,
                true,
            );
        }
    }
    if matches!(node.op, OpCode::Clz | OpCode::Ctz) && cx.node(node.a).op == OpCode::BitRev {
        let src = cx.node(node.a).a;
        let flip = if node.op == OpCode::Clz {
            UnOp::Ctz
        } else {
            UnOp::Clz
        };
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| cx.c_un(flip, src))?;
        return super::finish_with(
            r,
            cx,
            PassKind::Shuffle,
            n,
            e,
            before,
            &[src],
            Fin::FINAL,
            true,
        );
    }
    let mut pre_declined = Fin::FINAL;
    // `rotl(v * C, left_r)` / `rotr(v * C, r)` where `s = tz(C) > 0` and `left_r >= W - s`:
    // Writing `m = C >>s s` gives `v * C == (v * m) << s`, so rotating left by `W - s + q`
    // yields `((v * m) & low_mask(W - s)) << q` (dropping the mask whenever `v * m` already
    // fits in `W - s` bits, and folding `-(~y) == y + 1` when `m == -1`).
    if matches!(node.op, OpCode::RotL | OpCode::RotR)
        && let Some(r_bv) = cx.const_val(node.b)
        && let Some(r_raw) = r_bv.to_u64()
    {
        let w = cx.width_of(n);
        let wb = u32::from(w.bits());
        let rem = (r_raw % u64::from(wb)) as u32;
        let left_r = if node.op == OpCode::RotL {
            rem
        } else {
            (wb - rem) % wb
        };
        let inner = cx.node(node.a);
        if left_r > 0 && inner.op == OpCode::Mul {
            let mul_pair = match (cx.const_val(inner.a), cx.const_val(inner.b)) {
                (None, Some(c)) if !c.is_zero() => Some((inner.a, c)),
                (Some(c), None) if !c.is_zero() => Some((inner.b, c)),
                _ => None,
            };
            if let Some((v, c_bv)) = mul_pair {
                let s = crate::facts::known::trailing_zeros(&c_bv);
                if s > 0 && s < wb && left_r >= wb - s {
                    let keep_bits = wb - s;
                    let q = left_r - keep_bits;
                    let s_bv = BitVec::wrapping_from_u64(w, u64::from(s));
                    let m = BitVec::bin_unchecked(BinOp::AShr, &c_bv, &s_bv);
                    let one = BitVec::one(w);
                    let simple_m = m == one || m.is_ones();
                    let before = cx.len() as u32;
                    let (prod, stop_id) = if m == one {
                        (v, v)
                    } else if m.is_ones() {
                        let vn = cx.node(v);
                        if vn.op == OpCode::Not {
                            let y = vn.a;
                            let p = r.build(cx, |cx| {
                                let one_c = cx.mk_const(&one)?;
                                cx.c_bin(BinOp::Add, y, one_c)
                            })?;
                            (p, y)
                        } else {
                            let p = r.build(cx, |cx| cx.c_un(UnOp::Neg, v))?;
                            (p, v)
                        }
                    } else {
                        let p = r.build(cx, |cx| {
                            let mc = cx.mk_const(&m)?;
                            cx.c_bin(BinOp::Mul, v, mc)
                        })?;
                        (p, v)
                    };
                    let keep_mask = crate::facts::known::low_mask(w, keep_bits);
                    let hi_mask = crate::facts::known::bv_not(&keep_mask);
                    let (kb_opt, kfin) = super::known(r, cx, prod)?;
                    let fits = kb_opt.is_some_and(|kb| {
                        crate::facts::known::bv_and(&kb.known_zero(), &hi_mask) == hi_mask
                    });
                    if simple_m || fits {
                        let masked = if fits {
                            prod
                        } else {
                            r.build(cx, |cx| {
                                let km = cx.mk_const(&keep_mask)?;
                                cx.c_bin(BinOp::And, prod, km)
                            })?
                        };
                        let e = if q == 0 {
                            masked
                        } else {
                            r.build(cx, |cx| {
                                let qc =
                                    cx.mk_const(&BitVec::wrapping_from_u64(w, u64::from(q)))?;
                                cx.c_bin(BinOp::Shl, masked, qc)
                            })?
                        };
                        let fin = if fits { kfin } else { Fin::FINAL };
                        match super::finish_with(
                            r,
                            cx,
                            PassKind::Shuffle,
                            n,
                            e,
                            before,
                            &[stop_id],
                            fin,
                            simple_m,
                        )? {
                            Step::Normal(f) => pre_declined = pre_declined.and(f),
                            done => return Ok(done),
                        }
                    } else {
                        pre_declined = pre_declined.and(kfin.unchanged());
                        super::discard(r, cx, before);
                    }
                }
            }
        }
    }
    // Reordering the counts preserves saturating shifts and modular rotations even
    // at widths where adding the counts in their own bit width would wrap.
    if matches!(
        node.op,
        OpCode::Shl | OpCode::LShr | OpCode::AShr | OpCode::RotL | OpCode::RotR
    ) {
        let inner = cx.node(node.a);
        if inner.op == node.op
            && cx.order(inner.b, node.b).is_gt()
            && !cx.is_const(node.b)
            && !cx.is_const(inner.b)
        {
            let before = cx.len() as u32;
            let op = node.op.as_bin().unwrap();
            let first = r.build(cx, |cx| cx.c_bin(op, inner.a, node.b))?;
            let e = r.build(cx, |cx| cx.c_bin(op, first, inner.b))?;
            return super::finish_with(
                r,
                cx,
                PassKind::Shuffle,
                n,
                e,
                before,
                &[inner.a, inner.b, node.b],
                Fin::FINAL,
                true,
            );
        }
    }
    if node.width > MAX_WIDTH
        || !traced_op_emit(node.op)
        || node.op == OpCode::Const
        || (node.op == OpCode::Mul && !cx.is_const(node.a) && !cx.is_const(node.b))
    {
        return Ok(Step::Normal(pre_declined));
    }
    let Some(bits) = bits_of(r, cx, n)? else {
        return Ok(Step::Normal(pre_declined));
    };
    let mut atoms: Vec<u32> = bits
        .iter()
        .filter_map(|p| match p {
            Prov::Bit(s, _, _) => Some(*s),
            _ => None,
        })
        .collect();
    atoms.sort_unstable();
    atoms.dedup();
    if atoms.len() > MAX_PIECES || atoms == [n] {
        return Ok(Step::Normal(pre_declined));
    }
    let before = cx.len() as u32;
    let (Some(e), emit_fin) = emit(r, cx, n, &bits)? else {
        return Ok(Step::Normal(pre_declined));
    };
    if e == n {
        super::discard(r, cx, before);
        return Ok(Step::Normal(pre_declined.and(emit_fin.unchanged())));
    }
    r.explain_with(|| crate::engine::Explanation::Shuffle {
        bits: bits
            .iter()
            .map(|b| match *b {
                Prov::Zero => crate::engine::Source::Zero,
                Prov::One => crate::engine::Source::One,
                Prov::Bit(s, j, false) => crate::engine::Source::Bit {
                    of: cx.handle(s),
                    bit: j,
                },
                Prov::Bit(s, j, true) => crate::engine::Source::NotBit {
                    of: cx.handle(s),
                    bit: j,
                },
            })
            .collect(),
    });
    let tie = node.op == OpCode::And && zext_slice(cx, e) && {
        let tree = |i: u32| cx.meta[i as usize].tree;
        tree(e) < tree(n)
    };
    match super::finish_with(
        r,
        cx,
        PassKind::Shuffle,
        n,
        e,
        before,
        &atoms,
        emit_fin,
        tie,
    )? {
        Step::Normal(f) => Ok(Step::Normal(pre_declined.and(f))),
        done => Ok(done),
    }
}

/// Whether `e` is `zext<N>(extract<lo, k>(x))` with `x` not `N` bits wide: a mask keeping the
/// low bits of a slice, as the narrower slice zero-extended. Nothing rewrites that back (the
/// rule `zext_trunc` reads only a truncation of a value of the extension's own width), so the
/// pass commits it on a tie as well, when it is a smaller tree: masks sharing their constant
/// would otherwise each wait for the other to free it, as in the digit product
/// `(trunc<13>(x) & 127) * (extract<7, 13>(y) & 127)`.
fn zext_slice(cx: &Context, e: u32) -> bool {
    let z = cx.node(e);
    if z.op != OpCode::Zext {
        return false;
    }
    let s = cx.node(z.a);
    s.op == OpCode::Extract && cx.wid(s.a) != z.width
}

#[cfg(all(test, feature = "prove"))]
mod extra_tests {
    use crate::{Context, ParseOptions, Width};

    #[test]
    fn var_rotate_recognizes_complementary_bounded_shifts_and_folds_chains() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        for text in [
            // Complementary bounded shifts mod 64
            "let s = k & 63; let c = (0 - s) & 63; (x << c) | (x >>u s) == rotr(x, k)",
            // Chained variable rotates cancel
            "rotl(rotr(x, k & 63), k & 63) == x",
            // Redundant low-bit mask on power-of-two rotate count
            "rotr(x, k & 63) == rotr(x, k)",
            // Causal low-6-bit MBA rotate count equivalence (0x14022a990-style)
            "let %36 = a ^ b; let %37 = (b + 2) ^ a; let %38 = %36 & 61; \
             let %39 = (%38 - (%37 & 61)) * 310 + 0xffffb14a & 62; \
             (x << (10 - ((%36 & 2) + %37 - %38) * 10 & 62) | x >>u %39) == rotr(x, %39)",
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
    fn var_rotate_rejects_unbounded_shift_count_above_width() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        // At s == 65, `c = (64 - s) & 127 = 127`: both shifts are >= 64, so LHS == 0 while RHS == rotr(x, 1).
        let text = "let s = k & 127; let c = (64 - s) & 127; ((x << c) | (x >>u s)) == rotr(x, s)";
        let e = cx.parse(text, &opt).unwrap();
        let out = crate::prove::valid_under_with(&mut cx, e, None, &cfg, &prover).unwrap();
        assert!(
            matches!(out, crate::prove::Outcome::Refuted(_)),
            "expected Refuted for {text}, got {out:?}"
        );
    }
}

#[cfg(test)]
mod provenance_tests {
    use super::{BitRun, bit_runs_of};
    use crate::{BitVec, Context, Error, Width};

    fn slice(src: u32, lo: u16, len: u16, inv: bool) -> BitRun {
        BitRun::Slice { src, lo, len, inv }
    }

    #[test]
    fn bounded_rotations_respect_each_walks_limit() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::new(129)?;
        let x = cx.symbol("x", w)?;
        let k = cx.constant(&BitVec::wrapping_from_u64(w, 7))?;
        let moved = cx.rotl(x, k)?;
        let root = cx.not(moved)?.index();
        for limit in [1, 24, 0, 24] {
            let expected = match limit {
                0 => vec![slice(root, 0, 129, false)],
                1 => vec![slice(moved.index(), 0, 129, true)],
                _ => vec![
                    slice(x.index(), 122, 7, true),
                    slice(x.index(), 0, 122, true),
                ],
            };
            assert_eq!(bit_runs_of(&cx, root, limit), Some(expected));
        }
        Ok(())
    }

    #[test]
    fn discard_a_partial_trace_before_reading_the_next_field() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::new(129)?;
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let k = cx.constant(&BitVec::wrapping_from_u64(w, 64))?;
        let a = cx.shl(x, k)?;
        let b = cx.shl(y, k)?;
        // The first 64 bits agree on zero. At bit 64 the OR has two sources.
        let mixed = cx.or(a, b)?;
        let high = cx.extract(x, 65, Width::W64)?;
        let root = cx.concat(high, mixed)?;
        assert_eq!(
            bit_runs_of(&cx, root.index(), 24),
            Some(vec![
                slice(mixed.index(), 0, 129, false),
                slice(x.index(), 65, 64, false)
            ])
        );
        Ok(())
    }
}
