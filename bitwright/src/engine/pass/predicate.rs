//! Predicates decided by residues (called by the compares pass and `Context::prove`): the
//! opaque predicates of number theory, `x·x != 7·y·y − 1`, `x·(x + 1)` even, an odd square 1
//! modulo 8, a sum of three squares never 7 modulo 8, `x² + 1` never a multiple of 3, however
//! they are combined, and the tests of low bits they disguise.
//!
//! *Low bits.* The low `k` bits of `+ − · neg ~ & | ^`, of left shifts by constants and of
//! extensions depend only on the low `k` bits of the operands, so a choice of each leaf's value
//! modulo `2^k` (a *class*) fixes the low bits of every such term, and every bit of one a mask
//! or a narrow cast keeps within them; a signed remainder by `2^j` keeps the low `j` bits of its
//! dividend (and is 0 where they are). At a class the predicate is evaluated three-valued: a
//! comparison of two terms whose known low bits differ is false, one of two values known in
//! full is decided, anything else is unknown, and `&`, `|` and `select` decide over an unknown
//! operand when the other one decides alone. A class that decides does so for every value in
//! it; one that does not is split by the next bit of each leaf, as Hensel lifting splits a
//! solution modulo `2^k` into those modulo `2^(k+1)`. The predicate is a constant when no class
//! is left undecided and all decided alike: `x·x != 7·y·y − 1` is true because modulo 4 every
//! square is 0 or 1 and `7·y·y − 1` is 2 or 3. A leaf no wider than `k` is known in full, so a
//! predicate over a few narrow values is decided by exhausting them. And one over a single
//! value that its low bits alone decide is that test of them ([`residue_test`]): `(x·x & 7) ==
//! 1` is `x` odd.
//!
//! *Other moduli.* Where the intervals of the operands (from extensions, masks, remainders,
//! squares and constants) show that a sum, difference, product or left shift does not wrap
//! around, unsigned or signed, it is the integers' arithmetic, so residues modulo any `m` decide
//! the same way, every residue of each leaf at once: `urem(zext(a)·zext(a), 7) != 3`, as no
//! square is 3 modulo 7, and `srem(sext(c)·sext(c) + 1, 3) != 0` (a signed remainder of a
//! value that is never negative, or of a multiple, is the residue). A residue reads its value
//! as unsigned or, from a sign extension on, signed; a value never negative reads the same
//! both ways. The moduli tried are the divisors of the predicate's remainders, and 3, 5 and 7
//! for its equalities.
//!
//! Leaves are taken as independent, every combination of their classes, so a decision holds a
//! fortiori for the values they actually take. Each search is bounded, and is tried only where
//! it can conclude: on a predicate with a product of a value with itself (the source of these
//! laws, found by a look that allocates nothing), under an equality of terms whose low bits only
//! low bits decide, in a predicate a few low bits fix in full, or in a remainder of arithmetic
//! that does not wrap. Before any of it the predicate is evaluated at a few points, and a class
//! that stays undecided is tried as a value of its own: two different values end the search.

use super::{Runner, Stop};
use crate::engine::budget::Counter;
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::value::narrow::{self, mask};

/// The most operations (leaves and constants included) a predicate's cone may have.
const MAX_OPS: usize = 48;

/// The most operations a single-leaf low-bit Boolean predicate's cone may have.
const MAX_BOOL_OPS: usize = 128;

/// The fewest operations required before trying single-leaf low-bit Boolean recovery without a
/// non-constant product (avoids churning trivial comparisons).
const MIN_BOOL_OPS: usize = 8;

/// The most leaves.
const MAX_LEAVES: usize = 4;

/// The most undecided classes kept from one bit to the next.
const MAX_CLASSES: usize = 1024;

/// The most operations one search evaluates (classes times the program's length).
const MAX_WORK: u64 = 16_384;

/// The most bits of leaves enumerated to fix a predicate in full.
const EXHAUST_BITS: u32 = 12;

/// The most low bits of one value a predicate recovered as a test of them reads.
const RECOVER_BITS: u32 = 8;

/// The points the predicate is evaluated at first.
const SAMPLES: u64 = 8;

/// The largest modulus other than a power of two.
const MAX_MODULUS: u128 = 1024;

/// One operation of a predicate's cone; operands are indices of earlier operations.
#[derive(Clone, Copy, Debug)]
enum Op {
    Leaf(usize),
    Const(u128),
    Un(UnOp, usize),
    Bin(BinOp, usize, usize),
    Cmp(CmpOp, usize, usize),
    Zext(usize),
    Sext(usize),
    /// The operand and the lowest bit taken.
    Extract(usize, u16),
    /// The high and the low part.
    Concat(usize, usize),
    Select(usize, usize, usize),
}

/// A predicate's cone as a program over its leaves (in post-order, the predicate last).
struct Prog {
    ops: Vec<Op>,
    /// The `Context` node id for each operation (`u32::MAX` for synthetic predicate ops).
    node_ids: Vec<u32>,
    /// The width of each operation's result (at most 128).
    widths: Vec<u16>,
    /// The width of each leaf.
    leaves: Vec<u16>,
    /// The node of each leaf.
    leaf_ids: Vec<u32>,
    /// The leaves each operation depends on (bit `i`: leaf `i`).
    deps: Vec<u8>,
    /// Whether each operation's low bits are a function of the leaves' low bits, at every
    /// number of bits.
    closed: Vec<bool>,
    /// The fewest low bits of every leaf that fix each operation's value in full (at most the
    /// widest leaf's width: every value is fixed by every bit).
    fixed: Vec<u32>,
    /// For every `m >= 1`, the low `m` bits of this operation depend only on the low
    /// `shift[j] + m` bits of every leaf.
    shift: Vec<u32>,
    /// Every bit of this operation at index `>= nz_bits[j]` is statically known to be `0`.
    nz_bits: Vec<u32>,
    /// Whether a product of two values that depend on one leaf is among the operations.
    square: bool,
}

/// What is known of a value at a class (or at a point).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum V {
    /// The value, in full.
    Exact(u128),
    /// Its low bits: `Low(r, b)`, the value is `r` modulo `2^b` (`0 < b <` its width).
    Low(u128, u32),
    /// Its residue modulo the modulus of the search (see [`eval_mod`]).
    Res(u128),
    Unknown,
}

/// Whether node `i` is an operation the programs interpret: its operands and its result at
/// most 128 bits (an extension or a concatenation is wider than what it reads, and a program's
/// values are `u128`s: a wider one is a leaf).
pub(super) fn interpreted(cx: &Context, i: u32) -> bool {
    let node = cx.node(i);
    let op = node.op;
    let ok = match op {
        OpCode::UMulHi | OpCode::SMulHi => node.width <= 64,
        OpCode::Zext | OpCode::Sext | OpCode::Extract | OpCode::Concat | OpCode::Select => true,
        _ => op.as_un().is_some() || op.as_bin().is_some() || op.as_cmp().is_some(),
    };
    ok && node.width <= 128 && node.children().all(|c| cx.wid(c) <= 128)
}

/// A predicate to decide: a 1-bit node, or one `Context::prove` asks about without building it.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Pred {
    /// A 1-bit node.
    Node(u32),
    /// `a op b`.
    Cmp(CmpOp, u32, u32),
    /// `a != 0`.
    NonZero(u32),
    /// Bit `k` of `a`.
    Bit(u32, u16),
}

impl Pred {
    /// The nodes the predicate is built on.
    fn roots(self) -> ([u32; 2], usize) {
        match self {
            Pred::Node(a) | Pred::NonZero(a) | Pred::Bit(a, _) => ([a, a], 1),
            Pred::Cmp(_, a, b) => ([a, b], 2),
        }
    }
}

/// Whether the cones of `roots` (within [`MAX_OPS`] nodes) have a product of two values that
/// are not constants, which every search needs: a look that allocates nothing, before compiling.
fn has_product(cx: &Context, roots: &[u32]) -> bool {
    let mul_bit = crate::engine::dispatch::bit(OpCode::Mul);
    let mut seen = [0u32; MAX_OPS];
    let mut stack = [0u32; MAX_OPS];
    let (mut n, mut top) = (0, 0);
    for &r in roots {
        if cx.meta[r as usize].ops & mul_bit != 0 && !seen[..n].contains(&r) {
            (seen[n], stack[top]) = (r, r);
            n += 1;
            top += 1;
        }
    }
    while top > 0 {
        top -= 1;
        let i = stack[top];
        if cx.const_val(i).is_some() || !interpreted(cx, i) {
            continue;
        }
        let node = cx.node(i);
        if node.op == OpCode::Mul
            && cx.const_val(node.a).is_none()
            && cx.const_val(node.b).is_none()
        {
            return true;
        }
        for c in node.children() {
            if cx.meta[c as usize].ops & mul_bit == 0 || seen[..n].contains(&c) {
                continue;
            }
            if n == MAX_OPS {
                return false;
            }
            (seen[n], stack[top]) = (c, c);
            n += 1;
            top += 1;
        }
    }
    false
}

/// The number of bits up to the highest set bit of `c`.
fn bit_len(c: u128) -> u32 {
    128 - c.leading_zeros()
}

/// Zero-allocation pre-check for single-leaf 1-bit Boolean predicates within [`MAX_BOOL_OPS`].
fn single_leaf_bool_candidate(cx: &Context, root: u32) -> bool {
    if cx.wid(root) != 1 || cx.const_val(root).is_some() || !interpreted(cx, root) {
        return false;
    }
    let mut seen = [0u32; MAX_BOOL_OPS];
    let mut stack = [0u32; MAX_BOOL_OPS];
    seen[0] = root;
    stack[0] = root;
    let (mut n, mut top) = (1, 1);
    let mut leaf: Option<u32> = None;
    while top > 0 {
        top -= 1;
        let i = stack[top];
        if cx.const_val(i).is_some() {
            continue;
        }
        if !interpreted(cx, i) {
            match leaf {
                None => leaf = Some(i),
                Some(prev) if prev == i => {}
                Some(_) => return false,
            }
            continue;
        }
        for c in cx.node(i).children() {
            if seen[..n].contains(&c) {
                continue;
            }
            if n == MAX_BOOL_OPS {
                return false;
            }
            (seen[n], stack[top]) = (c, c);
            n += 1;
            top += 1;
        }
    }
    leaf.is_some() && n >= MIN_BOOL_OPS
}

/// Compiles the cones of the predicate's nodes and the predicate on them, or `None` past the
/// caps.
fn compile(cx: &Context, pred: Pred) -> Option<Prog> {
    compile_bounded(cx, pred, MAX_OPS, MAX_LEAVES)
}

/// Compiles the cones of the predicate's nodes up to `max_ops` operations and `max_leaves`
/// leaves, or `None` past the caps.
fn compile_bounded(cx: &Context, pred: Pred, max_ops: usize, max_leaves: usize) -> Option<Prog> {
    let mut p = Prog {
        ops: Vec::new(),
        node_ids: Vec::new(),
        widths: Vec::new(),
        leaves: Vec::new(),
        leaf_ids: Vec::new(),
        deps: Vec::new(),
        closed: Vec::new(),
        fixed: Vec::new(),
        shift: Vec::new(),
        nz_bits: Vec::new(),
        square: false,
    };
    let mut at: IdMap<u32, usize> = IdMap::default();
    let (roots, len) = pred.roots();
    let mut stack: Vec<(u32, bool)> = roots[..len].iter().rev().map(|&r| (r, false)).collect();
    while let Some((i, done)) = stack.pop() {
        if at.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        let konst = cx.const_val(i);
        let interp = konst.is_none() && interpreted(cx, i);
        if interp && !done {
            stack.push((i, true));
            stack.extend(node.children().map(|c| (c, false)));
            continue;
        }
        let op = if let Some(v) = konst {
            Op::Const(v.to_u128()?)
        } else if interp {
            let a = at[&node.a];
            match node.op {
                OpCode::Zext => Op::Zext(a),
                OpCode::Sext => Op::Sext(a),
                OpCode::Extract => Op::Extract(a, node.b as u16),
                OpCode::Concat => Op::Concat(a, at[&node.b]),
                OpCode::Select => Op::Select(a, at[&node.b], at[&node.c]),
                op => {
                    if let Some(u) = op.as_un() {
                        Op::Un(u, a)
                    } else if let Some(c) = op.as_cmp() {
                        Op::Cmp(c, a, at[&node.b])
                    } else {
                        Op::Bin(op.as_bin()?, a, at[&node.b])
                    }
                }
            }
        } else {
            if p.leaves.len() >= max_leaves {
                return None;
            }
            p.leaves.push(node.width);
            p.leaf_ids.push(i);
            Op::Leaf(p.leaves.len() - 1)
        };
        p.push(op, node.width, i);
        at.insert(i, p.ops.len() - 1);
        if p.ops.len() > max_ops {
            return None;
        }
    }
    match pred {
        Pred::Node(n) => {
            if cx.wid(n) != 1 || at[&n] != p.ops.len() - 1 {
                return None;
            }
        }
        Pred::Cmp(op, a, b) => p.push(Op::Cmp(op, at[&a], at[&b]), 1, u32::MAX),
        Pred::NonZero(a) => {
            p.push(Op::Const(0), cx.wid(a), u32::MAX);
            p.push(Op::Cmp(CmpOp::Ne, at[&a], p.ops.len() - 1), 1, u32::MAX);
        }
        Pred::Bit(a, k) => p.push(Op::Extract(at[&a], k), 1, u32::MAX),
    }
    Some(p)
}

impl Prog {
    /// Appends `op` (of width `w`, from `node_id`) with what is known of it statically.
    fn push(&mut self, op: Op, w: u16, node_id: u32) {
        let konst = |j: usize| match self.ops[j] {
            Op::Const(c) => Some(c),
            _ => None,
        };
        let (deps, closed, fixed, shift, nz_bits) = match op {
            Op::Leaf(i) => (
                1u8 << i,
                true,
                u32::from(self.leaves[i]),
                0,
                u32::from(w),
            ),
            Op::Const(c) => (0, true, 0, 0, bit_len(c)),
            Op::Un(u, a) => {
                let low_ok = matches!(u, UnOp::Not | UnOp::Neg);
                let fixed = self.fixed[a];
                let shift = if low_ok {
                    self.shift[a]
                } else {
                    fixed.saturating_sub(1)
                };
                let nz = match u {
                    UnOp::Popcnt | UnOp::Clz | UnOp::Ctz => bit_len(u128::from(w)),
                    _ => u32::from(w),
                };
                (self.deps[a], low_ok && self.closed[a], fixed, shift, nz)
            }
            Op::Bin(b, x, y) => {
                let (lx, ly) = (self.closed[x], self.closed[y]);
                let both = self.fixed[x].max(self.fixed[y]);
                let closed = match b {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor => {
                        lx && ly
                    }
                    BinOp::Shl => lx && konst(y).is_some(),
                    BinOp::URem => lx && konst(y).is_some_and(|d| d.is_power_of_two()),
                    _ => false,
                };
                let nz = match b {
                    BinOp::And => self.nz_bits[x].min(self.nz_bits[y]),
                    BinOp::Or | BinOp::Xor => self.nz_bits[x].max(self.nz_bits[y]),
                    BinOp::Add => self.nz_bits[x]
                        .max(self.nz_bits[y])
                        .saturating_add(1)
                        .min(u32::from(w)),
                    BinOp::Mul => self.nz_bits[x]
                        .saturating_add(self.nz_bits[y])
                        .min(u32::from(w)),
                    BinOp::Shl => match konst(y) {
                        Some(s) if s >= u128::from(w) => 0,
                        Some(s) => self.nz_bits[x].saturating_add(s as u32).min(u32::from(w)),
                        None => u32::from(w),
                    },
                    BinOp::LShr => match konst(y) {
                        Some(s) if s >= u128::from(w) => 0,
                        Some(s) => self.nz_bits[x].saturating_sub(s as u32),
                        None => self.nz_bits[x],
                    },
                    BinOp::URem => match konst(y) {
                        Some(d) if d.is_power_of_two() => self.nz_bits[x].min(d.trailing_zeros()),
                        _ => u32::from(w),
                    },
                    _ => u32::from(w),
                };
                // A mask (constant or narrow zero-extended value), or a remainder by a power of
                // two, only reads the low `nz` bits of the other operand.
                let fixed = match b {
                    BinOp::And => {
                        let fx = if self.nz_bits[y] == 0 {
                            0
                        } else {
                            self.fixed[x].min(self.shift[x].saturating_add(self.nz_bits[y]))
                        };
                        let fy = if self.nz_bits[x] == 0 {
                            0
                        } else {
                            self.fixed[y].min(self.shift[y].saturating_add(self.nz_bits[x]))
                        };
                        fx.max(fy)
                    }
                    BinOp::URem => match konst(y) {
                        Some(d) if d.is_power_of_two() => {
                            let tz = d.trailing_zeros();
                            if tz == 0 {
                                0
                            } else {
                                self.fixed[x].min(self.shift[x].saturating_add(tz))
                            }
                        }
                        _ => both,
                    },
                    BinOp::Shl | BinOp::LShr => match konst(y) {
                        Some(s) if s >= u128::from(w) => 0,
                        _ => both,
                    },
                    _ => both,
                };
                let shift = match b {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor => {
                        self.shift[x].max(self.shift[y])
                    }
                    BinOp::Shl => match konst(y) {
                        Some(s) if s >= u128::from(w) => 0,
                        Some(_) => self.shift[x],
                        None => fixed.saturating_sub(1),
                    },
                    BinOp::LShr => match konst(y) {
                        Some(s) if s >= u128::from(w) => 0,
                        Some(s) => self.shift[x].saturating_add(s as u32),
                        None => fixed.saturating_sub(1),
                    },
                    BinOp::URem if konst(y).is_some_and(|d| d.is_power_of_two()) => self.shift[x],
                    _ => fixed.saturating_sub(1),
                };
                if b == BinOp::Mul && self.deps[x] & self.deps[y] != 0 {
                    self.square = true;
                }
                (self.deps[x] | self.deps[y], closed, fixed, shift, nz)
            }
            Op::Cmp(_, x, y) => {
                let fixed = self.fixed[x].max(self.fixed[y]);
                (
                    self.deps[x] | self.deps[y],
                    false,
                    fixed,
                    fixed.saturating_sub(1),
                    1,
                )
            }
            Op::Zext(a) => (
                self.deps[a],
                self.closed[a],
                self.fixed[a],
                self.shift[a],
                self.nz_bits[a],
            ),
            Op::Sext(a) => (
                self.deps[a],
                self.closed[a],
                self.fixed[a],
                self.shift[a],
                u32::from(w),
            ),
            Op::Extract(a, lo) => {
                let shift = self.shift[a].saturating_add(u32::from(lo));
                let fixed = self.fixed[a].min(shift.saturating_add(u32::from(w)));
                let nz = self.nz_bits[a]
                    .saturating_sub(u32::from(lo))
                    .min(u32::from(w));
                (self.deps[a], self.closed[a] && lo == 0, fixed, shift, nz)
            }
            Op::Concat(h, l) => {
                let wl = u32::from(self.widths[l]);
                let nz = if self.nz_bits[h] == 0 {
                    self.nz_bits[l]
                } else {
                    wl.saturating_add(self.nz_bits[h]).min(u32::from(w))
                };
                (
                    self.deps[h] | self.deps[l],
                    self.closed[h] && self.closed[l],
                    self.fixed[h].max(self.fixed[l]),
                    self.shift[h].max(self.shift[l]),
                    nz,
                )
            }
            Op::Select(c, a, b) => {
                let fixed = self.fixed[c].max(self.fixed[a]).max(self.fixed[b]);
                let shift = self.fixed[c]
                    .saturating_sub(1)
                    .max(self.shift[a])
                    .max(self.shift[b]);
                (
                    self.deps[c] | self.deps[a] | self.deps[b],
                    false,
                    fixed,
                    shift,
                    self.nz_bits[a].max(self.nz_bits[b]),
                )
            }
        };
        // A value of `w` bits is fixed by `shift + w` low bits of every leaf.
        let fixed = if deps == 0 {
            0
        } else {
            fixed.min(shift.saturating_add(u32::from(w)))
        };
        let shift = if deps == 0 {
            0
        } else {
            shift.min(fixed.saturating_sub(1))
        };
        self.ops.push(op);
        self.node_ids.push(node_id);
        self.widths.push(w);
        self.deps.push(deps);
        self.closed.push(closed || deps == 0);
        self.fixed.push(fixed);
        self.shift.push(shift);
        self.nz_bits.push(nz_bits);
    }

    /// Whether the search over the low bits can conclude (with a product of a value with
    /// itself): a predicate a few low bits of each leaf fix in full, or an equality of terms
    /// whose low bits only low bits decide (or a signed remainder of one by a power of two,
    /// which keeps them).
    fn low_bits_decide(&self) -> bool {
        let k = self.fixed[self.ops.len() - 1];
        let bits: u32 = self.leaves.iter().map(|&w| u32::from(w).min(k)).sum();
        let lowish = |j: usize| {
            self.closed[j]
                || matches!(self.ops[j], Op::Bin(BinOp::SRem, a, d)
                    if self.closed[a] && matches!(self.ops[d], Op::Const(c) if c.is_power_of_two()))
        };
        bits <= EXHAUST_BITS
            || self.ops.iter().any(|op| {
                matches!(*op, Op::Cmp(CmpOp::Eq | CmpOp::Ne, a, b)
                    if lowish(a) && lowish(b) && self.deps[a] | self.deps[b] != 0)
            })
    }
}

// ----- low bits ---------------------------------------------------------------------------------

/// A value of width `w` whose low `b` bits are `r`: known in full when they cover it.
#[inline]
fn low(r: u128, b: u32, w: u16) -> V {
    if b >= u32::from(w) {
        V::Exact(r & mask(w))
    } else if b == 0 {
        V::Unknown
    } else {
        V::Low(r & mask(b as u16), b)
    }
}

/// The known low bits of a value and how many there are (every bit of one known in full).
#[inline]
fn bits(v: V) -> Option<(u128, u32)> {
    match v {
        V::Exact(x) => Some((x, 128)),
        V::Low(r, b) => Some((r, b)),
        _ => None,
    }
}

/// The sign extension of `v` from `from` bits to `to`.
fn sext(v: u128, from: u16, to: u16) -> u128 {
    (narrow::signed(v, from) as u128) & mask(to)
}

/// Whether `c` has no bit at `b` or above.
#[inline]
fn below(c: u128, b: u32) -> bool {
    b >= 128 || c >> b == 0
}

/// `op` over `x` and `y` at width `w`, from their low bits.
fn bin_low(op: BinOp, w: u16, x: V, y: V) -> V {
    use V::{Exact, Unknown};
    if let (Exact(u), Exact(v)) = (x, y) {
        return if narrow::bin_supported(op, w) {
            Exact(narrow::bin(op, w, u, v))
        } else {
            Unknown
        };
    }
    let both = bits(x)
        .zip(bits(y))
        .map(|((u, a), (v, b))| (u, v, a.min(b)));
    let ones = mask(w);
    match op {
        BinOp::Add => both.map_or(Unknown, |(u, v, b)| low(u.wrapping_add(v), b, w)),
        BinOp::Sub => both.map_or(Unknown, |(u, v, b)| low(u.wrapping_sub(v), b, w)),
        BinOp::Mul => {
            if x == Exact(0) || y == Exact(0) {
                return Exact(0);
            }
            // A factor with `t` low zero bits lifts the other's known bits by `t`.
            let lift = |c: V, o: V| match c {
                Exact(c) => {
                    let (r, b) = bits(o).unwrap_or((0, 0));
                    Some(low(c.wrapping_mul(r), (b + c.trailing_zeros()).min(128), w))
                }
                _ => None,
            };
            lift(x, y)
                .or_else(|| lift(y, x))
                .unwrap_or_else(|| both.map_or(Unknown, |(u, v, b)| low(u.wrapping_mul(v), b, w)))
        }
        BinOp::And => match (x, y) {
            (Exact(0), _) | (_, Exact(0)) => Exact(0),
            // A mask clears what it does not keep: in full when it keeps only known bits, and its
            // low zero bits whatever the other operand is.
            (Exact(c), o) | (o, Exact(c)) => match bits(o) {
                Some((r, b)) if below(c, b) => Exact(c & r),
                Some((r, b)) => low(c & r, b, w),
                None => low(0, c.trailing_zeros(), w),
            },
            _ => both.map_or(Unknown, |(u, v, b)| low(u & v, b, w)),
        },
        BinOp::Or => match (x, y) {
            (Exact(c), _) | (_, Exact(c)) if c == ones => Exact(ones),
            (Exact(c), o) | (o, Exact(c)) if bits(o).is_none() => low(c, c.trailing_ones(), w),
            _ => both.map_or(Unknown, |(u, v, b)| low(u | v, b, w)),
        },
        BinOp::Xor => both.map_or(Unknown, |(u, v, b)| low(u ^ v, b, w)),
        BinOp::Shl => match y {
            Exact(s) if s >= u128::from(w) => Exact(0),
            Exact(s) => {
                let (r, b) = bits(x).unwrap_or((0, 0));
                low(r << s, (b + s as u32).min(128), w)
            }
            _ if x == Exact(0) => Exact(0),
            _ => Unknown,
        },
        BinOp::LShr if x == Exact(0) => Exact(0),
        // A right shift by a constant moves known bits down.
        BinOp::LShr | BinOp::AShr => match (y, bits(x)) {
            (Exact(s), Some((r, b))) if s < u128::from(b) => low(r >> s, b - s as u32, w),
            _ => Unknown,
        },
        BinOp::URem | BinOp::SRem if x == Exact(0) => Exact(0),
        // Modulo a power of two: the low bits.
        BinOp::URem => match (y, bits(x)) {
            (Exact(d), Some((r, b))) if d.is_power_of_two() => {
                let j = d.trailing_zeros();
                if j <= b {
                    Exact(r & (d - 1))
                } else {
                    low(r, b, w)
                }
            }
            _ => Unknown,
        },
        // The signed remainder by a positive power of two `2^j` is the dividend modulo `2^j`
        // up to its sign: its low `j` bits are the dividend's, and it is 0 where they are.
        BinOp::SRem => match (y, bits(x)) {
            (Exact(d), Some((r, b))) if d.is_power_of_two() && d <= ones >> 1 => {
                let j = d.trailing_zeros();
                if j <= b && r & (d - 1) == 0 {
                    Exact(0)
                } else {
                    low(r, b.min(j), w)
                }
            }
            _ => Unknown,
        },
        _ => Unknown,
    }
}

/// The value of `p` at the class whose leaves have low `k` bits `leaf` (every leaf in full at
/// `k = 128`); `vals` is scratch.
fn eval_low(p: &Prog, k: u32, leaf: &[u128], vals: &mut [V]) -> V {
    use V::{Exact, Low, Unknown};
    for (j, op) in p.ops.iter().enumerate() {
        let w = p.widths[j];
        vals[j] = match *op {
            Op::Leaf(i) => low(leaf[i], k, p.leaves[i]),
            Op::Const(c) => Exact(c),
            Op::Un(u, a) => match vals[a] {
                Exact(v) => Exact(narrow::un(u, w, v)),
                Low(r, b) => match u {
                    UnOp::Not => low(!r, b, w),
                    UnOp::Neg => low(r.wrapping_neg(), b, w),
                    UnOp::Ctz if r != 0 => Exact(u128::from(r.trailing_zeros())),
                    _ => Unknown,
                },
                _ => Unknown,
            },
            Op::Bin(b, x, y) => bin_low(b, w, vals[x], vals[y]),
            Op::Cmp(c, x, y) => match (vals[x], vals[y]) {
                (Exact(u), Exact(v)) => Exact(u128::from(narrow::cmp(c, p.widths[x], u, v))),
                (u, v) if matches!(c, CmpOp::Eq | CmpOp::Ne) => match (bits(u), bits(v)) {
                    // Low bits both know that differ.
                    (Some((a, ba)), Some((b, bb))) if (a ^ b) & mask(ba.min(bb) as u16) != 0 => {
                        Exact(u128::from(c == CmpOp::Ne))
                    }
                    _ => Unknown,
                },
                _ => Unknown,
            },
            // The low bits of a value stay its low bits at any wider width.
            Op::Zext(a) => vals[a],
            Op::Sext(a) => match vals[a] {
                Exact(v) => Exact(sext(v, p.widths[a], w)),
                v => v,
            },
            Op::Extract(a, lo) => match vals[a] {
                Exact(v) => Exact((v >> lo) & mask(w)),
                Low(r, b) if u32::from(lo) < b => low(r >> lo, b - u32::from(lo), w),
                _ => Unknown,
            },
            Op::Concat(h, l) => {
                let wl = p.widths[l];
                match (vals[h], vals[l]) {
                    (Exact(hv), Exact(lv)) => Exact((hv << wl) | lv),
                    (_, Low(r, b)) => Low(r, b),
                    (hv, Exact(lv)) => match bits(hv) {
                        Some((r, b)) => low((r << wl) | lv, (u32::from(wl) + b).min(128), w),
                        None => low(lv, u32::from(wl), w),
                    },
                    _ => Unknown,
                }
            }
            Op::Select(c, a, b) => match vals[c] {
                Exact(0) => vals[b],
                Exact(_) => vals[a],
                _ if vals[a] == vals[b] => vals[a],
                _ => match (bits(vals[a]), bits(vals[b])) {
                    // The low bits the two arms agree on.
                    (Some((u, bu)), Some((v, bv))) => {
                        low(u, bu.min(bv).min((u ^ v).trailing_zeros()), w)
                    }
                    _ => Unknown,
                },
            },
        };
    }
    vals[p.ops.len() - 1]
}

/// A point: leaf `i`'s value at sample `s` (all zeros, all ones, one, then pseudorandom).
fn sample(s: u64, i: usize) -> u128 {
    let mix = |z: u64| {
        let mut z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    match s {
        0 => 0,
        1 => u128::MAX,
        2 => 1,
        _ => {
            let z = s << 8 | i as u64;
            u128::from(mix(z)) << 64 | u128::from(mix(!z))
        }
    }
}

/// The predicate's value at a point (`None` never happens: every operation is evaluated in full
/// on values known in full).
fn at_point(p: &Prog, leaf: &[u128], vals: &mut [V]) -> Option<bool> {
    match eval_low(p, 128, leaf, vals) {
        V::Exact(v) => Some(v != 0),
        _ => None,
    }
}

/// The search over the low bits: `Some(seen)` when every class decides the predicate as the
/// sample points did. `work` counts the classes and points evaluated.
fn search_low(p: &Prog, seen: bool, work: &mut u64) -> Option<bool> {
    let n = p.leaves.len();
    if n == 0 {
        // No leaves: the points decided it.
        return Some(seen);
    }
    let limit = *work + MAX_WORK / p.ops.len() as u64;
    let mut vals = vec![V::Unknown; p.ops.len()];
    // Undecided classes, `n` residues each; at first one class with no bits.
    let mut live: Vec<u128> = vec![0; n];
    let mut next: Vec<u128> = Vec::new();
    let mut class = vec![0u128; n];
    let top = p.leaves.iter().copied().max().unwrap_or(0);
    for k in 1..=u32::from(top) {
        let grow: Vec<usize> = (0..n).filter(|&i| u32::from(p.leaves[i]) >= k).collect();
        let classes = live.len() / n;
        let children = classes << grow.len();
        if children > MAX_CLASSES || *work + children as u64 + 1 > limit {
            return None;
        }
        *work += children as u64 + 1;
        next.clear();
        let bit = 1u128 << (k - 1);
        for c in 0..classes {
            for pick in 0..1usize << grow.len() {
                class.copy_from_slice(&live[c * n..(c + 1) * n]);
                for (j, &i) in grow.iter().enumerate() {
                    if pick >> j & 1 == 1 {
                        class[i] |= bit;
                    }
                }
                match eval_low(p, k, &class, &mut vals) {
                    V::Exact(v) if (v != 0) == seen => {}
                    V::Exact(_) => return None,
                    _ => next.extend_from_slice(&class),
                }
            }
        }
        if next.is_empty() {
            return Some(seen);
        }
        // An undecided class as a value of its own (its residues, the higher bits zero): a
        // point where the predicate has the other value ends the search.
        class.copy_from_slice(&next[..n]);
        if at_point(p, &class, &mut vals) != Some(seen) {
            return None;
        }
        core::mem::swap(&mut live, &mut next);
    }
    None
}

// ----- other moduli -----------------------------------------------------------------------------

/// Every bit up to the highest of `x`: the largest value with no bit above it.
#[inline]
fn smear(x: u128) -> u128 {
    if x == 0 {
        0
    } else {
        u128::MAX >> x.leading_zeros()
    }
}

/// How a residue modulo `m` reads a value's bits: as an unsigned or a signed integer (the
/// same integer for a value never negative).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Read {
    U,
    S,
}

/// What the search modulo `m` knows of each operation statically: the unsigned and the signed
/// interval of its value, and the reading in which its value is an integer its operands'
/// determine, if there is one (a sum, difference, product or left shift that cannot wrap in
/// that reading, an extension, a mask that keeps the value, a leaf).
struct Ranges {
    u: Vec<(u128, u128)>,
    s: Vec<(i128, i128)>,
    read: Vec<Option<Read>>,
    /// Whether it is a sum, difference, product or left shift that does not wrap in its reading.
    exact: Vec<bool>,
    /// Whether the operation is a constant (whose residue is known in either reading).
    konst: Vec<bool>,
}

impl Ranges {
    /// Whether operation `j` is never negative: both readings are one integer.
    fn nonneg(&self, j: usize) -> bool {
        self.s[j].0 >= 0
    }

    /// Whether operation `j` has a residue in reading `r`.
    fn reads(&self, j: usize, r: Read) -> bool {
        self.konst[j] || self.read[j] == Some(r) || (self.read[j].is_some() && self.nonneg(j))
    }
}

/// The signed bounds of width `w`.
fn signed_bounds(w: u16) -> (i128, i128) {
    let smax = (mask(w) >> 1) as i128;
    (-smax - 1, smax)
}

/// The intervals and readings of [`Ranges`].
fn ranges(p: &Prog) -> Ranges {
    let n = p.ops.len();
    let mut r = Ranges {
        u: Vec::with_capacity(n),
        s: Vec::with_capacity(n),
        read: Vec::with_capacity(n),
        exact: vec![false; n],
        konst: p.ops.iter().map(|op| matches!(op, Op::Const(_))).collect(),
    };
    // A leaf only sign-extended reads as signed.
    let mut uses = vec![(false, false); p.leaves.len()];
    for op in &p.ops {
        let mut note = |j: usize, signed: bool| {
            if let Op::Leaf(i) = p.ops[j] {
                if signed {
                    uses[i].1 = true;
                } else {
                    uses[i].0 = true;
                }
            }
        };
        match *op {
            Op::Sext(a) => note(a, true),
            Op::Leaf(_) | Op::Const(_) => {}
            Op::Un(_, a) | Op::Zext(a) | Op::Extract(a, _) => note(a, false),
            Op::Bin(_, a, b) | Op::Cmp(_, a, b) | Op::Concat(a, b) => {
                note(a, false);
                note(b, false);
            }
            Op::Select(c, a, b) => {
                note(c, false);
                note(a, false);
                note(b, false);
            }
        }
    }
    for (j, op) in p.ops.iter().enumerate() {
        let w = p.widths[j];
        let (smin, smax) = signed_bounds(w);
        let full = (0, mask(w));
        // The signed interval of a value whose unsigned one is `u`.
        let from_u = |u: (u128, u128)| {
            if u.1 <= smax as u128 {
                (u.0 as i128, u.1 as i128)
            } else {
                (smin, smax)
            }
        };
        let (u, s, read) = match *op {
            Op::Leaf(i) => {
                let read = if uses[i] == (false, true) {
                    Read::S
                } else {
                    Read::U
                };
                (full, (smin, smax), Some(read))
            }
            Op::Const(c) => (
                (c, c),
                {
                    let v = narrow::signed(c, w);
                    (v, v)
                },
                None,
            ),
            Op::Un(UnOp::Not, a) => {
                let u = (!r.u[a].1 & mask(w), !r.u[a].0 & mask(w));
                (u, (-1 - r.s[a].1, -1 - r.s[a].0), None)
            }
            Op::Un(UnOp::Popcnt | UnOp::Clz | UnOp::Ctz, _) => {
                let u = (0, u128::from(w));
                (u, from_u(u), None)
            }
            Op::Un(..) => (full, (smin, smax), None),
            Op::Cmp(..) => ((0, 1), (0, 1), None),
            Op::Bin(b, x, y) => {
                let ((xl, xh), (yl, yh)) = (r.u[x], r.u[y]);
                let ((sxl, sxh), (syl, syh)) = (r.s[x], r.s[y]);
                let square = x == y;
                // Without wraparound, unsigned: the operands' unsigned integers.
                let fits = |v: Option<u128>| v.filter(|&v| v <= mask(w));
                let unsigned = match b {
                    BinOp::Add => fits(xh.checked_add(yh)).map(|h| (xl + yl, h)),
                    BinOp::Sub => (xl >= yh).then(|| (xl - yh, xh - yl)),
                    BinOp::Mul => fits(xh.checked_mul(yh)).map(|h| (xl * yl, h)),
                    BinOp::Shl if yl == yh && yl < u128::from(w) => {
                        let sh = yl as u32;
                        (xh.leading_zeros() >= sh + (128 - u32::from(w)))
                            .then(|| (xl << sh, xh << sh))
                    }
                    _ => None,
                };
                // And signed: the operands' signed integers.
                let sfits = |l: Option<i128>, h: Option<i128>| {
                    l.zip(h).filter(|&(l, h)| smin <= l && h <= smax)
                };
                let signed = match b {
                    BinOp::Add => sfits(sxl.checked_add(syl), sxh.checked_add(syh)),
                    BinOp::Sub => sfits(sxl.checked_sub(syh), sxh.checked_sub(syl)),
                    BinOp::Mul if square => {
                        let (a, c) = (sxl.unsigned_abs(), sxh.unsigned_abs());
                        let lo = if sxl <= 0 && 0 <= sxh { 0 } else { a.min(c) };
                        let sq = |v: u128| v.checked_mul(v).and_then(|v| i128::try_from(v).ok());
                        sfits(sq(lo), sq(a.max(c)))
                    }
                    BinOp::Mul => {
                        let ends = [
                            sxl.checked_mul(syl),
                            sxl.checked_mul(syh),
                            sxh.checked_mul(syl),
                            sxh.checked_mul(syh),
                        ];
                        if ends.iter().all(Option::is_some) {
                            let ends = ends.map(|e| e.unwrap_or(0));
                            sfits(ends.iter().min().copied(), ends.iter().max().copied())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                // The reading in which it does not wrap, the one its operands' residues are in
                // first (a factor that is a multiple of the modulus needs no residue of the
                // other).
                let provides_u = r.reads(x, Read::U) && r.reads(y, Read::U);
                let provides_s = r.reads(x, Read::S) && r.reads(y, Read::S);
                let pick = [
                    (Read::U, unsigned.is_some() && provides_u),
                    (Read::S, signed.is_some() && provides_s),
                    (Read::U, unsigned.is_some()),
                    (Read::S, signed.is_some()),
                ]
                .into_iter()
                .find_map(|(rd, ok)| ok.then_some(rd));
                if let (Some(Read::U), Some(u)) = (pick, unsigned) {
                    r.exact[j] = true;
                    (u, from_u(u), Some(Read::U))
                } else if let (Some(Read::S), Some(sv)) = (pick, signed) {
                    r.exact[j] = true;
                    let u = if sv.0 >= 0 {
                        (sv.0 as u128, sv.1 as u128)
                    } else {
                        full
                    };
                    (u, sv, Some(Read::S))
                } else {
                    let u = match b {
                        BinOp::And => (0, xh.min(yh)),
                        BinOp::Or => (xl.max(yl), smear(xh | yh)),
                        BinOp::Xor => (0, smear(xh | yh)),
                        BinOp::LShr if yl == yh && yl < u128::from(w) => (xl >> yl, xh >> yl),
                        BinOp::LShr => (0, xh),
                        BinOp::UDiv if yl > 0 => (xl / yh, xh / yl),
                        BinOp::URem if yl > 0 => (0, xh.min(yh - 1)),
                        BinOp::URem => (0, xh),
                        _ => unsigned.unwrap_or(full),
                    };
                    let s = match b {
                        // A remainder by a positive divisor has the dividend's sign, and is
                        // smaller in magnitude than the divisor.
                        BinOp::SRem if syl > 0 => (
                            if sxl < 0 { sxl.max(1 - syh) } else { 0 },
                            if sxh > 0 { sxh.min(syh - 1) } else { 0 },
                        ),
                        _ => signed.unwrap_or_else(|| from_u(u)),
                    };
                    // A mask that keeps every bit the value may have keeps the value.
                    let read = match (b, p.ops[x], p.ops[y]) {
                        (BinOp::And, _, Op::Const(c)) if smear(xh) & !c == 0 => r.read[x],
                        (BinOp::And, Op::Const(c), _) if smear(yh) & !c == 0 => r.read[y],
                        _ => None,
                    };
                    (u, s, read)
                }
            }
            Op::Zext(a) => {
                let read = r.reads(a, Read::U).then_some(Read::U);
                (r.u[a], from_u(r.u[a]), read)
            }
            Op::Sext(a) => {
                let wa = p.widths[a];
                let u = if r.u[a].1 <= mask(wa) >> 1 {
                    r.u[a]
                } else {
                    full
                };
                (u, r.s[a], r.reads(a, Read::S).then_some(Read::S))
            }
            Op::Extract(a, lo) => {
                if lo == 0 && r.u[a].1 <= mask(w) {
                    let read = r.reads(a, Read::U).then_some(Read::U);
                    (r.u[a], from_u(r.u[a]), read)
                } else {
                    let u = (0, (r.u[a].1 >> lo).min(mask(w)));
                    (u, from_u(u), None)
                }
            }
            Op::Concat(h, l) => {
                let wl = p.widths[l];
                let u = (r.u[h].0 << wl | r.u[l].0, r.u[h].1 << wl | r.u[l].1);
                let read = (r.u[h].1 == 0 && r.reads(l, Read::U)).then_some(Read::U);
                (u, from_u(u), read)
            }
            Op::Select(_, a, b) => {
                let u = (r.u[a].0.min(r.u[b].0), r.u[a].1.max(r.u[b].1));
                let s = (r.s[a].0.min(r.s[b].0), r.s[a].1.max(r.s[b].1));
                let read = [Read::U, Read::S]
                    .into_iter()
                    .find(|&x| r.reads(a, x) && r.reads(b, x));
                (u, s, read)
            }
        };
        r.u.push(u);
        r.s.push(s);
        r.read.push(read);
    }
    r
}

/// The residue modulo `m` of operation `j`'s value in reading `want`, if known.
#[inline]
fn residue(p: &Prog, r: &Ranges, vals: &[V], j: usize, want: Read, m: u128) -> Option<u128> {
    match vals[j] {
        V::Exact(x) => Some(match want {
            Read::U => x % m,
            Read::S => narrow::signed(x, p.widths[j]).rem_euclid(m as i128) as u128,
        }),
        V::Res(v) if r.reads(j, want) => Some(v),
        _ => None,
    }
}

/// The value of `p` modulo `m` where each leaf has residue (or, if narrower than `m`, value)
/// `leaf`: an operation's residue is that of its integer in its reading.
fn eval_mod(p: &Prog, m: u128, r: &Ranges, leaf: &[u128], vals: &mut [V]) -> V {
    use V::{Exact, Res, Unknown};
    for (j, op) in p.ops.iter().enumerate() {
        let w = p.widths[j];
        let read = r.read[j];
        // The residue of the operand `a` in this operation's reading, if it has one.
        let res = |vals: &[V], a: usize| read.and_then(|rd| residue(p, r, vals, a, rd, m));
        vals[j] = match *op {
            Op::Leaf(i) => {
                if mask(p.leaves[i]) < m {
                    Exact(leaf[i])
                } else {
                    Res(leaf[i])
                }
            }
            Op::Const(c) => Exact(c),
            Op::Un(u, a) => match vals[a] {
                Exact(v) => Exact(narrow::un(u, w, v)),
                _ => Unknown,
            },
            Op::Bin(b, x, y) => match (b, vals[x], vals[y]) {
                (_, Exact(a), Exact(c)) if narrow::bin_supported(b, w) => {
                    Exact(narrow::bin(b, w, a, c))
                }
                // A multiple of `m` that does not wrap, whatever the other factor (a quotient
                // `udiv(p, d) · d`, say).
                (BinOp::Mul, ..)
                    if r.exact[j]
                        && [x, y]
                            .into_iter()
                            .any(|f| matches!(vals[f], Exact(_)) && res(vals, f) == Some(0)) =>
                {
                    Res(0)
                }
                (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl, ..) if r.exact[j] => {
                    match (b, res(vals, x), vals[y]) {
                        // A wrapless shift is by a constant below the width.
                        (BinOp::Shl, Some(a), Exact(s)) => Res((0..s).fold(a, |v, _| v * 2 % m)),
                        (BinOp::Shl, ..) | (_, None, _) => Unknown,
                        (_, Some(a), _) => match res(vals, y) {
                            Some(c) if b == BinOp::Add => Res((a + c) % m),
                            Some(c) if b == BinOp::Sub => Res((a + m - c) % m),
                            Some(c) => Res(a * c % m),
                            None => Unknown,
                        },
                    }
                }
                // The remainder by a divisor of `m`: of the unsigned integer, or of a signed one
                // by a positive divisor, which is that residue when the dividend is not
                // negative, and 0 when the residue is.
                (BinOp::URem, _, Exact(d)) if d > 0 && m.is_multiple_of(d) => {
                    residue(p, r, vals, x, Read::U, m).map_or(Unknown, |a| Exact(a % d))
                }
                (BinOp::SRem, _, Exact(d)) if d > 0 && d <= mask(w) >> 1 && m.is_multiple_of(d) => {
                    match residue(p, r, vals, x, Read::S, m).map(|a| a % d) {
                        Some(a) if a == 0 || r.nonneg(x) => Exact(a),
                        _ => Unknown,
                    }
                }
                // A mask that keeps every bit the value may have.
                (BinOp::And, u, Exact(c)) if smear(r.u[x].1) & !c == 0 => u,
                (BinOp::And, Exact(c), v) if smear(r.u[y].1) & !c == 0 => v,
                (BinOp::And, Exact(0), _) | (BinOp::And, _, Exact(0)) => Exact(0),
                (BinOp::Or, Exact(c), _) | (BinOp::Or, _, Exact(c)) if c == mask(w) => {
                    Exact(mask(w))
                }
                _ => Unknown,
            },
            Op::Cmp(c, x, y) => match (vals[x], vals[y]) {
                (Exact(u), Exact(v)) => Exact(u128::from(narrow::cmp(c, p.widths[x], u, v))),
                _ if matches!(c, CmpOp::Eq | CmpOp::Ne) => {
                    // Equal bits are equal integers in either reading.
                    let differ = [Read::U, Read::S].into_iter().any(|rd| {
                        matches!((residue(p, r, vals, x, rd, m), residue(p, r, vals, y, rd, m)),
                            (Some(a), Some(b)) if a != b)
                    });
                    if differ {
                        Exact(u128::from(c == CmpOp::Ne))
                    } else {
                        Unknown
                    }
                }
                _ => Unknown,
            },
            Op::Zext(a) => match vals[a] {
                Exact(v) => Exact(v),
                _ => res(vals, a).map_or(Unknown, Res),
            },
            Op::Sext(a) => match vals[a] {
                Exact(v) => Exact(sext(v, p.widths[a], w)),
                _ => res(vals, a).map_or(Unknown, Res),
            },
            Op::Extract(a, lo) => match vals[a] {
                Exact(v) => Exact((v >> lo) & mask(w)),
                _ => res(vals, a).map_or(Unknown, Res),
            },
            Op::Concat(h, l) => match (vals[h], vals[l]) {
                (Exact(hv), Exact(lv)) => Exact((hv << p.widths[l]) | lv),
                _ => res(vals, l).map_or(Unknown, Res),
            },
            Op::Select(c, a, b) => match vals[c] {
                Exact(0) => vals[b],
                Exact(_) => vals[a],
                _ if vals[a] == vals[b] => vals[a],
                _ => match (res(vals, a), res(vals, b)) {
                    (Some(u), Some(v)) if u == v => Res(u),
                    _ => Unknown,
                },
            },
        };
    }
    vals[p.ops.len() - 1]
}

/// The moduli worth a search: the divisors of the remainders and quotients that are not powers
/// of two, and 3, 5 and 7 when an equality has a side the integers' arithmetic computes.
fn moduli(p: &Prog, r: &Ranges) -> Vec<u128> {
    let mut out: Vec<u128> = Vec::new();
    let mut small = false;
    for op in &p.ops {
        match *op {
            Op::Bin(BinOp::URem | BinOp::SRem | BinOp::UDiv | BinOp::SDiv, _, d) => {
                if let Op::Const(d) = p.ops[d]
                    && d > 2
                    && !d.is_power_of_two()
                    && d <= MAX_MODULUS
                    && !out.contains(&d)
                {
                    out.push(d);
                }
            }
            Op::Cmp(CmpOp::Eq | CmpOp::Ne, a, b) => small |= r.exact[a] || r.exact[b],
            _ => {}
        }
    }
    if small {
        for m in [3, 5, 7] {
            if !out.contains(&m) {
                out.push(m);
            }
        }
    }
    out
}

/// The search modulo `m`: every combination of the leaves' residues (or values) at once.
/// `work` counts the combinations evaluated.
fn search_mod(p: &Prog, m: u128, r: &Ranges, seen: bool, work: &mut u64) -> Option<bool> {
    let n = p.leaves.len();
    let counts: Vec<u128> = p
        .leaves
        .iter()
        .map(|&w| if mask(w) < m { mask(w) + 1 } else { m })
        .collect();
    let total = counts
        .iter()
        .try_fold(1u128, |t, &c| t.checked_mul(c))
        .filter(|&t| t <= u128::from(MAX_WORK / p.ops.len() as u64))?;
    let mut vals = vec![V::Unknown; p.ops.len()];
    let mut leaf = vec![0u128; n];
    for _ in 0..total {
        *work += 1;
        match eval_mod(p, m, r, &leaf, &mut vals) {
            V::Exact(v) if (v != 0) == seen => {}
            _ => return None,
        }
        // The next combination, the first leaf fastest.
        for i in 0..n {
            leaf[i] += 1;
            if leaf[i] < counts[i] {
                break;
            }
            leaf[i] = 0;
        }
    }
    Some(seen)
}

/// The value of the predicate if residues show it constant (see the module comment), and the
/// work it took: operations evaluated.
pub(crate) fn constant(cx: &Context, pred: Pred) -> (Option<bool>, u64) {
    let (roots, len) = pred.roots();
    if !has_product(cx, &roots[..len]) {
        return (None, MAX_OPS as u64);
    }
    let Some(p) = compile(cx, pred).filter(|p| p.square) else {
        return (None, 2 * MAX_OPS as u64);
    };
    let len = p.ops.len() as u64;
    let low = p.low_bits_decide();
    let ranges = ranges(&p);
    let moduli = moduli(&p, &ranges);
    if !low && moduli.is_empty() {
        return (None, 3 * len);
    }
    // A few points first: two values there and it is not a constant.
    let mut vals = vec![V::Unknown; p.ops.len()];
    let mut seen = None;
    let mut leaf = vec![0u128; p.leaves.len()];
    for s in 0..SAMPLES {
        for (i, l) in leaf.iter_mut().enumerate() {
            *l = sample(s, i);
        }
        let v = at_point(&p, &leaf, &mut vals);
        if v.is_none() || (seen.is_some() && v != seen) {
            return (None, (s + 3) * len);
        }
        seen = v;
    }
    let Some(seen) = seen else {
        return (None, (SAMPLES + 2) * len);
    };
    let mut work = SAMPLES + 2;
    let mut out = if low {
        search_low(&p, seen, &mut work)
    } else {
        None
    };
    for &m in &moduli {
        if out.is_some() {
            break;
        }
        out = search_mod(&p, m, &ranges, seen, &mut work);
    }
    (out, work * len)
}

/// Result of recovering a single-leaf 1-bit predicate decided by at most [`RECOVER_BITS`] low bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LowBitRecovery {
    /// Identically `true` or `false` on all inputs.
    Const(bool),
    /// Depends only on `extract<lo, width>(leaf)` with truth table `truth` of length `1 << width`.
    Window {
        leaf: u32,
        lo: u16,
        width: u16,
        truth: Vec<bool>,
    },
}

/// A predicate over one value that only its low bits decide, recovered either as a constant
/// truth value or as a test of the minimal contiguous bit window `extract<lo, width>(x)`.
/// Handles both product-based residue disguises (e.g. `(x·x & 7) == 1` -> `trunc<1>(x)`) and
/// larger single-leaf low-bit Boolean MBA predicates up to [`MAX_BOOL_OPS`] operations.
pub(super) fn low_bit_recover(cx: &Context, n: u32) -> (Option<LowBitRecovery>, u64) {
    let has_prod = has_product(cx, &[n]);
    let single_bool = !has_prod && single_leaf_bool_candidate(cx, n);
    if !has_prod && !single_bool {
        return (None, MAX_OPS as u64);
    }
    let max_ops = if single_bool { MAX_BOOL_OPS } else { MAX_OPS };
    let Some(p) = compile_bounded(cx, Pred::Node(n), max_ops, 1) else {
        return (None, 2 * max_ops as u64);
    };
    let len = p.ops.len() as u64;
    if p.leaves.len() != 1 {
        return (None, 3 * len);
    }
    let leaf_w = u32::from(p.leaves[0]);
    let k = p.fixed[p.ops.len() - 1].min(leaf_w);
    if k > RECOVER_BITS || (!single_bool && p.ops.len() < MIN_BOOL_OPS && (k == 0 || k >= leaf_w)) {
        return (None, 3 * len);
    }
    // Evaluate the truth table over the leaf's low `k` bits.
    let size = 1usize << k;
    let mut vals = vec![V::Unknown; p.ops.len()];
    let mut table = vec![false; size];
    for (r, t) in table.iter_mut().enumerate() {
        match eval_low(&p, k, &[r as u128], &mut vals) {
            V::Exact(v) => *t = v != 0,
            _ => return (None, (r as u64 + 4) * len),
        }
    }
    let work = (size as u64 + 3) * len;
    if table.iter().all(|&t| t) {
        return (Some(LowBitRecovery::Const(true)), work);
    }
    if !table.iter().any(|&t| t) {
        return (Some(LowBitRecovery::Const(false)), work);
    }
    // Helper: minimal contiguous bit window `(lo, width, reduced)` covering all influential bits.
    let min_window = |tbl: &[bool]| -> (u16, u16, Vec<bool>) {
        let mut lo = k;
        let mut hi = 0u32;
        for b in 0..k {
            let bit = 1usize << b;
            if (0..size).any(|r| (r & bit) == 0 && tbl[r] != tbl[r | bit]) {
                lo = lo.min(b);
                hi = hi.max(b);
            }
        }
        let width = hi - lo + 1;
        let reduced: Vec<bool> = (0..(1usize << width))
            .map(|idx| tbl[idx << lo])
            .collect();
        (lo as u16, width as u16, reduced)
    };
    let is_single_cmp = |w: u16, tbl: &[bool]| -> bool {
        if w == 1 {
            return true;
        }
        let n = tbl.len();
        let transitions = (0..n).filter(|&i| tbl[i] != tbl[(i + 1) % n]).count();
        transitions <= 2
    };

    let (mut best_leaf, mut best_lo, mut best_w, mut best_truth) = {
        let (lo, w, red) = min_window(&table);
        (p.leaf_ids[0], lo, w, red)
    };
    // If the leaf's truth table is scattered (e.g. predicate is a simple bit-window test on an
    // affine transform `u = a * leaf + b` with odd `a`), check low-bit-closed sub-nodes `u`
    // whose low `k` bits biject with `leaf`'s low `k` bits.
    if !is_single_cmp(best_w, &best_truth) && k > 0 {
        let mask_k = (size - 1) as u128;
        let candidates: Vec<usize> = p
            .ops
            .iter()
            .enumerate()
            .filter_map(|(idx, op)| {
                (p.closed[idx]
                    && p.deps[idx] != 0
                    && u32::from(p.widths[idx]) >= k
                    && p.node_ids[idx] != u32::MAX
                    && p.node_ids[idx] != p.leaf_ids[0]
                    && matches!(
                        op,
                        Op::Bin(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Xor, _, _)
                    ))
                .then_some(idx)
            })
            .collect();
        if !candidates.is_empty() {
            let mut u_vals: Vec<Vec<usize>> = vec![vec![0; size]; candidates.len()];
            let mut ok = vec![true; candidates.len()];
            for r in 0..size {
                let _ = eval_low(&p, k, &[r as u128], &mut vals);
                for (ci, &u_idx) in candidates.iter().enumerate() {
                    if !ok[ci] {
                        continue;
                    }
                    match bits(vals[u_idx]) {
                        Some((uv, kb)) if kb >= k => u_vals[ci][r] = (uv & mask_k) as usize,
                        _ => ok[ci] = false,
                    }
                }
            }
            let mut seen = vec![false; size];
            let mut u_table = vec![false; size];
            for (ci, &u_idx) in candidates.iter().enumerate() {
                if !ok[ci] {
                    continue;
                }
                seen.fill(false);
                let mut bijective = true;
                for r in 0..size {
                    let ur = u_vals[ci][r];
                    if seen[ur] {
                        bijective = false;
                        break;
                    }
                    seen[ur] = true;
                    u_table[ur] = table[r];
                }
                if !bijective {
                    continue;
                }
                let (lo, w, red) = min_window(&u_table);
                if is_single_cmp(w, &red)
                    && (!is_single_cmp(best_w, &best_truth) || w < best_w)
                {
                    best_leaf = p.node_ids[u_idx];
                    best_lo = lo;
                    best_w = w;
                    best_truth = red;
                }
            }
        }
    }
    (
        Some(LowBitRecovery::Window {
            leaf: best_leaf,
            lo: best_lo,
            width: best_w,
            truth: best_truth,
        }),
        work,
    )
}

/// Whether `root`'s low-bit-closed or interpreted cone (within [`MAX_OPS`] nodes) has a
/// non-constant product, across all widths `1..=512`.
fn has_product_value(cx: &Context, root: u32) -> bool {
    let mut seen = [0u32; MAX_OPS];
    let mut stack = [0u32; MAX_OPS];
    seen[0] = root;
    stack[0] = root;
    let (mut n, mut top) = (1, 1);
    let wide = cx.wid(root) > 128;
    let closed_wide = |cx: &Context, i: u32| {
        let nd = cx.node(i);
        match nd.op {
            OpCode::Add
            | OpCode::Sub
            | OpCode::Mul
            | OpCode::Neg
            | OpCode::Not
            | OpCode::And
            | OpCode::Or
            | OpCode::Xor => true,
            OpCode::Shl => cx.is_const(nd.b),
            _ => false,
        }
    };
    while top > 0 {
        top -= 1;
        let i = stack[top];
        let ok = if wide {
            cx.const_val(i).is_none() && closed_wide(cx, i)
        } else {
            cx.const_val(i).is_none() && interpreted(cx, i)
        };
        if !ok {
            continue;
        }
        let node = cx.node(i);
        if node.op == OpCode::Mul
            && cx.const_val(node.a).is_none()
            && cx.const_val(node.b).is_none()
        {
            return true;
        }
        for c in node.children() {
            if seen[..n].contains(&c) {
                continue;
            }
            if n == MAX_OPS {
                return false;
            }
            (seen[n], stack[top]) = (c, c);
            n += 1;
            top += 1;
        }
    }
    false
}

/// Compiles a value node `root` for low-bit `2^k`-adic Hensel search (up to 128 low bits,
/// including low-bit-closed cones of wider `129..=512`-bit words).
fn compile_value(cx: &Context, root: u32) -> Option<Prog> {
    let mut p = Prog {
        ops: Vec::new(),
        node_ids: Vec::new(),
        widths: Vec::new(),
        leaves: Vec::new(),
        leaf_ids: Vec::new(),
        deps: Vec::new(),
        closed: Vec::new(),
        fixed: Vec::new(),
        shift: Vec::new(),
        nz_bits: Vec::new(),
        square: false,
    };
    let wide = cx.wid(root) > 128;
    let mut at: IdMap<u32, usize> = IdMap::default();
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((i, done)) = stack.pop() {
        if at.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        let konst = cx.const_val(i);
        let interp = if wide {
            konst.is_none()
                && node.width == cx.wid(root)
                && match node.op {
                    OpCode::Add
                    | OpCode::Sub
                    | OpCode::Mul
                    | OpCode::Neg
                    | OpCode::Not
                    | OpCode::And
                    | OpCode::Or
                    | OpCode::Xor => true,
                    OpCode::Shl => cx.is_const(node.b),
                    _ => false,
                }
        } else {
            konst.is_none() && interpreted(cx, i)
        };
        if interp && !done {
            stack.push((i, true));
            for c in node.children() {
                if !(wide && node.op == OpCode::Shl && c == node.b) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        let eff_w = node.width.min(128);
        let op = if let Some(v) = konst {
            let low128 = if v.width().bits() <= 128 {
                v.to_u128()?
            } else {
                let ls = v.limbs();
                if node.op == OpCode::Const && wide {
                    u128::from(ls[0]) | (u128::from(ls[1]) << 64)
                } else {
                    return None;
                }
            };
            // Note: if this constant is a shift count on a wide `Shl` and >= 128, clamp to 128.
            let c_val = if wide && v.limbs()[2..].iter().any(|&x| x != 0) {
                // Only safe as modulo-2^128 ring value; for `Shl` counts >= 128 clamp below.
                low128
            } else {
                low128
            };
            Op::Const(c_val)
        } else if interp {
            let a = at[&node.a];
            match node.op {
                OpCode::Zext => Op::Zext(a),
                OpCode::Sext => Op::Sext(a),
                OpCode::Extract => Op::Extract(a, node.b as u16),
                OpCode::Concat => Op::Concat(a, at[&node.b]),
                OpCode::Select => Op::Select(a, at[&node.b], at[&node.c]),
                OpCode::Shl if wide => {
                    let sv = cx.const_val(node.b)?;
                    let sh = if sv.limbs()[1..].iter().any(|&x| x != 0) || sv.limbs()[0] >= 128 {
                        128u128
                    } else {
                        u128::from(sv.limbs()[0])
                    };
                    p.push(Op::Const(sh), 128, u32::MAX);
                    let sh_idx = p.ops.len() - 1;
                    Op::Bin(BinOp::Shl, a, sh_idx)
                }
                op => {
                    if let Some(u) = op.as_un() {
                        Op::Un(u, a)
                    } else if let Some(c) = op.as_cmp() {
                        Op::Cmp(c, a, at[&node.b])
                    } else {
                        Op::Bin(op.as_bin()?, a, at[&node.b])
                    }
                }
            }
        } else {
            if p.leaves.len() >= MAX_LEAVES {
                return None;
            }
            p.leaves.push(eff_w);
            p.leaf_ids.push(i);
            Op::Leaf(p.leaves.len() - 1)
        };
        p.push(op, eff_w, i);
        at.insert(i, p.ops.len() - 1);
        if p.ops.len() > MAX_OPS {
            return None;
        }
    }
    (at.get(&root).copied() == Some(p.ops.len() - 1)).then_some(p)
}

/// Adaptive `2^k`-adic Hensel search proving `(root & mask_val) == seen` for every leaf tuple.
fn search_low_masked(p: &Prog, mask_val: u128, seen: u128, work: &mut u64) -> Option<u128> {
    let n = p.leaves.len();
    if n == 0 {
        return Some(seen);
    }
    let limit = *work + MAX_WORK / p.ops.len() as u64;
    let mut vals = vec![V::Unknown; p.ops.len()];
    let mut live: Vec<u128> = vec![0; n];
    let mut next: Vec<u128> = Vec::new();
    let mut class = vec![0u128; n];
    let top = p.leaves.iter().copied().max().unwrap_or(0);
    for k in 1..=u32::from(top) {
        let grow: Vec<usize> = (0..n).filter(|&i| u32::from(p.leaves[i]) >= k).collect();
        let classes = live.len() / n;
        let children = classes << grow.len();
        if children > MAX_CLASSES || *work + children as u64 + 1 > limit {
            return None;
        }
        *work += children as u64 + 1;
        next.clear();
        let bit = 1u128 << (k - 1);
        for c in 0..classes {
            for pick in 0..1usize << grow.len() {
                class.copy_from_slice(&live[c * n..(c + 1) * n]);
                for (j, &i) in grow.iter().enumerate() {
                    if pick >> j & 1 == 1 {
                        class[i] |= bit;
                    }
                }
                match eval_low(p, k, &class, &mut vals) {
                    V::Exact(v) if (v & mask_val) == seen => {}
                    V::Exact(_) => return None,
                    V::Low(r, kb) if below(mask_val, kb) => {
                        if (r & mask_val) != seen {
                            return None;
                        }
                    }
                    _ => next.extend_from_slice(&class),
                }
            }
        }
        if next.is_empty() {
            return Some(seen);
        }
        class.copy_slice_head(&next, n);
        match eval_low(p, 128, &class, &mut vals) {
            V::Exact(v) if (v & mask_val) == seen => {}
            _ => return None,
        }
        core::mem::swap(&mut live, &mut next);
    }
    None
}

trait CopyHead {
    fn copy_slice_head(&mut self, src: &[u128], n: usize);
}

impl CopyHead for [u128] {
    #[inline]
    fn copy_slice_head(&mut self, src: &[u128], n: usize) {
        self[..n].copy_from_slice(&src[..n]);
    }
}

/// Proves `(root & mask_val)` constant across all inputs via `2^k`-adic Hensel lifting
/// (`mask_val != 0`, covering up to 128 low bits), returning `(Some(constant), ops_evaluated)`.
pub(crate) fn constant_masked(cx: &Context, root: u32, mask_val: u128) -> (Option<u128>, u64) {
    if mask_val == 0 || cx.const_val(root).is_some() || !has_product_value(cx, root) {
        return (None, MAX_OPS as u64);
    }
    let Some(p) = compile_value(cx, root).filter(|p| p.square) else {
        return (None, 2 * MAX_OPS as u64);
    };
    let len = p.ops.len() as u64;
    let mut vals = vec![V::Unknown; p.ops.len()];
    let mut seen: Option<u128> = None;
    let mut leaf = vec![0u128; p.leaves.len()];
    for s in 0..SAMPLES {
        for (i, l) in leaf.iter_mut().enumerate() {
            *l = sample(s, i);
        }
        let v = match eval_low(&p, 128, &leaf, &mut vals) {
            V::Exact(v) => Some(v & mask_val),
            _ => None,
        };
        if v.is_none() || (seen.is_some() && v != seen) {
            return (None, (s + 3) * len);
        }
        seen = v;
    }
    let Some(seen_val) = seen else {
        return (None, (SAMPLES + 2) * len);
    };
    let mut work = SAMPLES + 2;
    let out = search_low_masked(&p, mask_val, seen_val, &mut work);
    (out, work * len)
}

/// [`constant`] of a 1-bit node for the compares pass, charged to the call's pass work.
pub(super) fn decide(r: &mut Runner<'_, '_>, cx: &Context, n: u32) -> Result<Option<bool>, Stop> {
    if cx.wid(n) != 1 || cx.const_val(n).is_some() {
        return Ok(None);
    }
    let (out, work) = constant(cx, Pred::Node(n));
    r.meter.charge(Counter::PassWork, work / 64 + 1)?;
    Ok(out)
}

/// [`low_bit_recover`] for the compares pass, charged to the call's pass work.
pub(super) fn recover(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    n: u32,
) -> Result<Option<LowBitRecovery>, Stop> {
    if cx.wid(n) != 1 || cx.const_val(n).is_some() {
        return Ok(None);
    }
    let (out, work) = low_bit_recover(cx, n);
    r.meter.charge(Counter::PassWork, work / 64 + 1)?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ParseOptions, Width};

    #[test]
    fn low_bit_recover_handles_single_leaf_bool_mba_patterns() {
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);

        // 1a. Constant-folding single-leaf low-7-bit Boolean MBA: identically `true` on all 128/128 residues.
        let p_319b_const = cx
            .parse(
                "let %0 = v75:64 * 0xb48be4cf42b4eced; \
                 let %1 = %0 + 0xe51a5e7d40f5d90c; \
                 let %2 = extract<4, 1>(%1); \
                 let %3 = ~%2; \
                 let %4 = extract<5, 1>(%1); \
                 let %5 = extract<6, 8>(%1); \
                 let %6 = extract<4, 8>(%1); \
                 let %7 = %6 & 1; \
                 let %8 = extract<3, 8>(%1); \
                 let %9 = %5 & 1 & %8; \
                 let %10 = extract<5, 8>(%1); \
                 let %11 = extract<6, 1>(%1); \
                 let %12 = extract<3, 1>(%1); \
                 ((%3 != (%1 & 72 == 72)) \
                  | (%4 == (~((~%5 & %7) + %9 - (%9 & %10) - 2 \
                    ^ (~((%10 & %8) + (%6 & %10) + (%7 & %8) - (%10 & %5 & %6 & %8) \
                      ^ (zext<8>(~%11 | %12) & %10 ^ zext<8>(%3))) & 1 \
                      ^ (trunc<8>(%1) >>u 4 & 1 ^ zext<8>(87 <u %0 + 76 & 127) ^ 1))) \
                    == zext<8>((~%12 | %4) & %11 & %2))))",
                &o64,
            )
            .unwrap();
        assert_eq!(
            low_bit_recover(&cx, p_319b_const.index()).0,
            Some(LowBitRecovery::Const(true))
        );

        // 1b. Exact `319b0646` `## root 0` inner subexpression (Rust precedence `(A | %4) == B`):
        // bijective sub-node basis recovers `extract<3, 4>(%1) != 5`.
        let p_319b_exact = cx
            .parse(
                "let %0 = v75:64 * 0xb48be4cf42b4eced; \
                 let %1 = %0 + 0xe51a5e7d40f5d90c; \
                 let %2 = extract<4, 1>(%1); \
                 let %3 = ~%2; \
                 let %4 = extract<5, 1>(%1); \
                 let %5 = extract<6, 8>(%1); \
                 let %6 = extract<4, 8>(%1); \
                 let %7 = %6 & 1; \
                 let %8 = extract<3, 8>(%1); \
                 let %9 = %5 & 1 & %8; \
                 let %10 = extract<5, 8>(%1); \
                 let %11 = extract<6, 1>(%1); \
                 let %12 = extract<3, 1>(%1); \
                 ((%3 != (%1 & 72 == 72)) \
                  | %4 == (~((~%5 & %7) + %9 - (%9 & %10) - 2 \
                    ^ (~((%10 & %8) + (%6 & %10) + (%7 & %8) - (%10 & %5 & %6 & %8) \
                      ^ (zext<8>(~%11 | %12) & %10 ^ zext<8>(%3))) & 1 \
                      ^ (trunc<8>(%1) >>u 4 & 1 ^ zext<8>(87 <u %0 + 76 & 127) ^ 1))) \
                    == zext<8>((~%12 | %4) & %11 & %2)))",
                &o64,
            )
            .unwrap();
        match low_bit_recover(&cx, p_319b_exact.index()).0.unwrap() {
            LowBitRecovery::Window {
                lo, width, truth, ..
            } => {
                assert_eq!((lo, width), (3, 4));
                assert_eq!(truth.len(), 16);
                for (r, &t) in truth.iter().enumerate() {
                    assert_eq!(t, r != 5, "319b exact mismatch at r={r}");
                }
            }
            other => panic!("expected Window(3, 4), got {other:?}"),
        }

        // 2. c63141a7 inner 1-bit Boolean formula: true iff `trunc<7>(v75) == 5`.
        let p_c631 = cx
            .parse(
                "let %0 = v75:64 * 0xb48be4cf42b4eced + 0xe51a5e7d40f5d90c; \
                 let %1 = extract<4, 1>(%0); \
                 let %2 = ~%1; \
                 let %3 = trunc<3>(v75); \
                 let %4 = %3 == -3; \
                 let %5 = extract<3, 1>(%0); \
                 let %6 = %4 & %5; \
                 let %7 = extract<6, 1>(%0); \
                 let %8 = extract<5, 1>(%0); \
                 let %9 = %0 & 88; \
                 let %10 = %6 & %1; \
                 let %11 = %4 & %8; \
                 let %12 = ~%7; \
                 let %13 = %0 & 120; \
                 let %14 = %13 == 40; \
                 let %15 = %3 != -3; \
                 (%2 ^ %6 & %7 | %8) & (%4 ^ (%9 == 8) ^ (%10 & %7 ^ (%11 & %1 & %7 ^ (%11 & %5 & %1 ^ (%10 ^ (%6 ^ ((%12 | %1) & %8 ^ %14 ^ (%0 & 40 == 40)) ^ (%0 & 24 == 24) ^ (%0 & 56 == 56))))) ^ (%13 == 120)) \
                 ^ ((((~(%8 | %7) | %1) & %5 == (%1 | %7) & %8) & (%13 != 40) & %15 | (%14 | %4) & ((%4 & (%9 == 64) ^ (%6 ^ %1 | %7)) & %8 ^ (~(%4 | %8 | %7) | %1) & %5)) ^ (%2 ^ (%12 | %15 ^ %5) & %8)))",
                &o64,
            )
            .unwrap();
        let rec_c631 = low_bit_recover(&cx, p_c631.index()).0.unwrap();
        match rec_c631 {
            LowBitRecovery::Window {
                lo, width, truth, ..
            } => {
                assert_eq!((lo, width), (0, 7));
                assert_eq!(truth.len(), 128);
                for (r, &t) in truth.iter().enumerate() {
                    assert_eq!(t, r == 5, "c631 mismatch at r={r}");
                }
            }
            other => panic!("expected Window(0, 7), got {other:?}"),
        }

        // 3. b8f5daac inner 1-bit Boolean formula (with `extract<k, 8>(...) & zext<8>(bit1)`):
        // depends only on bits 3..7 of v75 and is false iff `extract<3, 4>(v75) == 0`.
        let p_b8f5 = cx
            .parse(
                "let %0 = extract<3, 1>(v75:64); \
                 let %1 = ~%0; \
                 let %2 = (v75 & -8) * 0xb48be4cf42b4eced; \
                 let %3 = %2 + 0x6bd5d6898e7e79ad; \
                 let %4 = extract<6, 1>(%3); \
                 let %5 = extract<5, 1>(%3); \
                 let %6 = extract<5, 8>(%3); \
                 let %7 = extract<4, 1>(%3); \
                 let %8 = %5 | %0; \
                 let %9 = %3 & 80 == 80; \
                 (((%1 & %4 != extract<4, 1>(%2 + 0x6bd5d6898e7e79bd)) \
                   | %5 == (zext<8>(~(%4 & %0)) & %6 ^ ((~extract<4, 8>(%3) & zext<8>(%4)) + zext<8>(%7) - zext<8>(%8 & %4) - 2 ^ zext<8>(%9 | (%0 == %7)) & %6 ^ zext<8>(%1 & %7)) ^ zext<8>(trunc<7>(%2) + 21 <=u 39) ^ -2 == zext<8>(%8 & %9))))",
                &o64,
            )
            .unwrap();
        let rec_b8f5 = low_bit_recover(&cx, p_b8f5.index()).0.unwrap();
        match rec_b8f5 {
            LowBitRecovery::Window {
                lo, width, truth, ..
            } => {
                assert_eq!((lo, width), (3, 4));
                assert_eq!(truth.len(), 16);
                for (r, &t) in truth.iter().enumerate() {
                    assert_eq!(t, r != 0, "b8f5 mismatch at r={r}");
                }
            }
            other => panic!("expected Window(3, 4), got {other:?}"),
        }
    }
}
