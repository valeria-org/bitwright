//! Equations over the two halves of one word.
//!
//! A symbol `x` of `N = 2W` bits (at most 64) enters these questions through
//! `v = x + rotl(x, W)` and `u = x - rotl(x, W)`. With `l` and `h` the halves of `x`, both halves
//! of `v` are `s = l + h` (the high one plus the carry `cy` out of that sum), and `u` is
//! `t = l - h` in its low half and `-t - br` in its high one (`br` the borrow). Obfuscated
//! predicates combine terms such as `(a - rotl(a, W)) ^ B(v) == C`, with `a` a product of `u`.
//! A search over `x` has to find `s` and `t` together, a meet in the middle that a SAT search
//! does not do. This module separates them:
//!
//! - `a - rotl(a, W)` has `hi + lo` in `{0, -1}` (mod `2^W`) for every `a`, and
//!   `a + rotl(a, W)` has `hi - lo` in `{0, 1}`. An equation whose other side `B` reads `x`
//!   only through `v` therefore constrains `(s, cy)` alone ([`System::filters`]).
//! - When `B` is built from `b = K·v` by sums, differences, bitwise operations, swaps and
//!   shifts by `W`, both of its halves are T-functions of the halves of `b` once the carries
//!   between the halves are guessed. The low half of `b` is `K·s` modulo `2^W`, a T-function
//!   of `s`; its high half adds the high half of the product `K·s`, which on the low `W/2`
//!   bits is a sum of a term of the low `W/2` bits of `s` and one of its high bits. A meet in
//!   the middle over the two parts of `s` lists every sum that meets the equation
//!   ([`System::sums`]), in about `2^(W/2)` steps where a search costs `2^W`.
//! - Once `(s, cy)` is known, an equation `±(a ∓ rotl(a, W)) ⊙ B(v) == C` with `a = ±K·u`
//!   gives `K·t` modulo `2^(W+1) + 1`, or `t` up to an interval. `x` then follows from `s` and
//!   `t`, except for the top bit of its low half ([`System::solutions`]).
//!
//! The values proposed here are only candidates; the caller evaluates the question at each
//! one. Nothing here answers "unsatisfiable".

use std::collections::{HashMap, HashSet};

use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, FnEnv, SymbolKey, View, Width};

/// The most values one congruence or interval may give before the closed form is dropped.
const MAX_VALUES: u64 = 1 << 12;
/// The most nodes of one side walked to show it reads `x` only through `v`.
const MAX_WALK: usize = 1 << 14;
/// The most nodes of a side compiled into a [`Program`].
const MAX_PROGRAM: usize = 64;
/// The most carries a meet in the middle guesses for one equation (as bits).
const MAX_GUESSES: u32 = 6;
/// The steps (lifted bits and candidate sums) a meet in the middle may take for one equation.
const MAX_STEPS: u64 = 1 << 26;
/// The sums each equation is sampled at to order the equations by how few sums they allow.
const SAMPLES: u64 = 256;

/// `a - rotl(a, W)` or `a + rotl(a, W)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fold {
    /// `a - rotl(a, W)`: `hi + lo` is `0` or `-1`.
    Minus,
    /// `a + rotl(a, W)`: `hi - lo` is `0` or `1`.
    Plus,
}

/// `±fold(inner)`.
#[derive(Clone, Copy, Debug)]
struct Folded {
    fold: Fold,
    neg: bool,
    inner: Expr,
}

/// How an equation combines its folded side `A` with the side `B` that reads `v`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Join {
    /// `A ^ B`.
    Xor,
    /// `A + B`.
    Add,
    /// `A - B`.
    Sub,
    /// `B - A`.
    Rsub,
}

/// An operation of a [`Program`] on `N`-bit values, its operands earlier operations.
#[derive(Clone, Copy, Debug)]
enum Op {
    /// `b = K·v`.
    Leaf,
    Const(u64),
    Not(usize),
    Neg(usize),
    Add(usize, usize),
    Sub(usize, usize),
    Xor(usize, usize),
    And(usize, usize),
    Or(usize, usize),
    /// `rotl(a, W)`.
    Swap(usize),
    /// `a >>u W`.
    High(usize),
    /// `a << W`.
    Low(usize),
}

/// A side `B` as operations on `b = K·v`, the last one its value.
#[derive(Debug)]
struct Program {
    ops: Vec<Op>,
    k: u64,
    /// The operations that carry (or borrow) from the low half into the high one.
    carries: u32,
}

impl Program {
    /// `B` at `b`, exactly.
    fn exact(&self, b: u64, half: u32, m: u64, vals: &mut Vec<u64>) -> u64 {
        vals.clear();
        for op in &self.ops {
            let r = match *op {
                Op::Leaf => b,
                Op::Const(c) => c,
                Op::Not(a) => !vals[a],
                Op::Neg(a) => vals[a].wrapping_neg(),
                Op::Add(a, c) => vals[a].wrapping_add(vals[c]),
                Op::Sub(a, c) => vals[a].wrapping_sub(vals[c]),
                Op::Xor(a, c) => vals[a] ^ vals[c],
                Op::And(a, c) => vals[a] & vals[c],
                Op::Or(a, c) => vals[a] | vals[c],
                Op::Swap(a) => (vals[a] << half) | (vals[a] >> half),
                Op::High(a) => vals[a] >> half,
                Op::Low(a) => vals[a] << half,
            } & m;
            vals.push(r);
        }
        vals.last().copied().unwrap_or(0)
    }

    /// `B`'s halves `(hi, lo)` from `b`'s, with the carries between the halves read from
    /// `guesses` (bit `i` for the `i`-th operation that carries): exact on every low bit both
    /// halves of `b` are exact on.
    fn halves(
        &self,
        (bhi, blo): (u64, u64),
        half: u32,
        guesses: u64,
        vals: &mut Vec<(u64, u64)>,
    ) -> (u64, u64) {
        vals.clear();
        let mut next = 0;
        let mut guess = || {
            let g = (guesses >> next) & 1;
            next += 1;
            g
        };
        for op in &self.ops {
            let r = match *op {
                Op::Leaf => (bhi, blo),
                Op::Const(c) => (c >> half, c),
                Op::Not(a) => (!vals[a].0, !vals[a].1),
                Op::Neg(a) => {
                    let (h, l) = vals[a];
                    (h.wrapping_neg().wrapping_sub(guess()), l.wrapping_neg())
                }
                Op::Add(a, c) => {
                    let ((ah, al), (ch, cl)) = (vals[a], vals[c]);
                    (
                        ah.wrapping_add(ch).wrapping_add(guess()),
                        al.wrapping_add(cl),
                    )
                }
                Op::Sub(a, c) => {
                    let ((ah, al), (ch, cl)) = (vals[a], vals[c]);
                    (
                        ah.wrapping_sub(ch).wrapping_sub(guess()),
                        al.wrapping_sub(cl),
                    )
                }
                Op::Xor(a, c) => (vals[a].0 ^ vals[c].0, vals[a].1 ^ vals[c].1),
                Op::And(a, c) => (vals[a].0 & vals[c].0, vals[a].1 & vals[c].1),
                Op::Or(a, c) => (vals[a].0 | vals[c].0, vals[a].1 | vals[c].1),
                Op::Swap(a) => (vals[a].1, vals[a].0),
                Op::High(a) => (0, vals[a].0),
                Op::Low(a) => (vals[a].1, 0),
            };
            vals.push(r);
        }
        vals.last().copied().unwrap_or((0, 0))
    }
}

/// `A ⊙ B == c`.
#[derive(Debug)]
struct Equation {
    a: Folded,
    /// `None`: the equation is `A == c`.
    b: Option<Expr>,
    join: Join,
    c: u64,
    /// `B` as operations on `b = K·v`.
    program: Option<Program>,
    /// `A`'s inner term is `±K·u` with `K < 2^W`, as `(negated, K)`.
    a_mul: Option<(bool, u64)>,
}

/// A question recognized as equations over the halves of one symbol.
#[derive(Debug)]
pub(crate) struct System {
    key: SymbolKey,
    width: Width,
    /// `W`, the width of a half.
    half: u32,
    /// The node `x + rotl(x, W)`, if any equation reads it.
    v: Option<Expr>,
    eqs: Vec<Equation>,
}

/// The constant `e` is, if it is one of at most 64 bits.
fn const64(cx: &Context, e: Expr) -> Result<Option<u64>, Error> {
    Ok(cx.as_const(e)?.and_then(|v| v.to_u64()))
}

/// Whether `e` is `rotl(base, half)` (or the same rotation spelled `rotr`).
fn is_swap(cx: &Context, e: Expr, base: Expr, half: u32) -> Result<bool, Error> {
    Ok(match cx.view(e)? {
        View::Bin(BinOp::RotL | BinOp::RotR, b, k) if b == base => {
            const64(cx, k)? == Some(u64::from(half))
        }
        _ => false,
    })
}

/// `e` as `±(inner ∓ rotl(inner, W))`.
fn folded(cx: &Context, e: Expr, half: u32) -> Result<Option<Folded>, Error> {
    let mut neg = false;
    let mut e = e;
    while let View::Un(UnOp::Neg, a) = cx.view(e)? {
        neg = !neg;
        e = a;
    }
    let (fold, inner, flip) = match cx.view(e)? {
        View::Bin(BinOp::Sub, p, q) if is_swap(cx, q, p, half)? => (Fold::Minus, p, false),
        // rotl(q, W) - q = -(q - rotl(q, W))
        View::Bin(BinOp::Sub, p, q) if is_swap(cx, p, q, half)? => (Fold::Minus, q, true),
        View::Bin(BinOp::Add, p, q) if is_swap(cx, q, p, half)? => (Fold::Plus, p, false),
        View::Bin(BinOp::Add, p, q) if is_swap(cx, p, q, half)? => (Fold::Plus, q, false),
        _ => return Ok(None),
    };
    Ok(Some(Folded {
        fold,
        neg: neg ^ flip,
        inner,
    }))
}

/// A multiplier `k` (mod `2^N`) as `(negated, K)` with `0 < K < 2^W`: `k` itself or `-k`.
fn small(k: u64, mask: u64, half: u32) -> Option<(bool, u64)> {
    let (k, neg) = (k & mask, k.wrapping_neg() & mask);
    if k != 0 && k >> half == 0 {
        Some((false, k))
    } else if neg != 0 && neg >> half == 0 {
        Some((true, neg))
    } else {
        None
    }
}

fn mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

/// The 1-bit predicates as equalities `t == c` of `N`-bit terms, constants peeled off `t`.
fn equalities(cx: &Context, predicates: &[Expr], width: Width) -> Result<Vec<(Expr, u64)>, Error> {
    let mask = mask(u32::from(width.bits()));
    let mut out = Vec::new();
    let mut work: Vec<(Expr, bool)> = predicates.iter().map(|&p| (p, true)).collect();
    while let Some((p, holds)) = work.pop() {
        match (cx.view(p)?, holds) {
            (View::Bin(BinOp::And, a, b), true) | (View::Bin(BinOp::Or, a, b), false)
                if cx.width(p)? == Width::W1 =>
            {
                work.extend([(a, holds), (b, holds)]);
            }
            (View::Un(UnOp::Not, a), _) if cx.width(p)? == Width::W1 => work.push((a, !holds)),
            (View::Cmp(CmpOp::Eq, l, r), true) | (View::Cmp(CmpOp::Ne, l, r), false)
                if cx.width(l)? == width =>
            {
                let (t, k) = match (const64(cx, l)?, const64(cx, r)?) {
                    (_, Some(k)) => (l, k),
                    (Some(k), None) => (r, k),
                    (None, None) => continue,
                };
                peel(cx, t, k, mask, &mut out)?;
            }
            _ => {}
        }
    }
    Ok(out)
}

/// `t == k` with constant operands of `+`, `-`, `^`, `~`, `-` moved to `k`, and
/// `p | q == 0` split into `p == 0` and `q == 0`.
fn peel(cx: &Context, t: Expr, k: u64, mask: u64, out: &mut Vec<(Expr, u64)>) -> Result<(), Error> {
    let mut work = vec![(t, k)];
    while let Some((mut t, mut k)) = work.pop() {
        loop {
            match cx.view(t)? {
                View::Bin(op @ (BinOp::Add | BinOp::Sub | BinOp::Xor), a, b) => {
                    match (op, const64(cx, a)?, const64(cx, b)?) {
                        (BinOp::Add, _, Some(c)) => (t, k) = (a, k.wrapping_sub(c)),
                        (BinOp::Add, Some(c), _) => (t, k) = (b, k.wrapping_sub(c)),
                        (BinOp::Sub, _, Some(c)) => (t, k) = (a, k.wrapping_add(c)),
                        (BinOp::Sub, Some(c), _) => (t, k) = (b, c.wrapping_sub(k)),
                        (BinOp::Xor, _, Some(c)) => (t, k) = (a, k ^ c),
                        (BinOp::Xor, Some(c), _) => (t, k) = (b, k ^ c),
                        _ => break,
                    }
                }
                View::Un(UnOp::Not, a) => (t, k) = (a, !k),
                View::Un(UnOp::Neg, a) => (t, k) = (a, k.wrapping_neg()),
                View::Bin(BinOp::Or, a, b) if k & mask == 0 => {
                    work.push((a, 0));
                    t = b;
                }
                _ => break,
            }
            k &= mask;
        }
        out.push((t, k & mask));
    }
    Ok(())
}

/// `x + rotl(x, W)`.
fn is_v(cx: &Context, e: Expr, x: Expr, half: u32) -> Result<bool, Error> {
    Ok(match cx.view(e)? {
        View::Bin(BinOp::Add, p, q) => {
            (p == x && is_swap(cx, q, x, half)?) || (q == x && is_swap(cx, p, x, half)?)
        }
        _ => false,
    })
}

/// `x - rotl(x, W)` (`Some(false)`) or `rotl(x, W) - x` (`Some(true)`).
fn u_sign(cx: &Context, e: Expr, x: Expr, half: u32) -> Result<Option<bool>, Error> {
    Ok(match cx.view(e)? {
        View::Bin(BinOp::Sub, p, q) if p == x && is_swap(cx, q, x, half)? => Some(false),
        View::Bin(BinOp::Sub, p, q) if q == x && is_swap(cx, p, x, half)? => Some(true),
        _ => None,
    })
}

/// Whether `e` reads `x` only through `x + rotl(x, W)` (recorded in `v`).
fn reads_v_only(
    cx: &Context,
    e: Expr,
    x: Expr,
    half: u32,
    v: &mut Option<Expr>,
) -> Result<bool, Error> {
    let mut seen = HashSet::new();
    let mut work = vec![e];
    while let Some(n) = work.pop() {
        if !seen.insert(n) {
            continue;
        }
        if seen.len() > MAX_WALK || n == x {
            return Ok(false);
        }
        if is_v(cx, n, x, half)? {
            if v.is_some_and(|v| v != n) {
                return Ok(false);
            }
            *v = Some(n);
            continue;
        }
        match cx.view(n)? {
            View::Const(_) => {}
            View::Un(_, a) | View::Zext(a) | View::Sext(a) | View::Extract { src: a, .. } => {
                work.push(a);
            }
            View::Bin(_, a, b) | View::Cmp(_, a, b) | View::Concat { hi: a, lo: b } => {
                work.extend([a, b]);
            }
            View::Select { cond, then, els } => work.extend([cond, then, els]),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// `e` (reading `x` only through `v`) as a [`Program`] on `b = K·v`, if it is one: every `v`
/// under the same multiplier, through operations that keep the halves T-functions.
fn program(cx: &Context, e: Expr, v: Expr, half: u32, mask: u64) -> Result<Option<Program>, Error> {
    struct Build<'a> {
        cx: &'a Context,
        v: Expr,
        half: u64,
        mask: u64,
        k: Option<u64>,
        ops: Vec<Op>,
        at: HashMap<Expr, usize>,
        carries: u32,
    }
    impl Build<'_> {
        fn leaf(&mut self, k: u64) -> Option<Op> {
            match self.k {
                Some(have) if have != k & self.mask => None,
                _ => {
                    self.k = Some(k & self.mask);
                    Some(Op::Leaf)
                }
            }
        }

        fn node(&mut self, e: Expr) -> Result<Option<usize>, Error> {
            if let Some(&i) = self.at.get(&e) {
                return Ok(Some(i));
            }
            if self.ops.len() >= MAX_PROGRAM {
                return Ok(None);
            }
            let (cx, half) = (self.cx, self.half);
            let swap = |b: Expr| -> Result<bool, Error> { Ok(const64(cx, b)? == Some(half)) };
            let op = if e == self.v {
                self.leaf(1)
            } else {
                match self.cx.view(e)? {
                    View::Const(c) => c.to_u64().map(Op::Const),
                    View::Bin(BinOp::Mul, p, q) if p == self.v || q == self.v => {
                        match const64(self.cx, if p == self.v { q } else { p })? {
                            Some(k) => self.leaf(k),
                            None => None,
                        }
                    }
                    View::Un(op @ (UnOp::Not | UnOp::Neg), a) => match self.node(a)? {
                        Some(a) if op == UnOp::Not => Some(Op::Not(a)),
                        Some(a) => {
                            self.carries += 1;
                            Some(Op::Neg(a))
                        }
                        None => None,
                    },
                    View::Bin(
                        op @ (BinOp::RotL | BinOp::RotR | BinOp::LShr | BinOp::Shl),
                        a,
                        b,
                    ) if swap(b)? => self.node(a)?.map(|a| match op {
                        BinOp::LShr => Op::High(a),
                        BinOp::Shl => Op::Low(a),
                        _ => Op::Swap(a),
                    }),
                    View::Bin(
                        op @ (BinOp::Add | BinOp::Sub | BinOp::Xor | BinOp::And | BinOp::Or),
                        a,
                        b,
                    ) => match (self.node(a)?, self.node(b)?) {
                        (Some(a), Some(b)) => Some(match op {
                            BinOp::Add | BinOp::Sub => {
                                self.carries += 1;
                                if op == BinOp::Add {
                                    Op::Add(a, b)
                                } else {
                                    Op::Sub(a, b)
                                }
                            }
                            BinOp::Xor => Op::Xor(a, b),
                            BinOp::And => Op::And(a, b),
                            _ => Op::Or(a, b),
                        }),
                        _ => None,
                    },
                    _ => None,
                }
            };
            let Some(op) = op else {
                return Ok(None);
            };
            self.ops.push(op);
            let i = self.ops.len() - 1;
            self.at.insert(e, i);
            Ok(Some(i))
        }
    }
    let mut b = Build {
        cx,
        v,
        half: u64::from(half),
        mask,
        k: None,
        ops: Vec::new(),
        at: HashMap::new(),
        carries: 0,
    };
    let root = b.node(e)?;
    Ok(match (root, b.k) {
        (Some(root), Some(k)) if root + 1 == b.ops.len() => Some(Program {
            ops: b.ops,
            k,
            carries: b.carries,
        }),
        _ => None,
    })
}

/// `t == c` as an equation of the system, if it is one.
fn equation(
    cx: &Context,
    x: Expr,
    half: u32,
    mask: u64,
    v: &mut Option<Expr>,
    t: Expr,
    c: u64,
) -> Result<Option<Equation>, Error> {
    let mut found = None;
    if let View::Bin(op @ (BinOp::Xor | BinOp::Add | BinOp::Sub), p, q) = cx.view(t)? {
        for (a_side, b_side, first) in [(p, q, true), (q, p, false)] {
            let Some(a) = folded(cx, a_side, half)? else {
                continue;
            };
            if !reads_v_only(cx, b_side, x, half, v)? {
                continue;
            }
            let join = match (op, first) {
                (BinOp::Xor, _) => Join::Xor,
                (BinOp::Add, _) => Join::Add,
                (_, true) => Join::Sub,
                (_, false) => Join::Rsub,
            };
            found = Some((a, Some(b_side), join));
            break;
        }
    }
    if found.is_none()
        && let Some(a) = folded(cx, t, half)?
    {
        found = Some((a, None, Join::Xor));
    }
    let Some((a, b, join)) = found else {
        return Ok(None);
    };
    let program = match (b, *v) {
        (Some(b), Some(v)) => program(cx, b, v, half, mask)?,
        _ => None,
    };
    // A's inner term = ±k·u
    let a_mul = match cx.view(a.inner)? {
        View::Bin(BinOp::Mul, p, q) => match (const64(cx, p)?, const64(cx, q)?) {
            (None, Some(k)) => u_sign(cx, p, x, half)?.map(|s| (s, k)),
            (Some(k), None) => u_sign(cx, q, x, half)?.map(|s| (s, k)),
            _ => None,
        },
        _ => u_sign(cx, a.inner, x, half)?.map(|s| (s, 1)),
    };
    let a_mul = a_mul.and_then(|(sign, k)| {
        let k = if sign { k.wrapping_neg() } else { k };
        small(k, mask, half)
    });
    Ok(Some(Equation {
        a,
        b,
        join,
        c: c & mask,
        program,
        a_mul,
    }))
}

/// `k·s ≡ r (mod m)` solved for `s < 2^half`, for one `k` and `m` and any `r`.
struct Modular {
    m: u128,
    g: u128,
    step: u128,
    inv: u128,
    half: u32,
}

impl Modular {
    /// `None` where one `r` may have more than [`MAX_VALUES`] solutions.
    fn new(k: u64, m: u64, half: u32) -> Option<Self> {
        let (k, m) = (u128::from(k), u128::from(m));
        let g = gcd(k % m, m);
        let step = m / g;
        if (1u128 << half) / step > u128::from(MAX_VALUES) {
            return None;
        }
        let inv = inverse((k / g) % step, step)?;
        Some(Modular {
            m,
            g,
            step,
            inv,
            half,
        })
    }

    /// Pushes the solutions for `r` onto `out`.
    fn solve(&self, r: i128, out: &mut Vec<u64>) {
        let r = r.rem_euclid(self.m as i128) as u128;
        if !r.is_multiple_of(self.g) {
            return;
        }
        let mut s = (r / self.g) % self.step * self.inv % self.step;
        while s >> self.half == 0 {
            out.push(s as u64);
            s += self.step;
        }
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// `a^-1 (mod m)` for `gcd(a, m) = 1`.
fn inverse(a: u128, m: u128) -> Option<u128> {
    if m == 1 {
        return Some(0);
    }
    let (mut r0, mut r1) = (a as i128, m as i128);
    let (mut s0, mut s1) = (1i128, 0i128);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (s0, s1) = (s1, s0 - q * s1);
    }
    (r0 == 1).then(|| s0.rem_euclid(m as i128) as u128)
}

/// Pushes the `s < 2^half` with `k·s` in `[lo, lo + 2^half)` onto `out`; false where there
/// are more than [`MAX_VALUES`].
fn interval(k: u64, lo: u128, half: u32, out: &mut Vec<u64>) -> bool {
    let k = u128::from(k);
    let first = lo.div_ceil(k);
    let last = ((lo + (1u128 << half) - 1) / k).min((1u128 << half) - 1);
    if first > last {
        return true;
    }
    if last - first >= u128::from(MAX_VALUES) {
        return false;
    }
    out.extend((first..=last).map(|s| s as u64));
    true
}

impl System {
    /// The symbol and its width.
    pub(crate) fn symbol(&self) -> (&SymbolKey, Width) {
        (&self.key, self.width)
    }

    fn mask(&self) -> u64 {
        mask(2 * self.half)
    }

    fn hmask(&self) -> u64 {
        mask(self.half)
    }

    /// A value of `x` whose halves sum to `s` with carry `cy`, if there is one.
    fn representative(&self, s: u64, cy: bool) -> Option<u64> {
        let hm = self.hmask();
        match cy {
            false => Some(s),
            // l = 2^W - 1, h = s + 1: l + h = 2^W + s. None reaches 2^(W+1) - 1.
            true if s == hm => None,
            true => Some(((s + 1) << self.half) | hm),
        }
    }

    /// `v` where the halves of `x` sum to `(s, cy)`.
    fn v_of(&self, s: u64, cy: bool) -> u64 {
        ((((s + u64::from(cy)) & self.hmask()) << self.half) | s) & self.mask()
    }

    /// The values of the equations' `B` sides where the halves of `x` sum to `(s, cy)`.
    fn b_values(&self, cx: &mut Context, s: u64, cy: bool) -> Result<Option<Vec<u64>>, Error> {
        let Some(x) = self.representative(s, cy) else {
            return Ok(None);
        };
        let roots: Vec<Expr> = self.eqs.iter().filter_map(|e| e.b).collect();
        let xv = BitVec::wrapping_from_u64(self.width, x);
        let key = &self.key;
        let env = FnEnv(|k: &SymbolKey, _w: Width| (k == key).then_some(xv));
        let mut values = cx.eval(&roots, &env)?.into_iter();
        let mut out = Vec::with_capacity(self.eqs.len());
        for e in &self.eqs {
            out.push(match e.b {
                Some(_) => values.next().and_then(|v| v.to_u64()).unwrap_or(0),
                None => 0,
            });
        }
        Ok(Some(out))
    }

    /// `fold(inner)` of `eq`'s folded side when its other side is `b`.
    fn fold_value(&self, eq: &Equation, b: u64) -> u64 {
        let m = self.mask();
        let a = match eq.join {
            Join::Xor => eq.c ^ b,
            Join::Add => eq.c.wrapping_sub(b),
            Join::Sub => eq.c.wrapping_add(b),
            Join::Rsub => b.wrapping_sub(eq.c),
        };
        (if eq.a.neg { a.wrapping_neg() } else { a }) & m
    }

    /// Whether `y` has the halves a `fold` of some value has.
    fn is_fold(&self, fold: Fold, y: u64) -> bool {
        let hm = self.hmask();
        let (hi, lo) = (y >> self.half, y & hm);
        match fold {
            Fold::Minus => matches!(hi.wrapping_add(lo) & hm, z if z == 0 || z == hm),
            Fold::Plus => hi.wrapping_sub(lo) & hm <= 1,
        }
    }

    /// Whether `eq` (with its side `B` a program `p`) can hold where the halves of `x` sum to
    /// `(s, cy)`.
    fn fits(&self, eq: &Equation, p: &Program, s: u64, cy: bool, vals: &mut Vec<u64>) -> bool {
        if cy && s == self.hmask() {
            return false;
        }
        let b = p.k.wrapping_mul(self.v_of(s, cy)) & self.mask();
        let b = p.exact(b, self.half, self.mask(), vals);
        self.is_fold(eq.a.fold, self.fold_value(eq, b))
    }

    /// Whether every equation's folded side can be a fold where the halves of `x` sum to
    /// `(s, cy)`.
    fn sums_pass(&self, cx: &mut Context, s: u64, cy: bool) -> Result<bool, Error> {
        let Some(bs) = self.b_values(cx, s, cy)? else {
            return Ok(false);
        };
        Ok(self
            .eqs
            .iter()
            .zip(bs)
            .all(|(e, b)| self.is_fold(e.a.fold, self.fold_value(e, b))))
    }

    /// Every `(s, cy)` the halves of a solution can sum to, by a meet in the middle on the
    /// equation (with a side `B` that is a [`Program`]) that allows the fewest, each checked
    /// against every equation. `None` where no equation is one it can do within its steps.
    pub(crate) fn sums(&self, cx: &mut Context) -> Result<Option<Vec<(u64, bool)>>, Error> {
        let mut vals = Vec::new();
        // The equations by how many sampled sums they allow: the fewest, the cheapest.
        let mut order: Vec<(u64, &Equation, &Program)> = Vec::new();
        for eq in &self.eqs {
            let Some(p) = &eq.program else {
                continue;
            };
            let mut seed = 0x9e37_79b9_7f4a_7c15u64;
            let mut allowed = 0;
            for _ in 0..SAMPLES {
                seed = seed
                    .wrapping_mul(0x5851_f42d_4c95_7f2d)
                    .wrapping_add(0x1405_7b7e_f767_814f);
                let (s, cy) = ((seed >> 20) & self.hmask(), seed >> 63 == 1);
                allowed += u64::from(self.fits(eq, p, s, cy, &mut vals));
            }
            order.push((allowed, eq, p));
        }
        order.sort_by_key(|&(allowed, ..)| allowed);
        for (_, eq, p) in order {
            let Some(found) = self.meet(eq, p) else {
                continue;
            };
            let mut out = Vec::new();
            for (s, cy) in found {
                let others = (self.eqs.iter()).all(|e| {
                    e.program
                        .as_ref()
                        .is_none_or(|q| self.fits(e, q, s, cy, &mut vals))
                });
                if others && self.sums_pass(cx, s, cy)? {
                    out.push((s, cy));
                }
            }
            return Ok(Some(out));
        }
        Ok(None)
    }

    /// Every `(s, cy)` at which `eq` can hold, its side `B` the program `p`; `None` past
    /// [`MAX_STEPS`] or [`MAX_GUESSES`].
    ///
    /// With `s = sh·2^q + sl` (`q = W/2`) and `K = kh·2^W + kl`: `lo(b) = kl·s mod 2^W` and
    /// `hi(b) = nh + lo(b) + kl·cy + kh·s` (mod `2^W`), where `nh` is the high half of `kl·s`.
    /// On the low `q` bits, `lo(b)` is `kl·sl`'s, and `nh` is `P(sh) + Q(sl) + e` with `P(sh)`
    /// the high half of `kl·sh·2^q`, `Q(sl)` that of `kl·sl` and `e` a carry. For each `sl`, the
    /// low `q` bits of `hi(b)` that meet the equation are lifted bit by bit, and each gives
    /// the `sh` whose `P(sh)` it needs from a table.
    fn meet(&self, eq: &Equation, p: &Program) -> Option<Vec<(u64, bool)>> {
        let (w, hm) = (self.half, self.hmask());
        let q = w / 2;
        let qm = mask(q);
        let (kl, kh) = (p.k & hm, (p.k >> w) & hm);
        // The guesses: B's carries, then the join's, the negation's and the fold's.
        let join_at = p.carries;
        let neg_at = join_at + u32::from(eq.join != Join::Xor);
        let fold_at = neg_at + u32::from(eq.a.neg);
        let guesses = fold_at + 1;
        if guesses > MAX_GUESSES {
            return None;
        }
        // The sh by the low q bits of P(sh).
        let rest = w - q;
        let key = |sh: u64| (((u128::from(kl) * u128::from(sh)) << q) >> w) as u64 & qm;
        let mut starts = vec![0u32; (1usize << q) + 1];
        for sh in 0..1u64 << rest {
            starts[key(sh) as usize + 1] += 1;
        }
        for i in 1..starts.len() {
            starts[i] += starts[i - 1];
        }
        let mut fill = starts.clone();
        let mut by_key = vec![0u32; 1usize << rest];
        for sh in 0..1u64 << rest {
            let k = key(sh) as usize;
            by_key[fill[k] as usize] = sh as u32;
            fill[k] += 1;
        }
        let (ch, cl) = (eq.c >> w, eq.c & hm);
        let bit = |g: u64, i: u32| (g >> i) & 1;
        let mut steps = 0u64;
        let mut out = Vec::new();
        let mut halves = Vec::new();
        let mut exact = Vec::new();
        let mut prefixes = Vec::new();
        let mut next = Vec::new();
        for sl in 0..1u64 << q {
            let prod = u128::from(kl) * u128::from(sl);
            let (qh, nl) = ((prod >> w) as u64, prod as u64 & hm);
            for g in 0..1u64 << guesses {
                // The relation's residue at the low half nl and high half bhi of b.
                let mut residue = |bhi: u64| -> u64 {
                    let (bh, bl) = p.halves((bhi, nl), w, g, &mut halves);
                    let j = bit(g, join_at);
                    let (mut ah, mut al) = match eq.join {
                        Join::Xor => (ch ^ bh, cl ^ bl),
                        Join::Add => (ch.wrapping_sub(bh).wrapping_sub(j), cl.wrapping_sub(bl)),
                        Join::Sub => (ch.wrapping_add(bh).wrapping_add(j), cl.wrapping_add(bl)),
                        Join::Rsub => (bh.wrapping_sub(ch).wrapping_sub(j), bl.wrapping_sub(cl)),
                    };
                    if eq.a.neg {
                        (ah, al) = (
                            ah.wrapping_neg().wrapping_sub(bit(g, neg_at)),
                            al.wrapping_neg(),
                        );
                    }
                    match eq.a.fold {
                        Fold::Minus => ah.wrapping_add(al).wrapping_add(bit(g, fold_at)),
                        Fold::Plus => ah.wrapping_sub(al).wrapping_sub(bit(g, fold_at)),
                    }
                };
                prefixes.clear();
                prefixes.push(0u64);
                for i in 0..q {
                    let low = mask(i + 1);
                    next.clear();
                    for &r in &prefixes {
                        for r in [r, r | (1 << i)] {
                            if residue(r) & low == 0 {
                                next.push(r);
                            }
                        }
                    }
                    steps += next.len() as u64;
                    if steps > MAX_STEPS {
                        return None;
                    }
                    core::mem::swap(&mut prefixes, &mut next);
                }
                for &r in &prefixes {
                    for cy in [false, true] {
                        for e in 0..2u64 {
                            // r = P(sh) + Q(sl) + e + nl + kl·cy + kh·sl (mod 2^q)
                            let want = r
                                .wrapping_sub(qh)
                                .wrapping_sub(e)
                                .wrapping_sub(nl)
                                .wrapping_sub(kl.wrapping_mul(u64::from(cy)))
                                .wrapping_sub(kh.wrapping_mul(sl))
                                & qm;
                            let (from, to) = (starts[want as usize], starts[want as usize + 1]);
                            steps += u64::from(to - from);
                            if steps > MAX_STEPS {
                                return None;
                            }
                            for &sh in &by_key[from as usize..to as usize] {
                                let s = (u64::from(sh) << q) | sl;
                                if self.fits(eq, p, s, cy, &mut exact) {
                                    out.push((s, cy));
                                }
                            }
                        }
                    }
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        Some(out)
    }

    /// The constraint every solution's halves sum `(s, cy)` meets, over a fresh `W`-bit `s`
    /// and 1-bit `cy`: `(constraint, s, cy)`.
    pub(crate) fn filters(&self, cx: &mut Context) -> Result<(Expr, Expr, Expr), Error> {
        let hw = Width::new(self.half as u16)?;
        let s = cx.fresh_symbol(hw)?;
        let cy = cx.fresh_symbol(Width::W1)?;
        let cyw = cx.zext(cy, hw)?;
        let hi = cx.bin(BinOp::Add, s, cyw)?;
        let vv = cx.concat(hi, s)?;
        let ones = cx.constant(&BitVec::ones(hw))?;
        let zero = cx.constant(&BitVec::zero(hw))?;
        let one = cx.constant(&BitVec::one(hw))?;
        // (s, cy) = (2^W - 1, 1) is no sum of two halves.
        let top = cx.cmp(CmpOp::Eq, s, ones)?;
        let top = cx.bin(BinOp::And, top, cy)?;
        let mut all = cx.un(UnOp::Not, top)?;
        for eq in &self.eqs {
            let b = match (eq.b, self.v) {
                (Some(b), Some(v)) => cx.substitute(&[b], &[(v, vv)])?[0],
                (Some(_), None) => continue,
                (None, _) => cx.constant(&BitVec::zero(self.width))?,
            };
            let c = cx.constant(&BitVec::wrapping_from_u64(self.width, eq.c))?;
            let a = match eq.join {
                Join::Xor => cx.bin(BinOp::Xor, c, b)?,
                Join::Add => cx.bin(BinOp::Sub, c, b)?,
                Join::Sub => cx.bin(BinOp::Add, c, b)?,
                Join::Rsub => cx.bin(BinOp::Sub, b, c)?,
            };
            let y = if eq.a.neg { cx.un(UnOp::Neg, a)? } else { a };
            let yh = cx.extract(y, self.half as u16, hw)?;
            let yl = cx.extract(y, 0, hw)?;
            let (z, other) = match eq.a.fold {
                Fold::Minus => (cx.bin(BinOp::Add, yh, yl)?, ones),
                Fold::Plus => (cx.bin(BinOp::Sub, yh, yl)?, one),
            };
            let is0 = cx.cmp(CmpOp::Eq, z, zero)?;
            let is1 = cx.cmp(CmpOp::Eq, z, other)?;
            let ok = cx.bin(BinOp::Or, is0, is1)?;
            all = cx.bin(BinOp::And, all, ok)?;
        }
        Ok((all, s, cy))
    }

    /// The values of `x` whose halves sum to `(s, cy)` that the first equation with a side
    /// `±fold(K·u)` allows.
    pub(crate) fn solutions(&self, cx: &mut Context, s: u64, cy: bool) -> Result<Vec<u64>, Error> {
        let (w, hm) = (self.half, self.hmask());
        let Some(bs) = self.b_values(cx, s, cy)? else {
            return Ok(Vec::new());
        };
        let Some((eq, b, (uneg, k))) =
            (self.eqs.iter().zip(bs)).find_map(|(e, b)| e.a_mul.map(|m| (e, b, m)))
        else {
            return Ok(Vec::new());
        };
        // fold(K·u), u = (-t - br)·2^W + t; with n = K·t = nh·2^W + nl,
        // lo(K·u) = nl and hi(K·u) = nh - nl - K·br.
        let y = self.fold_value(eq, b);
        let y = if uneg {
            y.wrapping_neg() & self.mask()
        } else {
            y
        };
        let lo = y & hm;
        let md = Modular::new(k, (1u64 << (w + 1)) + 1, w);
        let mut ts = Vec::new();
        let mut found = Vec::new();
        for br in [0u64, 1] {
            let kb = k.wrapping_mul(br);
            found.clear();
            match eq.a.fold {
                // lo = 2·nl - nh + K·br: nh = 2·nl - l' + j·2^W with j in -1..=1, so
                // K·t ≡ (j·2^W - l')·2^W (mod 2^(W+1) + 1).
                Fold::Minus => {
                    let Some(md) = &md else {
                        return Ok(Vec::new());
                    };
                    let l2 = i128::from(lo.wrapping_sub(kb) & hm);
                    for j in -1..=1i128 {
                        md.solve(((j << w) - l2) << w, &mut found);
                    }
                }
                // lo = nh - K·br: K·t lies in [nh·2^W, (nh + 1)·2^W).
                Fold::Plus => {
                    let nh = lo.wrapping_add(kb) & hm;
                    if !interval(k, u128::from(nh) << w, w, &mut found) {
                        return Ok(Vec::new());
                    }
                }
            }
            ts.extend(found.iter().map(|&t| (t, br)));
        }
        // l + h = s, l - h = t (mod 2^W): 2·l = s + t, two values of l.
        let mut out = Vec::new();
        for (t, br) in ts {
            let sum = s.wrapping_add(t) & hm;
            if sum & 1 != 0 {
                continue;
            }
            for l in [sum >> 1, (sum >> 1) | (1 << (w - 1))] {
                let h = s.wrapping_sub(l) & hm;
                if (l + h > hm) == cy && u64::from(l < h) == br {
                    out.push((h << w) | l);
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        Ok(out)
    }
}

/// `predicates` as a [`System`]: one symbol of an even width up to 64, read through
/// equations at least one of which has a side `±fold(K·(x - rotl(x, W)))`.
pub(crate) fn recognize(cx: &mut Context, predicates: &[Expr]) -> Result<Option<System>, Error> {
    let syms = cx.symbols_in(predicates)?;
    let [sym] = syms[..] else {
        return Ok(None);
    };
    let (Some(key), Some(width)) = (cx.symbol_key(sym).cloned(), cx.symbol_width(sym)) else {
        return Ok(None);
    };
    let n = u32::from(width.bits());
    if n % 2 != 0 || !(4..=64).contains(&n) {
        return Ok(None);
    }
    let Some(x) = cx.find_symbol(&key) else {
        return Ok(None);
    };
    let half = n / 2;
    let mut v = None;
    let mut eqs = Vec::new();
    for (t, c) in equalities(cx, predicates, width)? {
        if let Some(e) = equation(cx, x, half, mask(n), &mut v, t, c)? {
            eqs.push(e);
        }
    }
    if v.is_none() || !eqs.iter().any(|e| e.a_mul.is_some()) {
        return Ok(None);
    }
    Ok(Some(System {
        key,
        width,
        half,
        v,
        eqs,
    }))
}
