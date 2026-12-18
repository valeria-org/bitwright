//! Values of a few bits (called by the bitwise pass): a node that only a field of at most
//! [`MAX_BITS`] bits decides is read as its table over that field and written in the smallest
//! form the table has. `zext<64>(concat(zext<4>(t) - 1, …)) | select(t != 0, …)` over the two
//! bits `t` of `x` is `zext<64>(trunc<2>(x)) * 8 + 0xef8`, `a + sext<4>(b) - ~a` with `a` and
//! `b` the high three bits and the low bit of a nibble is the nibble xored with 1, and a
//! disjunction of equalities of a nibble with the eight values of even weight is its parity.
//!
//! *The field.* The bits a node's value depends on are found structurally, from the node
//! down: each operation demands of its operands the bits its demanded bits read (a sum, a
//! difference or a product the bits up to its highest demanded one, a mask or a shift by a
//! constant the bits it keeps, a cast the bits it moves, a comparison every bit). The cone is
//! opened one node at a time, the highest-numbered first, so that every reader of the node
//! opened is open already and its demand complete. A node something outside the cone reads
//! stays closed: the form replaces what only the node reads, so a value shared elsewhere is
//! read as it is, never computed again narrower (with sharing ignored, a reader is one below
//! the node, so the decision is the node's alone). What is not open is the cut, every path
//! from the node to its leaves crosses it, and each node of the cut is read only at its
//! demanded bits. A cut of one node whose demanded bits lie in a run of at most
//! [`MAX_BITS`] is a field; so is a cut of two nodes with runs of equal length the node reads
//! only through their xor or their difference, which the table over both runs shows: the
//! table at `(x, y)` is the table at `(x ^ y, 0)` (or `(x − y, 0)`) everywhere.
//!
//! *What is left to other passes.* A cone in which no opened node reads two values, a chain of
//! casts and operations with constants, is left to the casts and the linear pass: the form
//! would only spell the chain again, narrower. A cone of bit moves alone (bitwise operations,
//! shifts by constants, casts and concatenations) is left to the bitwise and the shuffle
//! passes, which read the whole word it may be a part of: a field placed by pieces is one
//! piece of a word laid out nibble by nibble.
//!
//! *The proof.* Demanded bits over-approximate dependence, so a table that the demanded bits of
//! the cut index in full, each node of the cut taken as an independent value, is the node's
//! value at every input: exhausting the field is a proof, not a sample. The forms are
//! `a·t + b` and `t·a ^ b` (the field extended or cut to the node's width), and for a bit the
//! parity of the field, `trunc<1>(popcnt(t))`, or its complement; a constant table is left to
//! the facts.

use super::{Fin, PassKind, Runner, Step, Stop, finish, worth_building};
use crate::BitVec;
use crate::engine::budget::Counter;
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::ops::{BinOp, UnOp};
use crate::value::narrow::{self, mask};

/// The most bits of the cut a table is taken over.
const MAX_BITS: u32 = 8;

/// The most nodes of the cone opened.
const MAX_OPEN: usize = 48;

/// The most nodes in the cut while opening.
const MAX_CUT: usize = 16;

/// The most nodes walked to find whether a node of the cut is read below another (with
/// sharing ignored): past it, it is.
const MAX_WALK: usize = 256;

/// The fewest nodes opened above a cut before its table is read: fewer, and the node is about
/// as small as any form of the table.
const MIN_OPEN: usize = 4;

/// How the node reads the nodes of a cut of two.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pair {
    /// Through the first alone.
    First,
    /// Through the second alone.
    Second,
    /// Through their xor.
    Xor,
    /// Through their difference.
    Sub,
}

/// The smallest form of a table over a field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    /// `a·t + b`.
    Affine(u128, u128),
    /// `t·a ^ b`.
    Xor(u128, u128),
    /// The parity of `t`, complemented when set.
    Parity(bool),
}

/// The highest set bit of `d` and every bit below it.
fn smear(d: u128) -> u128 {
    if d == 0 {
        0
    } else {
        mask((128 - d.leading_zeros()) as u16)
    }
}

/// The value of constant `i`, when it fits.
fn small(cx: &Context, i: u32) -> Option<u128> {
    cx.const_val(i).and_then(|v| v.to_u128())
}

/// The bits of each operand of `i` that its bits `d` read, as `(operand, bits)` pairs.
fn demand(cx: &Context, i: u32, d: u128, out: &mut Vec<(u32, u128)>) {
    let node = cx.node(i);
    let w = node.width;
    let full = |c: u32| mask(cx.wid(c));
    match node.op {
        OpCode::Zext => out.push((node.a, d & full(node.a))),
        OpCode::Sext => {
            let s = cx.wid(node.a);
            let sign = if d >> s != 0 { 1 << (s - 1) } else { 0 };
            out.push((node.a, (d & mask(s)) | sign));
        }
        OpCode::Extract => out.push((node.a, d << node.b)),
        OpCode::Concat => {
            let lw = cx.wid(node.b);
            out.push((node.a, d >> lw));
            out.push((node.b, d & mask(lw)));
        }
        OpCode::Select => {
            out.push((node.a, 1));
            out.push((node.b, d));
            out.push((node.c, d));
        }
        OpCode::Not => out.push((node.a, d)),
        OpCode::Neg => out.push((node.a, smear(d))),
        OpCode::Add | OpCode::Sub => {
            out.push((node.a, smear(d)));
            out.push((node.b, smear(d)));
        }
        OpCode::Mul => {
            // The trailing zeros of a constant factor shift the other one up.
            let s = smear(d);
            let tz = |c: u32| small(cx, c).map_or(0, |v| v.trailing_zeros().min(128));
            out.push((node.a, s.checked_shr(tz(node.b)).unwrap_or(0)));
            out.push((node.b, s.checked_shr(tz(node.a)).unwrap_or(0)));
        }
        OpCode::And | OpCode::Or => {
            // A constant operand decides the bits it absorbs.
            let keep = |c: u32| match small(cx, c) {
                Some(v) if node.op == OpCode::And => v,
                Some(v) => !v & mask(w),
                None => mask(w),
            };
            out.push((node.a, d & keep(node.b)));
            out.push((node.b, d & keep(node.a)));
        }
        OpCode::Xor => {
            out.push((node.a, d));
            out.push((node.b, d));
        }
        OpCode::Shl | OpCode::LShr | OpCode::AShr | OpCode::RotL | OpCode::RotR
            if small(cx, node.b).is_some() =>
        {
            let k = small(cx, node.b).unwrap_or(0);
            let ww = u128::from(w);
            let m = mask(w);
            let x = match node.op {
                OpCode::Shl if k < ww => d >> k,
                OpCode::LShr if k < ww => (d << k) & m,
                OpCode::AShr => {
                    let k = k.min(ww - 1) as u32;
                    let high = d.checked_shr(u32::from(w) - k).unwrap_or(0);
                    let sign = if high != 0 { 1 << (w - 1) } else { 0 };
                    ((d << k) & m) | sign
                }
                OpCode::RotL | OpCode::RotR => {
                    let r = (k % ww) as u32;
                    let r = if node.op == OpCode::RotL {
                        r
                    } else {
                        (u32::from(w) - r) % u32::from(w)
                    };
                    // Bit `j` of the result is bit `j − r` of the operand.
                    if r == 0 {
                        d
                    } else {
                        ((d >> r) | (d << (u32::from(w) - r))) & m
                    }
                }
                _ => 0,
            };
            out.push((node.a, x));
            out.push((node.b, 0));
        }
        _ => {
            for c in node.children() {
                out.push((c, full(c)));
            }
        }
    }
}

/// Whether `i` only moves bits: a bitwise operation, a shift by a constant, a cast or a
/// concatenation.
fn moves(cx: &Context, i: u32) -> bool {
    let node = cx.node(i);
    match node.op {
        OpCode::Not
        | OpCode::And
        | OpCode::Or
        | OpCode::Xor
        | OpCode::Zext
        | OpCode::Sext
        | OpCode::Extract
        | OpCode::Concat => true,
        OpCode::Shl | OpCode::LShr | OpCode::AShr | OpCode::RotL | OpCode::RotR => {
            cx.is_const(node.b)
        }
        _ => false,
    }
}

/// The value of the opened node `i` from the values of its operands in `vals`.
fn value(cx: &Context, i: u32, vals: &IdMap<u32, u128>) -> u128 {
    let node = cx.node(i);
    let w = node.width;
    let v = |c: u32| vals[&c];
    match node.op {
        OpCode::Zext => v(node.a),
        OpCode::Sext => (narrow::signed(v(node.a), cx.wid(node.a)) as u128) & mask(w),
        OpCode::Extract => (v(node.a) >> node.b) & mask(w),
        OpCode::Concat => (v(node.a) << cx.wid(node.b)) | v(node.b),
        OpCode::Select => {
            if v(node.a) != 0 {
                v(node.b)
            } else {
                v(node.c)
            }
        }
        op => {
            if let Some(u) = op.as_un() {
                narrow::un(u, w, v(node.a))
            } else if let Some(c) = op.as_cmp() {
                u128::from(narrow::cmp(c, cx.wid(node.a), v(node.a), v(node.b)))
            } else {
                // `interpreted` admits no other operation.
                op.as_bin()
                    .map_or(0, |b| narrow::bin(b, w, v(node.a), v(node.b)))
            }
        }
    }
}

/// Context-independent topological order for the cut: higher DAG height first when popped
/// from the back, breaking ties by canonical structural order rather than node ID.
fn cut_cmp(cx: &Context, a: u32, b: u32) -> std::cmp::Ordering {
    cx.meta[a as usize]
        .height
        .cmp(&cx.meta[b as usize].height)
        .then_with(|| cx.order(a, b))
}

/// The opened cone and its cut, with what evaluating it needs.
struct Cone {
    /// The opened nodes, in the order they were popped from the back of `cut` (highest DAG
    /// height first, ties broken by canonical structural order).
    open: Vec<u32>,
    /// The cut: each node and its demanded bits, kept sorted ascending by [`cut_cmp`].
    cut: Vec<(u32, u128)>,
    /// Values of the constants, then of the cut and the opened nodes at a point.
    vals: IdMap<u32, u128>,
}

impl Cone {
    fn cut_remove(&mut self, cx: &Context, id: u32) -> u128 {
        let idx = self
            .cut
            .partition_point(|&(c, _)| cut_cmp(cx, c, id).is_lt());
        self.cut.remove(idx).1
    }

    fn cut_or_insert(&mut self, cx: &Context, id: u32, m: u128) {
        let idx = self
            .cut
            .partition_point(|&(c, _)| cut_cmp(cx, c, id).is_lt());
        if let Some(entry) = self.cut.get_mut(idx)
            && entry.0 == id
        {
            entry.1 |= m;
        } else {
            self.cut.insert(idx, (id, m));
        }
    }

    /// The node's value with the cut's nodes at `at`.
    fn eval(&mut self, cx: &Context, at: &[(u32, u128)]) -> u128 {
        for &(c, v) in at {
            self.vals.insert(c, v);
        }
        for &i in self.open.iter().rev() {
            let x = value(cx, i, &self.vals);
            self.vals.insert(i, x);
        }
        self.vals[&self.open[0]]
    }
}

/// The run of bits `[lo, lo + k)` that holds `m` (non-zero).
fn run(m: u128) -> (u16, u32) {
    let lo = m.trailing_zeros();
    (lo as u16, 128 - m.leading_zeros() - lo)
}

/// The smallest form of `g`, a table over a field of `k` bits with values of `w` bits.
fn form(g: &[u128], w: u16) -> Option<Form> {
    let m = mask(w);
    let b = g[0];
    if g.iter().all(|&v| v == b) {
        return None;
    }
    let a = g[1].wrapping_sub(b) & m;
    if g.iter()
        .enumerate()
        .all(|(t, &v)| a.wrapping_mul(t as u128).wrapping_add(b) & m == v)
    {
        return Some(Form::Affine(a, b));
    }
    let a = g[1] ^ b;
    if g.iter()
        .enumerate()
        .all(|(t, &v)| a.wrapping_mul(t as u128) & m == v ^ b)
    {
        return Some(Form::Xor(a, b));
    }
    if w == 1
        && g.iter()
            .enumerate()
            .all(|(t, &v)| u128::from(t.count_ones() & 1) ^ b == v)
    {
        return Some(Form::Parity(b == 1));
    }
    None
}

/// An upper bound of the nodes [`build`] adds for `form` over a field that takes `field`.
fn estimate(form: Form, field: u32, k: u32, w: u16) -> u32 {
    let cast = u32::from(k != u32::from(w));
    field
        + match form {
            Form::Affine(a, b) | Form::Xor(a, b) => {
                cast + 2 * u32::from(a != 1) + 2 * u32::from(b != 0)
            }
            Form::Parity(not) => 2 + u32::from(not),
        }
}

/// Builds `form` over the field `t` of `k` bits, at width `w`.
fn build(cx: &mut Context, form: Form, t: u32, k: u32, w: u16) -> Result<u32, crate::Error> {
    let konst = |cx: &mut Context, v: u128| {
        cx.mk_const(&BitVec::wrapping_from_u128(crate::Width::new(w)?, v))
    };
    match form {
        Form::Affine(a, b) | Form::Xor(a, b) => {
            let mut e = match k.cmp(&u32::from(w)) {
                core::cmp::Ordering::Less => cx.c_zext(t, w)?,
                core::cmp::Ordering::Greater => cx.c_extract(t, 0, w)?,
                core::cmp::Ordering::Equal => t,
            };
            if a != 1 {
                let c = konst(cx, a)?;
                e = cx.c_bin(BinOp::Mul, e, c)?;
            }
            if b != 0 {
                let c = konst(cx, b)?;
                let op = if matches!(form, Form::Affine(..)) {
                    BinOp::Add
                } else {
                    BinOp::Xor
                };
                e = cx.c_bin(op, e, c)?;
            }
            Ok(e)
        }
        Form::Parity(not) => {
            let p = cx.c_un(UnOp::Popcnt, t)?;
            let p = cx.c_extract(p, 0, 1)?;
            if not { cx.c_un(UnOp::Not, p) } else { Ok(p) }
        }
    }
}

/// How a node with table `f` over the runs of two nodes (`f[x << k | y]`, `x` the first's run
/// and `y` the second's, `k` bits each) reads them, if through a field of `k` bits.
fn pair(f: &[u128], k: u32) -> Option<Pair> {
    let m = (1usize << k) - 1;
    let at = |x: usize, y: usize| f[(x << k) | y];
    let all = |p: Pair| {
        (0..=m).all(|x| {
            (0..=m).all(|y| {
                at(x, y)
                    == match p {
                        Pair::First => at(x, 0),
                        Pair::Second => at(0, y),
                        Pair::Xor => at(x ^ y, 0),
                        Pair::Sub => at(x.wrapping_sub(y) & m, 0),
                    }
            })
        })
    };
    [Pair::First, Pair::Second, Pair::Xor, Pair::Sub]
        .into_iter()
        .find(|&p| all(p))
}

/// Whether opening `i` at demanded bits `d` reads a sum, difference or product at fewer bits
/// than its own. Ignoring sharing, that is left to the casts pass, which narrows arithmetic
/// where its readers allow: whether something else reads the word whole is a question of
/// sharing, and where it does, the form spells the low bits again beside it.
fn narrows(cx: &Context, i: u32, d: u128) -> bool {
    let node = cx.node(i);
    matches!(node.op, OpCode::Add | OpCode::Sub | OpCode::Mul) && d != mask(node.width)
}

/// A node that a field of at most [`MAX_BITS`] bits decides, written in the smallest form of its
/// table over the field (see the module notes). `Step::Normal` when there is none or it does
/// not pay.
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let w = cx.wid(n);
    if cx.is_const(n) || !super::predicate::interpreted(cx, n) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let mut cone = Cone {
        open: Vec::new(),
        cut: vec![(n, mask(w))],
        vals: IdMap::default(),
    };
    let mut fin = Fin::FINAL;
    let mut work = 0u64;
    let mut ops = Vec::with_capacity(3);
    let mut others = Vec::with_capacity(MAX_CUT + 1);
    let alone = super::alone(r);
    if !alone {
        super::refresh_uses(r, cx)?;
    }
    // The reads of each node by the opened nodes.
    let mut reads: IdMap<u32, u32> = IdMap::default();
    // Whether an opened node reads two values, and whether one is more than a bit move (see
    // the module notes).
    let mut join = false;
    let mut arith = false;
    loop {
        // Open the highest-numbered node of the cut that can be opened: one the programs
        // interpret that nothing outside the cone reads. Weighing sharing, a reader is one in
        // the live roots (and the decision provisional); ignoring it, one below `n`, which is
        // a node of the cut reaching it, every reader below `n` being open or below the cut.
        let mut next = None;
        for &(i, d_i) in cone.cut.iter().rev() {
            if !super::predicate::interpreted(cx, i) {
                continue;
            }
            let closed = i != n
                && (alone
                    || r.life.live.uses(i).unwrap_or(0) > reads.get(&i).copied().unwrap_or(0))
                && if !alone && !fin.done {
                    true
                } else {
                    // Closed below `n`, or (weighing sharing) by sharing alone: not final then.
                    let below = narrows(cx, i, d_i) || {
                        others.clear();
                        others.extend(cone.cut.iter().filter_map(|&(c, _)| (c != i).then_some(c)));
                        let (reads, walked) = super::reads_below(cx, &others, i, 0, MAX_WALK);
                        work += walked as u64;
                        reads != Some(0)
                    };
                    if !alone && !below {
                        fin = fin.and(Fin::PROVISIONAL);
                    }
                    !alone || below
                };
            if !closed {
                next = Some(i);
                break;
            }
        }
        let Some(i) = next else {
            break;
        };
        if cone.open.len() == MAX_OPEN {
            break;
        }
        let d = cone.cut_remove(cx, i);
        cone.open.push(i);
        for c in cx.node(i).children() {
            *reads.entry(c).or_insert(0) += 1;
        }
        work += 1 + cone.cut.len() as u64;
        ops.clear();
        demand(cx, i, d, &mut ops);
        arith |= !moves(cx, i);
        let mut read = None;
        for &(c, m) in &ops {
            if m != 0 && !cx.is_const(c) {
                join |= read.is_some_and(|x| x != c);
                read = Some(c);
            }
        }
        for &(c, m) in &ops {
            if let Some(v) = small(cx, c) {
                cone.vals.insert(c, v);
            } else if m == 0 {
                // Read at no demanded bit: any value is the node's.
                cone.vals.entry(c).or_insert(0);
            } else if cx.is_const(c) || cx.wid(c) > 128 {
                // A constant or a node wider than the values held.
                r.meter.charge(Counter::PassWork, work / 64 + 1)?;
                return Ok(Step::Normal(fin));
            } else {
                cone.cut_or_insert(cx, c, m);
            }
        }
        if cone.cut.len() > MAX_CUT {
            break;
        }
        // Any cut node that cannot open stays in the cut and its demanded bits only grow: once
        // more than two such nodes exist or their run spans exceed `MAX_BITS`, no `(1..=2)`-node
        // table of at most `MAX_BITS` bits can ever arise from further opening.
        let mut stuck_count = 0usize;
        let mut stuck_bits = 0u32;
        for &(c, m) in &cone.cut {
            if !super::predicate::interpreted(cx, c) {
                stuck_count += 1;
                stuck_bits = stuck_bits.saturating_add(run(m).1);
                if stuck_count > 2 || stuck_bits > MAX_BITS {
                    break;
                }
            }
        }
        if stuck_count > 2 || stuck_bits > MAX_BITS {
            break;
        }
        // An empty cut is a constant, left to the facts.
        if !join || !arith || cone.open.len() < MIN_OPEN || !(1..=2).contains(&cone.cut.len()) {
            continue;
        }
        let atoms = cone.cut.clone();
        let runs: Vec<(u16, u32)> = atoms.iter().map(|&(_, m)| run(m)).collect();
        let total: u32 = runs.iter().map(|&(_, k)| k).sum();
        if total > MAX_BITS || (runs.len() == 2 && runs[0].1 != runs[1].1) {
            continue;
        }
        let k = runs[0].1;
        let rows = 1usize << total;
        work += (rows * cone.open.len()) as u64;
        let mut f = vec![0u128; rows];
        for (row, v) in f.iter_mut().enumerate() {
            let at: Vec<(u32, u128)> = if runs.len() == 1 {
                vec![(atoms[0].0, (row as u128) << runs[0].0)]
            } else {
                vec![
                    (atoms[0].0, ((row >> k) as u128) << runs[0].0),
                    (atoms[1].0, ((row as u128) & mask(k as u16)) << runs[1].0),
                ]
            };
            *v = cone.eval(cx, &at);
        }
        let how = if runs.len() == 1 {
            None
        } else {
            match pair(&f, k) {
                Some(p) => Some(p),
                None => continue,
            }
        };
        // The table over the field: `x` at `y` = 0 for a pair, `y` at `x` = 0 for the second.
        let g: Vec<u128> = (0..1usize << k)
            .map(|t| match how {
                Some(Pair::Second) => f[t],
                _ => f[t << (total - k)],
            })
            .collect();
        let Some(form) = form(&g, w) else {
            continue;
        };
        // The node of the field when it is one node's run.
        let one = match how {
            None | Some(Pair::First) => Some(0),
            Some(Pair::Second) => Some(1),
            Some(_) => None,
        };
        let stops: Vec<u32> = match one {
            Some(j) => vec![atoms[j].0],
            None => atoms.iter().map(|&(c, _)| c).collect(),
        };
        let field = match one {
            Some(j) => u32::from(k != u32::from(cx.wid(atoms[j].0))),
            None => 3,
        };
        if let Some(f) = worth_building(r, cx, n, &stops, estimate(form, field, k, w))? {
            fin = fin.and(f);
            continue;
        }
        r.meter.charge(Counter::PassWork, work / 64 + 1)?;
        work = 0;
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| {
            let t = match one {
                Some(j) => cx.c_extract(atoms[j].0, runs[j].0, k as u16)?,
                None => {
                    let first = cx.c_extract(atoms[0].0, runs[0].0, k as u16)?;
                    let second = cx.c_extract(atoms[1].0, runs[1].0, k as u16)?;
                    let op = if how == Some(Pair::Xor) {
                        BinOp::Xor
                    } else {
                        BinOp::Sub
                    };
                    cx.c_bin(op, first, second)?
                }
            };
            build(cx, form, t, k, w)
        })?;
        match finish(r, cx, PassKind::Bitwise, n, e, before, &stops, Fin::FINAL)? {
            Step::Normal(f) => fin = fin.and(f),
            done => return Ok(done),
        }
    }
    r.meter.charge(Counter::PassWork, work / 64 + 1)?;
    Ok(Step::Normal(fin))
}

#[cfg(test)]
mod tests {
    use crate::engine::{Engine, Sharing, Strategy};
    use crate::{BitVec, Bounded, Context, Expr, FnEnv, ParseOptions, SymbolKey, Width};

    /// `src` (symbols of 64 bits unless written) through the deobfuscating strategy with
    /// sharing ignored: the input, the output, the output's text and its size.
    fn run(src: &str) -> (Context, Expr, Expr, String, u32) {
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate().with_sharing(Sharing::Ignored))
            .build()
            .unwrap();
        let mut cx = Context::new();
        let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let out = engine.simplify(&mut cx, e).unwrap().expr;
        let text = cx.display(out).to_string();
        let Bounded::Exact(size) = cx.dag_size(&[out], 1 << 10).unwrap() else {
            panic!("{text}");
        };
        (cx, e, out, text, size)
    }

    /// Whether `a` and `b` agree with every symbol at each of the boundary values (zero, all
    /// ones, the sign bit and the bits below it, carries across nibbles, single bits) and at
    /// random values.
    fn agree(cx: &mut Context, a: Expr, b: Expr) -> bool {
        let syms = cx.symbols_in(&[a, b]).unwrap();
        let keys: Vec<(SymbolKey, Width)> = syms
            .iter()
            .map(|&s| {
                (
                    cx.symbol_key(s).unwrap().clone(),
                    cx.symbol_width(s).unwrap(),
                )
            })
            .collect();
        let mut points: Vec<u64> = vec![
            0,
            u64::MAX,
            1 << 63,
            u64::MAX >> 1,
            0x0f0f_0f0f_0f0f_0f0f,
            0xf0f0_f0f0_f0f0_f0f0,
            0x8000_0000,
            0x7fff_ffff,
        ];
        points.extend((0..64).map(|i| 1u64 << i));
        let mut rng = crate::testutil::Rng(0x646f_6d61);
        points.extend((0..512).map(|_| rng.next()));
        // Each symbol at each point, the others at the point turned (so they differ).
        points.iter().all(|&p| {
            let vals: Vec<(SymbolKey, BitVec)> = keys
                .iter()
                .enumerate()
                .map(|(j, (k, w))| {
                    (
                        k.clone(),
                        BitVec::wrapping_from_u64(*w, p.rotate_left(17 * j as u32)),
                    )
                })
                .collect();
            let env =
                FnEnv(|k: &SymbolKey, _| vals.iter().find(|(kk, _)| kk == k).map(|(_, v)| *v));
            let r = cx.eval(&[a, b], &env).unwrap();
            r[0] == r[1]
        })
    }

    /// A value of two bits of `x`, read through a product, a concatenation and a select, is
    /// affine in them.
    #[test]
    fn two_bit_value_is_affine_in_its_field() {
        let (mut cx, e, out, text, size) = run(
            "zext<64>(concat(zext<4>(extract<4, 2>(~zext<16>(trunc<2>(x)) * -8)) - 1, \
             ~trunc<4>(x) << 3)) | select(extract<4, 2>(~zext<16>(trunc<2>(x)) * -8) != 0, \
             3840, 3584)",
        );
        assert!(size <= 7, "{text}");
        assert!(agree(&mut cx, e, out), "{text}");
    }

    /// `a + sext(b) - ~a`, `a` the high three bits and `b` the low bit of a nibble, is the
    /// nibble xored with 1.
    #[test]
    fn nibble_sum_is_its_xor() {
        let (mut cx, e, out, text, _) = run(
            "zext<4>(extract<36, 3>(y)) + sext<4>(extract<35, 1>(y)) - ~zext<4>(extract<36, 3>(y))",
        );
        assert_eq!(text, "extract<35, 4>(y) ^ 1");
        assert!(agree(&mut cx, e, out), "{text}");
    }

    /// The low bit read one place lower (bit 34, so the value reads five bits, and not in a
    /// form of their run) is not the nibble xored with 1.
    #[test]
    fn nibble_sum_one_bit_off_is_kept() {
        let (mut cx, e, out, text, _) = run(
            "zext<4>(extract<36, 3>(y)) + sext<4>(extract<34, 1>(y)) - ~zext<4>(extract<36, 3>(y))",
        );
        assert!(!text.contains("extract<35, 4>"), "{text}");
        assert!(agree(&mut cx, e, out), "{text}");
    }

    /// Equalities of the xor of two nibbles with the eight values of even weight are its
    /// parity; with one value changed they are not.
    #[test]
    fn even_weight_disjunction_is_parity() {
        let src = |last: &str| {
            format!(
                "(a:4 == b:4) | (a ^ b == 3) | (a ^ b == 5) | (a ^ b == 6) | (a ^ b == 9) | \
                 (a ^ b == 10) | (a ^ b == 12) | (a ^ b == {last})"
            )
        };
        let (mut cx, e, out, text, _) = run(&src("15"));
        assert!(
            text == "~trunc<1>(popcnt(a ^ b))" || text == "~trunc<1>(popcnt(b ^ a))",
            "{text}"
        );
        assert!(agree(&mut cx, e, out), "{text}");
        let (mut cx, e, out, text, _) = run(&src("14"));
        assert!(!text.contains("popcnt"), "{text}");
        assert!(agree(&mut cx, e, out), "{text}");
    }
}
