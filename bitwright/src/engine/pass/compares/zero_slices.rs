//! Conjunctions that zero the slices of one difference, read back as one equality.
//!
//! An equality `a == b` lowered limb by limb tests each limb of `d = a - b` for zero, in
//! whatever form each test was left in: a limb of `a` against that of `b` (`~a_k + b_k == -1`),
//! the limb with the borrow into it (`~a_k + zext(β_k) + b_k == -1`, `β_k = extract<k, 1>(a ^ b
//! ^ (a - b))`), the high bits of a prefix of the difference (`trunc<j>(a - (b & ~15))
//! <=u 2^(j - 4) - 1`). Each is a test that bits `[lo, hi)` of `d` are zero once the bits below
//! `lo` are: then `a` and `b` agree below `lo`, every borrow into a bit up to `lo` is 0, and
//! `(a >> s) - (b >> s)` is `d >> s` for every `s <= lo`.
//!
//! A test reads `extract<j, m>(e) == 0` of some `n`-bit `e` (an equality `x == y` with `e = x -
//! y`, `e <=u 2^j - 1` with `m = n - j`). With `e = ±((a >> s) - (b >> s)) + δ` modulo `2^n`,
//! where under `d`'s bits below `lo = s + j` being zero `δ` lies in `[0, 2^j)`, the bits below
//! `j` of `±(d >> s)` are zero and adding `δ` carries nothing into bit `j`, so the test is that
//! `extract<lo, m>(d)` is zero. Values are read as constants plus each bit of some nodes times
//! a coefficient (a slice of a sum of its own value is the slice; a low slice of a sum, the sum
//! of the operands' low slices), so `δ`, `e` less the difference, is again such a sum; a bit of
//! it that is a borrow into a bit up to `lo`, or a comparison of the slices of `a` and `b` below
//! `lo`, is a constant, a limb's carry out of `~a_k + b_k + c` over such slices is its carry in
//! `c`, and the rest must be nonnegative and below `2^j` at every input.
//!
//! Tests whose slices follow one another up from bit 0 are, by induction on the bits covered,
//! together `trunc<N>(a) == trunc<N>(b)`, `N` the top of the slices: each holds once the bits
//! below it are zero, and the first starts at 0. A test whose slice starts within `[0, N)`
//! holds once `trunc<N>` is equal, so it goes too. The pair `a`, `b` is one the tests read
//! both of, tried in the order the most tests read it; the equality replaces the tests it
//! covers when that is smaller.
//!
//! The carry out of the top limb of such a lowering is a test of the top slice of a
//! difference too: that slice all ones beside the same slice of the minuend zero is the borrow
//! of the difference (see [`bounded_borrow`]).

use super::carry_chains::{Carry, carry_out};
use super::{Context, Counter, Fin, OpCode, PassKind, Runner, Step, Stop, finish};
use crate::ops::{BinOp, CmpOp};

/// The most conjuncts read.
const MAX_TESTS: usize = 32;

/// The most pairs of operands tried.
const MAX_PAIRS: usize = 4;

/// The most work (nodes and bits visited) one reading of a value may take.
const MAX_WORK: usize = 4096;

pub(super) fn mask(n: u16) -> u64 {
    if n >= 64 { u64::MAX } else { (1u64 << n) - 1 }
}

/// A value modulo `2^n`: a constant plus each `(node, bit)` times a coefficient, sorted by
/// bit, without zero coefficients once [`Bits::normalize`]d.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Bits {
    n: u16,
    pub(super) k: u64,
    pub(super) terms: Vec<(u32, u16, u64)>,
}

impl Bits {
    pub(super) fn new(n: u16) -> Self {
        Bits {
            n,
            k: 0,
            terms: Vec::new(),
        }
    }

    fn normalize(&mut self) {
        let m = mask(self.n);
        self.k &= m;
        self.terms.sort_unstable_by_key(|&(id, bit, _)| (id, bit));
        let mut out: Vec<(u32, u16, u64)> = Vec::with_capacity(self.terms.len());
        for &(id, bit, c) in &self.terms {
            match out.last_mut() {
                Some(last) if last.0 == id && last.1 == bit => last.2 = last.2.wrapping_add(c) & m,
                _ => out.push((id, bit, c & m)),
            }
        }
        out.retain(|t| t.2 != 0);
        self.terms = out;
    }

    /// `self + scale·other`, both normalized, at `self`'s width.
    pub(super) fn add_scaled(&mut self, other: &Bits, scale: u64) {
        let m = mask(self.n);
        self.k = self.k.wrapping_add(other.k.wrapping_mul(scale)) & m;
        for &(id, bit, c) in &other.terms {
            self.terms.push((id, bit, c.wrapping_mul(scale) & m));
        }
        self.normalize();
    }

    /// Whether every input puts the value, read as an integer, below `2^n` without wrapping:
    /// all coefficients and the constant nonnegative with their sum below `2^n`.
    fn exact(&self) -> bool {
        let total: u128 =
            u128::from(self.k) + self.terms.iter().map(|t| u128::from(t.2)).sum::<u128>();
        total <= u128::from(mask(self.n))
    }

    /// The lowest bit of `id` the value reads, with its coefficient.
    fn lowest(&self, id: u32) -> Option<(u16, u64)> {
        self.terms
            .iter()
            .find(|t| t.0 == id)
            .map(|&(_, bit, c)| (bit, c))
    }
}

/// Reads values as [`Bits`], counting the work.
pub(super) struct Reader<'a> {
    pub(super) cx: &'a Context,
    pub(super) work: usize,
}

impl Reader<'_> {
    /// `id` (at least `n` bits wide) modulo `2^n`.
    pub(super) fn value(&mut self, id: u32, n: u16) -> Option<Bits> {
        let mut out = Bits::new(n);
        self.add(&mut out, id, 1)?;
        out.normalize();
        Some(out)
    }

    /// Bits `[s, s + len)` of `id` as an integer, modulo `2^n`.
    pub(super) fn slice_of(&mut self, id: u32, s: u16, len: u16, n: u16) -> Option<Bits> {
        let mut out = Bits::new(n);
        self.slice(&mut out, id, s, len, 1)?;
        out.normalize();
        Some(out)
    }

    fn tick(&mut self, by: usize) -> Option<()> {
        self.work += by;
        (self.work <= MAX_WORK).then_some(())
    }

    /// Adds `scale·id` modulo `2^out.n`, `id` at least that wide.
    fn add(&mut self, out: &mut Bits, id: u32, scale: u64) -> Option<()> {
        self.tick(1)?;
        let m = mask(out.n);
        let scale = scale & m;
        if scale == 0 {
            return Some(());
        }
        let cx = self.cx;
        let node = cx.node(id);
        let w = node.width;
        if w > 64 {
            return None;
        }
        let konst = |i: u32| cx.const_val(i).and_then(|v| v.to_u64());
        let kb = match node.op {
            OpCode::Mul | OpCode::Shl | OpCode::LShr | OpCode::And => konst(node.b),
            _ => None,
        };
        match (node.op, kb) {
            (OpCode::Const, _) => {
                out.k = out.k.wrapping_add(konst(id)?.wrapping_mul(scale)) & m;
                Some(())
            }
            (OpCode::Add, _) => {
                self.add(out, node.a, scale)?;
                self.add(out, node.b, scale)
            }
            (OpCode::Sub, _) => {
                self.add(out, node.a, scale)?;
                self.add(out, node.b, scale.wrapping_neg())
            }
            (OpCode::Neg, _) => self.add(out, node.a, scale.wrapping_neg()),
            (OpCode::Not, _) => {
                out.k = out.k.wrapping_sub(scale) & m;
                self.add(out, node.a, scale.wrapping_neg())
            }
            (OpCode::Mul, Some(c)) => self.add(out, node.a, scale.wrapping_mul(c)),
            (OpCode::Shl | OpCode::LShr, Some(k)) if k >= u64::from(w) => Some(()),
            (OpCode::Shl, Some(k)) => self.add(out, node.a, scale << k),
            (OpCode::LShr, Some(k)) => self.slice(out, node.a, k as u16, w - k as u16, scale),
            // Each run of the mask's bits is a slice in place.
            (OpCode::And, Some(mut c)) => {
                while c != 0 {
                    let lo = c.trailing_zeros() as u16;
                    let len = (c >> lo).trailing_ones() as u16;
                    self.slice(out, node.a, lo, len, scale << lo)?;
                    c &= !(mask(len) << lo);
                }
                Some(())
            }
            (OpCode::Extract, _) => self.slice(out, node.a, node.b as u16, w, scale),
            (OpCode::Zext, _) => self.slice(out, node.a, 0, cx.wid(node.a), scale),
            (OpCode::Concat, _) => {
                let lw = cx.wid(node.b);
                self.slice(out, node.b, 0, lw, scale)?;
                if lw < 64 {
                    self.slice(out, node.a, 0, w - lw, scale << lw)?;
                }
                Some(())
            }
            _ => self.bits(out, id, 0, w, scale),
        }
    }

    /// Adds `scale` times bits `[s, s + len)` of `id` read as an integer.
    fn slice(&mut self, out: &mut Bits, id: u32, s: u16, len: u16, scale: u64) -> Option<()> {
        self.tick(1)?;
        let cx = self.cx;
        let node = cx.node(id);
        if node.width > 64 {
            return None;
        }
        if s == 0 && len >= out.n {
            return self.add(out, id, scale);
        }
        let m = mask(out.n);
        match node.op {
            OpCode::Extract => self.slice(out, node.a, s + node.b as u16, len, scale),
            OpCode::Not => {
                out.k = out.k.wrapping_add(scale.wrapping_mul(mask(len))) & m;
                self.slice(out, node.a, s, len, scale.wrapping_neg())
            }
            OpCode::Zext => {
                let iw = cx.wid(node.a);
                if s >= iw {
                    return Some(());
                }
                self.slice(out, node.a, s, len.min(iw - s), scale)
            }
            OpCode::Concat => {
                let lw = cx.wid(node.b);
                if s < lw {
                    self.slice(out, node.b, s, len.min(lw - s), scale)?;
                }
                let top = s + len;
                if top > lw {
                    let from = s.max(lw);
                    let shift = from - s;
                    if shift < 64 {
                        self.slice(out, node.a, from - lw, top - from, scale << shift)?;
                    }
                }
                Some(())
            }
            OpCode::Const => {
                let v = cx.const_val(id).and_then(|v| v.to_u64())?;
                out.k = out
                    .k
                    .wrapping_add(((v >> s) & mask(len)).wrapping_mul(scale))
                    & m;
                Some(())
            }
            _ if s == 0 => {
                // A low slice of a sum is the sum of the operands' low slices, as an integer
                // where that cannot wrap.
                let mut low = Bits::new(len);
                self.add(&mut low, id, 1)?;
                low.normalize();
                if low.exact() {
                    out.add_scaled(&low, scale);
                    Some(())
                } else {
                    self.bits(out, id, s, len, scale)
                }
            }
            _ => self.bits(out, id, s, len, scale),
        }
    }

    /// Adds `scale` times bits `[s, s + len)` of `id` itself.
    fn bits(&mut self, out: &mut Bits, id: u32, s: u16, len: u16, scale: u64) -> Option<()> {
        let m = mask(out.n);
        for i in 0..len.min(64) {
            let c = (scale << i) & m;
            if c == 0 {
                break;
            }
            self.tick(1)?;
            out.terms.push((id, s + i, c));
        }
        Some(())
    }
}

/// `extract<j, m>(e) == 0`: `e` read at its width, `j`, `m`.
struct Test {
    leaf: u32,
    e: Bits,
    j: u16,
    m: u16,
}

/// The conjunct `leaf` as a zero test of a slice.
fn test_of(rd: &mut Reader<'_>, leaf: u32) -> Option<Test> {
    let cx = rd.cx;
    let node = cx.node(leaf);
    let n = cx.wid(node.a);
    if n > 64 || node.width != 1 {
        return None;
    }
    let low = |c: u64| (c != 0 && c & c.wrapping_add(1) == 0).then(|| c.trailing_ones() as u16);
    let konst = |i: u32| cx.const_val(i).and_then(|v| v.to_u64());
    let (e, j, m) = match node.op {
        OpCode::Eq => {
            let (x, y) = if cx.is_const(node.a) {
                (node.b, node.a)
            } else {
                (node.a, node.b)
            };
            let xn = cx.node(x);
            if konst(y) == Some(0) && xn.op == OpCode::Extract && xn.b != 0 {
                let src_w = cx.wid(xn.a);
                if src_w > 64 {
                    return None;
                }
                (rd.value(xn.a, src_w)?, xn.b as u16, xn.width)
            } else {
                let mut e = rd.value(x, n)?;
                let ry = rd.value(y, n)?;
                e.add_scaled(&ry, u64::MAX);
                (e, 0, n)
            }
        }
        OpCode::Ule => {
            let j = match konst(node.b)? {
                0 => 0,
                c => low(c)?,
            };
            if j >= n {
                return None;
            }
            (rd.value(node.a, n)?, j, n - j)
        }
        OpCode::Ult => {
            let c = konst(node.b)?;
            if !c.is_power_of_two() {
                return None;
            }
            let j = c.trailing_zeros() as u16;
            if j >= n {
                return None;
            }
            (rd.value(node.a, n)?, j, n - j)
        }
        _ => return None,
    };
    Some(Test { leaf, e, j, m })
}

/// The offsets `s` at which `e` may read `±((a >> s) - (b >> s))`: 0, and where the lowest bit
/// of `a` or `b` it reads is the `t`-th bit of the slice, its coefficient `±2^t`.
fn offsets(e: &Bits, a: u32, b: u32) -> Vec<u16> {
    let m = mask(e.n);
    let mut out = vec![0];
    for id in [a, b] {
        if let Some((bit, c)) = e.lowest(id) {
            let c = if c.is_power_of_two() {
                c
            } else {
                c.wrapping_neg() & m
            };
            if c.is_power_of_two() {
                let t = c.trailing_zeros() as u16;
                if t <= bit && !out.contains(&(bit - t)) {
                    out.push(bit - t);
                }
            }
        }
    }
    out
}

/// What a bit `δ` reads is once `a` and `b` agree below `lo`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fixed {
    Zero,
    One,
    Free,
}

/// Whether `id` is `a ^ b ^ ±(a - b)`, the borrows of the difference, in any order.
fn borrows(rd: &mut Reader<'_>, id: u32, a: u32, b: u32, d: &Bits) -> Option<bool> {
    let cx = rd.cx;
    let mut leaves = Vec::with_capacity(3);
    let mut stack = vec![id];
    while let Some(t) = stack.pop() {
        let node = cx.node(t);
        if node.op == OpCode::Xor && leaves.len() + stack.len() < 4 {
            stack.push(node.a);
            stack.push(node.b);
        } else {
            leaves.push(t);
        }
    }
    if leaves.len() != 3 || !leaves.contains(&a) || !leaves.contains(&b) {
        return Some(false);
    }
    let Some(&third) = leaves.iter().find(|&&t| t != a && t != b) else {
        return Some(false);
    };
    let v = rd.value(third, d.n)?;
    let mut neg = Bits::new(d.n);
    neg.add_scaled(d, u64::MAX);
    Some(v == *d || v == neg)
}

/// What a comparison of equal slices is: a constant, or the carry into a limb (negated).
#[derive(Clone, Copy)]
enum Equal {
    Const(bool),
    Follows(u32, bool),
}

/// A comparison of the slices `[q, q + l)` of `a` and `b` (either way round), or a limb's
/// carry out of `~x + y + c` with `x`, `y` those slices: `q + l`, and what it is where the
/// slices are equal (`p <u q` false, `p <=u q` true, the carry `c`).
fn slice_compare(rd: &mut Reader<'_>, id: u32, a: u32, b: u32) -> Option<Option<(u16, Equal)>> {
    let cx = rd.cx;
    let node = cx.node(id);
    let w = cx.wid(a);
    // The operands read as slices, and what equal slices make of the comparison.
    let mut cands: Vec<(Bits, Bits, u16, Equal)> = Vec::with_capacity(2);
    match node.op {
        OpCode::Ult | OpCode::Ule => {
            let l = cx.wid(node.a);
            if l > w {
                return Some(None);
            }
            let p = rd.value(node.a, l)?;
            let q = rd.value(node.b, l)?;
            cands.push((p, q, l, Equal::Const(node.op == OpCode::Ule)));
        }
        _ => {
            let Some((limb, neg)) = carry_out(cx, id) else {
                return Some(None);
            };
            let Some(x) = limb.x else {
                return Some(None);
            };
            let equal = match limb.c {
                Carry::Const(one) => Equal::Const(one != neg),
                Carry::Node(c) => Equal::Follows(c, neg),
            };
            let l = limb.w;
            if l > w {
                return Some(None);
            }
            let mut value = |t: Option<u32>| match t {
                Some(t) => rd.slice_of(t, 0, cx.wid(t), l),
                None => Some(Bits::new(l)),
            };
            let (vx, vy) = (value(Some(x))?, value(limb.y)?);
            // With `~x` and `y` equal, `x + y` is all ones and the carry out is the carry in.
            for (u, v) in [(&vx, &vy), (&vy, &vx)] {
                let mut p = Bits::new(l);
                p.k = mask(l);
                p.add_scaled(u, u64::MAX);
                cands.push((p, v.clone(), l, equal));
            }
        }
    }
    for (p, q, l, equal) in cands {
        for (x, y) in [(a, b), (b, a)] {
            for s in offsets(&p, x, x) {
                if s + l > w {
                    continue;
                }
                if rd.slice_of(x, s, l, l)? == p && rd.slice_of(y, s, l, l)? == q {
                    return Some(Some((s + l, equal)));
                }
            }
        }
    }
    Some(None)
}

/// The pair `a`, `b` and the difference `a - b` at their width, with what each node `δ`
/// reads is known to be.
struct Pair {
    a: u32,
    b: u32,
    d: Bits,
    /// Per node: the bits up to which it is a borrow of `a - b`, or a comparison of slices.
    nodes: Vec<(u32, Kind)>,
}

#[derive(Clone, Copy)]
enum Kind {
    Borrows,
    Compare(u16, Equal),
    Other,
}

impl Pair {
    fn fixed(&mut self, rd: &mut Reader<'_>, id: u32, bit: u16, lo: u16) -> Option<Fixed> {
        let kind = match self.nodes.iter().find(|t| t.0 == id) {
            Some(&(_, k)) => k,
            None => {
                let k = if rd.cx.wid(id) == self.d.n && borrows(rd, id, self.a, self.b, &self.d)? {
                    Kind::Borrows
                } else if let Some((top, equal)) = slice_compare(rd, id, self.a, self.b)? {
                    Kind::Compare(top, equal)
                } else {
                    Kind::Other
                };
                self.nodes.push((id, k));
                k
            }
        };
        Some(match kind {
            // The borrow into bit `p` reads only the bits below it.
            Kind::Borrows if bit <= lo => Fixed::Zero,
            Kind::Compare(top, equal) if top <= lo && bit == 0 => match equal {
                Equal::Const(true) => Fixed::One,
                Equal::Const(false) => Fixed::Zero,
                Equal::Follows(c, neg) => match self.fixed(rd, c, 0, lo)? {
                    Fixed::Zero if neg => Fixed::One,
                    Fixed::One if neg => Fixed::Zero,
                    f => f,
                },
            },
            _ => Fixed::Free,
        })
    }

    /// The slices of the difference `t` zeroes once the bits below them are: `(lo, hi)`.
    fn slices(&mut self, rd: &mut Reader<'_>, t: &Test, out: &mut Vec<(u16, u16)>) -> Option<()> {
        let n = t.e.n;
        let w = self.d.n;
        for s in offsets(&t.e, self.a, self.b) {
            if s + n > w {
                continue;
            }
            let mut diff = rd.slice_of(self.a, s, n, n)?;
            let rb = rd.slice_of(self.b, s, n, n)?;
            diff.add_scaled(&rb, u64::MAX);
            let lo = s + t.j;
            for sign in [u64::MAX, 1] {
                let mut delta = t.e.clone();
                delta.add_scaled(&diff, sign);
                let mut total = u128::from(delta.k);
                for &(id, bit, c) in &delta.terms {
                    match self.fixed(rd, id, bit, lo)? {
                        Fixed::Zero => {}
                        Fixed::One | Fixed::Free => total += u128::from(c),
                    }
                }
                if total < 1u128 << t.j {
                    out.push((lo, lo + t.m));
                    break;
                }
            }
        }
        Some(())
    }
}

/// The conjuncts of `n`, at most [`MAX_TESTS`].
fn conjuncts(cx: &Context, n: u32) -> Option<Vec<u32>> {
    let mut out = Vec::new();
    let mut stack = vec![n];
    while let Some(t) = stack.pop() {
        let node = cx.node(t);
        if node.op == OpCode::And {
            stack.push(node.b);
            stack.push(node.a);
            // Each waiting node holds a conjunct. Counting them ends the walk down a long
            // chain here, not at its first leaf: the chain is asked about at every link.
            if out.len() + stack.len() > MAX_TESTS {
                return None;
            }
        } else {
            out.push(t);
        }
    }
    Some(out)
}

/// A conjunction of zero tests of slices of one difference as an equality of the slices'
/// span with what it does not cover.
pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    if node.op != OpCode::And || node.width != 1 {
        return Ok(None);
    }
    let Some(leaves) = conjuncts(cx, n) else {
        return Ok(None);
    };
    let cmp = |i: &u32| matches!(cx.node(*i).op, OpCode::Eq | OpCode::Ule | OpCode::Ult);
    if leaves.iter().filter(|i| cmp(i)).count() < 2 {
        return Ok(None);
    }
    let mut rd = Reader { cx, work: 0 };
    let mut tests = Vec::with_capacity(leaves.len());
    let mut spent = 0;
    for &leaf in &leaves {
        rd.work = 0;
        if let Some(t) = test_of(&mut rd, leaf) {
            tests.push(t);
        }
        spent += rd.work;
    }
    // Pairs of equally wide nodes a test reads, the most read first (ties in the order met).
    let mut pairs: Vec<((u32, u32), usize)> = Vec::new();
    let mut pair_at: crate::hash::IdMap<(u32, u32), usize> = crate::hash::IdMap::default();
    for t in &tests {
        let mut ids: Vec<u32> = t.e.terms.iter().map(|t| t.0).collect();
        ids.dedup();
        spent += ids.len() * ids.len().saturating_sub(1) / 2;
        for (i, &x) in ids.iter().enumerate() {
            for &y in &ids[i + 1..] {
                let w = cx.wid(x);
                if w != cx.wid(y) || w < 2 {
                    continue;
                }
                match pair_at.entry((x, y)) {
                    std::collections::hash_map::Entry::Occupied(at) => pairs[*at.get()].1 += 1,
                    std::collections::hash_map::Entry::Vacant(at) => {
                        at.insert(pairs.len());
                        pairs.push(((x, y), 1));
                    }
                }
            }
        }
    }
    r.meter.charge(Counter::PassWork, spent as u64)?;
    spent = 0;
    pairs.sort_by_key(|p| core::cmp::Reverse(p.1));
    let mut best: Option<(u32, u32, u16, Vec<bool>)> = None;
    for &((a, b), _) in pairs.iter().take(MAX_PAIRS) {
        let w = cx.wid(a);
        rd.work = 0;
        let Some(d) = rd.slice_of(a, 0, w, w).and_then(|mut d| {
            let rb = rd.slice_of(b, 0, w, w)?;
            d.add_scaled(&rb, u64::MAX);
            Some(d)
        }) else {
            spent += rd.work;
            continue;
        };
        let mut pair = Pair {
            a,
            b,
            d,
            nodes: Vec::new(),
        };
        spent += rd.work;
        let mut spans: Vec<Vec<(u16, u16)>> = Vec::with_capacity(tests.len());
        for t in &tests {
            rd.work = 0;
            let mut s = Vec::new();
            // A test read past the work cap zeroes no slice.
            if pair.slices(&mut rd, t, &mut s).is_none() {
                s.clear();
            }
            spent += rd.work;
            spans.push(s);
        }
        // Grow the zeroed prefix of the difference while a test starts within it.
        let mut top = 0u16;
        loop {
            let next = spans
                .iter()
                .flatten()
                .filter(|&&(lo, hi)| lo <= top && hi > top)
                .map(|&(_, hi)| hi)
                .max();
            match next {
                Some(hi) => top = hi,
                None => break,
            }
        }
        let covered: Vec<bool> = spans
            .iter()
            .map(|s| s.iter().any(|&(lo, _)| lo <= top))
            .collect();
        if top == 0 || covered.iter().filter(|&&c| c).count() < 2 {
            continue;
        }
        if best.as_ref().is_none_or(|bst| top > bst.2) {
            best = Some((a, b, top, covered));
        }
    }
    r.meter.charge(Counter::PassWork, spent as u64)?;
    let Some((a, b, top, covered)) = best else {
        return Ok(None);
    };
    let before = cx.len() as u32;
    let mut e = r.build(cx, |cx| {
        let x = cx.c_extract(a, 0, top)?;
        let y = cx.c_extract(b, 0, top)?;
        cx.c_cmp(CmpOp::Eq, x, y)
    })?;
    for &leaf in &leaves {
        let gone = tests
            .iter()
            .zip(&covered)
            .any(|(t, &c)| c && t.leaf == leaf);
        if !gone {
            e = r.build(cx, |cx| cx.c_bin(BinOp::And, e, leaf))?;
        }
    }
    let atoms = super::stops_below(cx, n, e);
    finish(r, cx, PassKind::Compares, n, e, before, &atoms, Fin::FINAL).map(Some)
}

/// Bits `[lo, lo + len)` of `v` equal to `want`.
#[derive(Clone, Copy)]
struct SliceTest {
    v: u32,
    lo: u16,
    len: u16,
    want: u64,
}

/// The most slice tests a predicate is read as.
const MAX_SLICE_TESTS: usize = 16;

/// The most nodes reading a predicate as slice tests visits.
const MAX_STEPS: usize = 128;

/// `n`, a conjunction of equalities with constants, as tests of slices: the bits of `t` under
/// `m` equal to `want` pushed through the operations that move bits without combining them
/// (`|` where the other side is 0 there or a constant, `~`, `^` and `&` with a constant, slices,
/// extensions, concatenations and constant shifts). `None` where that is no conjunction.
fn slice_tests(cx: &Context, n: u32, out: &mut Vec<SliceTest>, steps: &mut usize) -> Option<()> {
    *steps += 1;
    if *steps > MAX_STEPS {
        return None;
    }
    let node = cx.node(n);
    match node.op {
        OpCode::And if node.width == 1 => {
            slice_tests(cx, node.a, out, steps)?;
            slice_tests(cx, node.b, out, steps)
        }
        OpCode::Eq => {
            let (t, c) = if cx.is_const(node.a) {
                (node.b, node.a)
            } else {
                (node.a, node.b)
            };
            let w = cx.wid(t);
            if w > 64 {
                return None;
            }
            let want = cx.const_val(c)?.to_u64()?;
            value_tests(cx, t, mask(w), want, out, steps)
        }
        _ => None,
    }
}

/// The bits of `t` under `m` equal to those of `want`, as slice tests.
fn value_tests(
    cx: &Context,
    t: u32,
    m: u64,
    want: u64,
    out: &mut Vec<SliceTest>,
    steps: &mut usize,
) -> Option<()> {
    *steps += 1;
    if *steps > MAX_STEPS {
        return None;
    }
    let want = want & m;
    if m == 0 {
        return Some(());
    }
    let node = cx.node(t);
    let w = node.width;
    if w > 64 {
        return None;
    }
    let konst = |i: u32| cx.const_val(i).and_then(|v| v.to_u64());
    // Bits a node keeps at 0 must be wanted 0.
    let zero = |z: u64| (want & z == 0).then_some(());
    let kb = match node.op {
        OpCode::Xor | OpCode::And | OpCode::LShr | OpCode::Shl => konst(node.b),
        _ => None,
    };
    match (node.op, kb) {
        (OpCode::Const, _) => (konst(t)? & m == want).then_some(()),
        (OpCode::Or, _) => {
            let mut leaves = Vec::with_capacity(4);
            let mut ones = 0u64;
            let mut stack = vec![t];
            while let Some(i) = stack.pop() {
                let n = cx.node(i);
                if n.op == OpCode::Or {
                    stack.push(n.a);
                    stack.push(n.b);
                } else if let Some(k) = konst(i) {
                    ones |= k;
                } else if leaves.len() < MAX_SLICE_TESTS {
                    leaves.push(i);
                } else {
                    return None;
                }
            }
            if want & ones != m & ones {
                return None;
            }
            let m = m & !ones;
            match (want & m, leaves.as_slice()) {
                (0, _) => {
                    for &l in &leaves {
                        value_tests(cx, l, m, 0, out, steps)?;
                    }
                    Some(())
                }
                (want, &[l]) => value_tests(cx, l, m, want, out, steps),
                _ => None,
            }
        }
        (OpCode::Not, _) => value_tests(cx, node.a, m, !want, out, steps),
        (OpCode::Xor, Some(k)) => value_tests(cx, node.a, m, want ^ k, out, steps),
        (OpCode::And, Some(k)) => {
            zero(m & !k)?;
            value_tests(cx, node.a, m & k, want, out, steps)
        }
        // (Masks are of 64 bits: a slice of a wider word is not read.)
        (OpCode::Extract, _) if cx.wid(node.a) <= 64 => {
            let s = node.b as u16;
            value_tests(cx, node.a, m << s, want << s, out, steps)
        }
        (OpCode::Zext, _) => {
            let iw = cx.wid(node.a);
            zero(m & !mask(iw))?;
            value_tests(cx, node.a, m & mask(iw), want, out, steps)
        }
        (OpCode::Concat, _) => {
            let lw = cx.wid(node.b);
            value_tests(cx, node.b, m & mask(lw), want, out, steps)?;
            if lw < 64 {
                value_tests(cx, node.a, m >> lw, want >> lw, out, steps)?;
            }
            Some(())
        }
        (OpCode::LShr, Some(k)) if k < u64::from(w) => {
            zero(m & !mask(w - k as u16))?;
            value_tests(
                cx,
                node.a,
                (m << k) & mask(w),
                (want << k) & mask(w),
                out,
                steps,
            )
        }
        (OpCode::Shl, Some(k)) if k < u64::from(w) => {
            zero(m & mask(k as u16))?;
            value_tests(cx, node.a, m >> k, want >> k, out, steps)
        }
        _ => {
            let mut rest = m;
            while rest != 0 {
                if out.len() == MAX_SLICE_TESTS {
                    return None;
                }
                let lo = rest.trailing_zeros() as u16;
                let len = (rest >> lo).trailing_ones() as u16;
                out.push(SliceTest {
                    v: t,
                    lo,
                    len,
                    want: (want >> lo) & mask(len),
                });
                rest &= !(mask(len) << lo);
            }
            Some(())
        }
    }
}

/// Which pair of tests [`bounded_borrow`] joins, and how.
enum Found {
    Borrow { i: usize, j: usize, s: u16 },
    Carry { i: usize, j: usize, c: u32 },
}

/// `t + zext(c)` (either order) with `c` one bit: `t` and `c`.
fn carried(cx: &Context, s: u32) -> Option<(u32, u32)> {
    let node = cx.node(s);
    if node.op != OpCode::Add {
        return None;
    }
    [(node.a, node.b), (node.b, node.a)]
        .into_iter()
        .find_map(|(t, z)| {
            let zn = cx.node(z);
            (zn.op == OpCode::Zext && cx.wid(zn.a) == 1).then_some((t, zn.a))
        })
}

/// A top slice of a difference all ones beside the same slice of its minuend zero, as the
/// borrow of the difference.
///
/// With the top `k` bits of `x` zero (`x < 2^b`, `b = W - k`) and `y = x - d` read as a sum
/// that cannot wrap and stays below `2^b`, `x - y` lies in `(-2^b, 2^b)`: its top `k` bits are
/// all ones exactly when it is negative, `x <u y`, which in turn puts `x` below `2^b`. So the
/// two tests together are `x <u y`. The tests are read from any conjunction of equalities
/// with constants (an `|` of values tested for zero is one), `x` from a slice of the value the
/// zero test reads, `y` as `x - d` (the passes after collect the sum).
///
/// The top limb's carry may also be left as the low `k` bits of `t + zext(c)`, `c` the carry
/// out of the limbs below, beside the zero test of the `k` bits `a` whose complement `t`'s low
/// bits are: with `a` zero those bits of `t` are all ones, so the sum's are zero exactly when
/// `c` is 1, and the two tests are `a == 0` and `c`. With `c` a comparison `p <u q` (`<=u`),
/// that is `concat(a, p) <u zext(q)` (`<=u`): a zero high limb on the right.
///
/// Exact at every width up to 64 bits.
pub(super) fn bounded_borrow(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    if node.width != 1 || !matches!(node.op, OpCode::Eq | OpCode::And) {
        return Ok(None);
    }
    let mut tests = Vec::new();
    if slice_tests(cx, n, &mut tests, &mut 0).is_none() || tests.len() < 2 {
        return Ok(None);
    }
    let mut rd = Reader { cx, work: 0 };
    let mut found = None;
    'search: for (i, top) in tests.iter().enumerate() {
        let wd = cx.wid(top.v);
        let k = top.len;
        for (j, low) in tests.iter().enumerate() {
            let end = low.lo + low.len;
            if j == i || low.want != 0 || low.len != k {
                continue;
            }
            if top.lo + k == wd && top.want == mask(k) && k < wd && end >= wd {
                let s = end - wd;
                let (Some(mut y), Some(d)) = (rd.slice_of(low.v, s, wd, wd), rd.value(top.v, wd))
                else {
                    break 'search;
                };
                y.add_scaled(&d, u64::MAX);
                let total: u128 =
                    u128::from(y.k) + y.terms.iter().map(|t| u128::from(t.2)).sum::<u128>();
                if y.exact() && total < 1u128 << (wd - k) {
                    found = Some(Found::Borrow { i, j, s });
                    break 'search;
                }
            }
            if top.lo == 0
                && top.want == 0
                && let Some((t, c)) = carried(cx, top.v)
            {
                let (Some(mut ones), Some(a)) =
                    (rd.slice_of(t, 0, k, k), rd.slice_of(low.v, low.lo, k, k))
                else {
                    break 'search;
                };
                ones.add_scaled(&a, 1);
                if ones.terms.is_empty() && ones.k == mask(k) {
                    found = Some(Found::Carry { i, j, c });
                    break 'search;
                }
            }
        }
    }
    r.meter.charge(Counter::PassWork, rd.work as u64)?;
    let Some(found) = found else {
        return Ok(None);
    };
    let before = cx.len() as u32;
    let (mut e, (i, j)) = match found {
        Found::Borrow { i, j, s } => {
            let (d, v) = (tests[i].v, tests[j].v);
            let wd = cx.wid(d);
            let e = r.build(cx, |cx| {
                let x = cx.c_extract(v, s, wd)?;
                let y = cx.c_bin(BinOp::Sub, x, d)?;
                cx.c_cmp(CmpOp::Ult, x, y)
            })?;
            (e, (i, j))
        }
        Found::Carry { i, j, c } => {
            let low = tests[j];
            let cn = cx.node(c);
            let e = r.build(cx, |cx| {
                let a = cx.c_extract(low.v, low.lo, low.len)?;
                match cn.op {
                    OpCode::Ult | OpCode::Ule => {
                        let op = if cn.op == OpCode::Ult {
                            CmpOp::Ult
                        } else {
                            CmpOp::Ule
                        };
                        let x = cx.c_concat(a, cn.a)?;
                        let y = cx.c_zext(cn.b, cx.wid(x))?;
                        cx.c_cmp(op, x, y)
                    }
                    _ => {
                        let z = cx.mk_const_u64(low.len, 0)?;
                        let eq = cx.c_cmp(CmpOp::Eq, a, z)?;
                        cx.c_bin(BinOp::And, eq, c)
                    }
                }
            })?;
            (e, (i, j))
        }
    };
    for (t, test) in tests.iter().enumerate() {
        if t == i || t == j {
            continue;
        }
        let test = *test;
        e = r.build(cx, |cx| {
            let x = cx.c_extract(test.v, test.lo, test.len)?;
            let k = cx.mk_const_u64(test.len, test.want)?;
            let eq = cx.c_cmp(CmpOp::Eq, x, k)?;
            cx.c_bin(BinOp::And, e, eq)
        })?;
    }
    let atoms = super::stops_below(cx, n, e);
    finish(r, cx, PassKind::Compares, n, e, before, &atoms, Fin::FINAL).map(Some)
}

#[cfg(test)]
mod tests {
    use crate::{BitVec, Context, FnEnv, ParseOptions, SymbolKey, Width};

    fn size(cx: &mut Context, e: crate::Expr) -> u32 {
        match cx.dag_size(&[e], 1 << 12).unwrap() {
            crate::expr::Bounded::Exact(n) | crate::expr::Bounded::AtLeast(n) => n,
        }
    }

    /// Values of `a`: boundaries (0, all ones, sign bits, values that carry across nibbles
    /// when 4 is added) and seeded pseudo-random ones.
    fn values() -> Vec<u64> {
        let mut v = vec![
            0,
            1,
            3,
            4,
            0xb,
            0xc,
            0xf,
            0xfc,
            0xffc,
            u64::MAX,
            u64::MAX - 3,
        ];
        v.extend([1u64 << 63, (1 << 63) - 4, 0x0fff_ffff_ffff_fffc, 1 << 60]);
        let mut s = 0x2545_f491_4f6c_dd1du64;
        for _ in 0..64 {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            v.push(s);
            v.push(s | 0xfff);
        }
        v
    }

    /// Evaluates `es` with `a` and `b` bound to the symbols named.
    fn eval(cx: &mut Context, es: &[crate::Expr], names: [&str; 2], a: u64, b: u64) -> Vec<BitVec> {
        let env = FnEnv(|k: &SymbolKey, w| {
            let SymbolKey::Str(s) = k else { return None };
            let x = if &**s == names[0] {
                a
            } else if &**s == names[1] {
                b
            } else {
                a ^ b
            };
            Some(BitVec::wrapping_from_u64(w, x))
        });
        cx.eval(es, &env).unwrap()
    }

    /// The 16-nibble equality test of `x102 + 4 == x87` (ZF of a lowered `cmp`), every nibble
    /// tested in its own form, with the conjuncts for `skip`'s bits left out.
    fn nibbles(skip: Option<usize>) -> String {
        let parts = [
            "(~extract<8, 4>(%0) + extract<8, 4>(x87) == -1)",
            "(extract<48, 4>(extract<4, 52>(%0) - extract<4, 52>(x87)) == 0)",
            "(-5 - trunc<4>(x102) + trunc<4>(x87) == -1)",
            "(trunc<32>(%2) <=u 0xfffffff)",
            "(zext<52>(%1) * -16 + trunc<52>(x102) + 4 <=u 0xffffffffffff)",
            "(trunc<36>(%2) <=u 0xffffffff)",
            "(trunc<20>(%2) <=u 65535)",
            "(trunc<8>(%2) <=u 15)",
            "(trunc<40>(%2) <=u 0xfffffffff)",
            "(trunc<28>(%2) <=u 0xffffff)",
            "(trunc<16>(%2) <=u 4095)",
            "(trunc<24>(%2) <=u 0xfffff)",
            "(%2 <=u 0xffffffffff)",
            "(~extract<56, 4>(%0) + zext<4>(extract<56, 1>(%3)) + extract<56, 4>(x87) == -1)",
            "(~extract<60, 4>(%0) + zext<4>(extract<60, 1>(%3)) + extract<60, 4>(x87) == -1)",
        ];
        let body: Vec<&str> = parts
            .iter()
            .enumerate()
            .filter(|&(i, _)| Some(i) != skip)
            .map(|(_, p)| *p)
            .collect();
        format!(
            "let %0 = x102:64 + 4; let %1 = extract<4, 48>(x87:64); \
             let %2 = %1 * -16 + trunc<48>(x102) + 4; let %3 = %0 ^ %0 - x87 ^ x87; {}",
            body.join(" & ")
        )
    }

    #[test]
    fn nibble_zero_tests_of_a_difference_are_one_equality() {
        let engine = crate::engine::Engine::standard();
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let e = cx.parse(&nibbles(None), &o).unwrap();
        let s = engine.simplify(&mut cx, e).unwrap().expr;
        assert!(size(&mut cx, s) <= 5, "got `{}`", cx.display(s));
        let want = cx.parse("x102:64 + 4 == x87:64", &o).unwrap();
        for a in values() {
            let equal = a.wrapping_add(4);
            // Equal, one bit off at every position, a borrow rippling in, and unrelated.
            let mut bs = vec![equal, equal.wrapping_sub(1), equal.wrapping_add(16), !a];
            bs.extend((0..64).map(|i| equal ^ (1u64 << i)));
            for b in bs {
                let got = eval(&mut cx, &[e, s, want], ["x102", "x87"], a, b);
                assert_eq!(got[0], got[1], "input vs result at {a:#x}, {b:#x}");
                assert_eq!(got[1], got[2], "result vs equality at {a:#x}, {b:#x}");
            }
        }
    }

    #[test]
    fn a_missing_nibble_test_keeps_its_nibble_free() {
        // Near miss: without the test of bits 8..12 the tests above it do not chain from bit
        // 0, so the conjunction is not the equality: it holds where only that nibble differs.
        let engine = crate::engine::Engine::standard();
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let e = cx.parse(&nibbles(Some(0)), &o).unwrap();
        let s = engine.simplify(&mut cx, e).unwrap().expr;
        for a in values() {
            let equal = a.wrapping_add(4);
            let mut bs = vec![
                equal,
                equal.wrapping_sub(0x100),
                equal ^ 0xf00,
                equal ^ 0x1000,
                !a,
            ];
            bs.extend((0..64).map(|i| equal ^ (1u64 << i)));
            for b in bs {
                let got = eval(&mut cx, &[e, s], ["x102", "x87"], a, b);
                assert_eq!(got[0], got[1], "input vs result at {a:#x}, {b:#x}");
            }
            // `x87` below `x102 + 4` by 0x100 without a borrow out of bits 8..12: the
            // difference is 0x100, which only the left out test would see.
            if (equal >> 8) & 0xf != 0 {
                let got = eval(&mut cx, &[s], ["x102", "x87"], a, equal - 0x100);
                assert!(got[0].to_u64() == Some(1), "bits 8..12 must stay untested");
            }
        }
    }

    #[test]
    fn top_nibble_carry_of_a_lowered_compare_is_the_borrow() {
        let engine = crate::engine::Engine::standard();
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        // `(x117 + 4) & -4 <u ((x0 & 0x1ff) + 16) & -4` lowered nibble by nibble, its top
        // nibble's carry written as the top nibble of an `|`.
        let src = "let %0 = x117:64 + 4; \
            %0 | 0xfffffffffffffff | ~(%0 >>u 60) + zext<64>(zext<49>(~extract<12, 48>(%0)) \
            + zext<49>(zext<5>(~extract<8, 4>(%0)) \
            + zext<5>(extract<4, 2>(zext<64>(extract<4, 5>(x0:64)) + 1)) \
            + zext<5>(zext<5>(~extract<4, 4>(%0)) + zext<5>(extract<4, 4>(x0) + 1) \
            + zext<5>((extract<2, 3>(%0) - extract<2, 3>(x0) <s 0) \
            ^ extract<4, 1>(%0 ^ x0)) <=s -1) \
            <=s -1) <s 0) << 60 == 0xfffffffffffffff";
        let e = cx.parse(src, &o).unwrap();
        let s = engine.simplify(&mut cx, e).unwrap().expr;
        assert!(size(&mut cx, s) <= 10, "got `{}`", cx.display(s));
        let want = cx
            .parse("(x117:64 + 4) & -4 <u ((x0:64 & 0x1ff) + 16) & -4", &o)
            .unwrap();
        let vals = values();
        for &a in &vals {
            // Around the comparison's edge: equal after masking, one below, one above.
            let mut bs: Vec<u64> = vals.iter().copied().step_by(9).collect();
            for d in [0u64, 1, 2, 3, 4, 5, 8, 12, 16, 20] {
                bs.push(a.wrapping_add(d).wrapping_sub(12) & 0x1ff);
            }
            for b in bs {
                let got = eval(&mut cx, &[e, s, want], ["x117", "x0"], a, b);
                assert_eq!(got[0], got[1], "input vs result at {a:#x}, {b:#x}");
                assert_eq!(got[1], got[2], "result vs comparison at {a:#x}, {b:#x}");
            }
        }
    }

    #[test]
    fn top_slice_of_a_bounded_difference_is_its_borrow() {
        let engine = crate::engine::Engine::standard();
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        // The top nibble of `a` zero and that of `a - (zext(b) + 3)` all ones: `a` below
        // `zext(b) + 3`.
        let e = cx
            .parse(
                "extract<60, 4>(a:64) | ~extract<60, 4>(a - zext<64>(b:64 & 255) - 3) == 0",
                &o,
            )
            .unwrap();
        let s = engine.simplify(&mut cx, e).unwrap().expr;
        assert!(
            size(&mut cx, s) < size(&mut cx, e),
            "got `{}`",
            cx.display(s)
        );
        // Near miss: the subtrahend may reach the top nibble, so the slice is no borrow.
        let near = cx
            .parse("extract<60, 4>(a:64) | ~extract<60, 4>(a - b:64) == 0", &o)
            .unwrap();
        let t = engine.simplify(&mut cx, near).unwrap().expr;
        let vals = values();
        for &a in &vals {
            let mut bs: Vec<u64> = vals.iter().copied().step_by(7).collect();
            bs.extend([
                a.wrapping_sub(3),
                a.wrapping_sub(2),
                a.wrapping_sub(4),
                a & 255,
            ]);
            bs.extend([a.wrapping_add(1u64 << 60), a.wrapping_sub(1u64 << 60)]);
            for b in bs {
                let got = eval(&mut cx, &[e, s, near, t], ["a", "b"], a, b);
                assert_eq!(got[0], got[1], "input vs result at {a:#x}, {b:#x}");
                assert_eq!(
                    got[2], got[3],
                    "near miss input vs result at {a:#x}, {b:#x}"
                );
            }
        }
    }
}
