//! Exact preimage and UNSAT solver for sums of small bit tables (bit-affine sums).
//!
//! A common hash or opaque-predicate construction selects 64-bit constants from 1–4 bits of an
//! input word `v` (via `select` / `cmov` / masks / shifts) and adds them together:
//!
//! `S(v) = C + Σ_i bit_i(v) · W_i (mod 2^W)`
//!
//! A guard testing `S(v) == K` (or `(S(v) ^ K) | aux == 0`, byte-swapped, negated, multiplied by
//! an odd constant, etc.) resists bit-blasting and SAT, yet its exact preimages in `v` can be
//! found directly:
//!
//! 1. **Per-bit dependency tracing:** traces each output bit through bitwise ops, constant
//!    shifts/rotates, extracts, concats, `bswap`/`bitrev`, constant `pdep`/`pext`, `eq`/`ne`,
//!    and `select` (up to [`MAX_BIT_DEPS`] source bits per output bit).
//! 2. **Semantic additivity verification:** flattens `Add`/`Sub`/`Neg`/`Mul(const)` trees into
//!    terms reading at most [`MAX_TERM_BITS`] bits of a single cut node `v`, evaluates each term
//!    at all `<= 16` assignments of its support, and verifies exact additivity mod `2^W`.
//! 3. **Exact preimage search:** checks 2-adic trailing zeros, strips unread zero-weight bits
//!    (allowing immediate UNSAT proof regardless of unread width), then solves via 2-way
//!    meet-in-the-middle (`<= 32` active bits) or 4-way Schroeppel-Shamir (`33..=64` active bits,
//!    with optional caching in [`AffineBitsCache`]).
//! 4. **Causal 2-adic input inversion & replay:** inverts causal layers (`Add`/`Sub`/`Neg`/`Xor`/
//!    `Not`/`Mul(odd)` over a symbol or bitwise-XOR-constant slice) back to a symbol's low bits,
//!    filters by global declared known bits, and replays the full guard predicate at every
//!    candidate preimage. Every decision is exact.

use crate::engine::Deadline;
use crate::error::Error;
use crate::expr::{Context, Expr, OpCode};
use crate::hash::{IdMap, IdSet};
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, SymbolKey, Width};

/// Maximum bits of the cut input that a single additive term may read.
pub(crate) const MAX_TERM_BITS: usize = 4;
/// Maximum input bits one bit of a value may read before becoming its own cut.
const MAX_BIT_DEPS: usize = 8;
/// Maximum additive terms flattened from one sum tree.
const MAX_TERMS: usize = 1024;
/// Maximum DAG nodes inspected when searching for bit-table guards.
const MAX_NODES: usize = 1 << 16;
/// Maximum preimages returned before treating a guard as too dense.
pub(crate) const MAX_PREIMAGES: usize = 64;
/// Maximum cached wide-sum preimage entries in [`AffineBitsCache`].
const MAX_CACHE_ENTRIES: usize = 256;
/// Maximum explicit equality disjuncts emitted when rewriting an interior guard.
const MAX_REWRITE_VALUES: usize = 8;

/// Tags per bucket in the 4-way Schroeppel-Shamir hash table.
const WIDE_BUCKET: usize = 8;
/// Block size for pairing sums in 4-way Schroeppel-Shamir.
const WIDE_BLOCK: usize = 256;

/// One source bit `(node_id, bit_index)`.
type Bit = (u32, u8);
/// Dependencies of one output bit (capped at [`MAX_BIT_DEPS`]).
type Deps = Vec<Bit>;

#[inline]
fn mask_u64(w: u16) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

#[inline]
fn signed_u64(v: u64, w: u16) -> i64 {
    let shift = 64 - u32::from(w);
    ((v << shift) as i64) >> shift
}

/// Modular inverse of an odd `a` mod `2^w` (`1 <= w <= 64`) via Newton iteration.
#[inline]
fn mod_inv_odd_u64(a: u64, w: u16) -> u64 {
    let mut x = a;
    for _ in 0..5 {
        x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
    }
    x & mask_u64(w)
}

/// An additive tree represented as an exact affine map of one cut node's bits:
/// `constant + Σ bit_i(input) · weights[i] (mod 2^bits)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AffineSum {
    pub(crate) input: u32,
    pub(crate) bits: u16,
    pub(crate) constant: u64,
    pub(crate) weights: Vec<u64>,
}

impl AffineSum {
    #[cfg(test)]
    pub(crate) fn eval(&self, v: u64) -> u64 {
        let mut s = self.constant;
        for (i, &w) in self.weights.iter().enumerate() {
            if (v >> i) & 1 != 0 {
                s = s.wrapping_add(w);
            }
        }
        s & mask_u64(self.bits)
    }
}

/// Exact characterization of a 1-bit bit-table hash guard over one symbol's low bits
/// (returned by [`crate::prove::solve_bit_table_guard`]).
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct GuardPreimages {
    /// The underlying symbol whose low `bits` bits determine the guard.
    pub symbol: SymbolKey,
    /// Number of low bits of `symbol` read by the guard (`1..=64`).
    pub bits: u16,
    /// Exact sorted values (of width `bits`) at which the guard evaluates to `!elsewhere`.
    /// Empty means the guard is identically equal to `elsewhere`.
    pub values: Vec<BitVec>,
    /// Constant value of the guard at every assignment not in `values`.
    pub elsewhere: bool,
}

type WideCacheKey = (Vec<u64>, u64, u16, u64);

/// Bounded memoization cache for wide (`> 32`-bit) bit-affine sum preimage queries.
#[derive(Clone, Debug, Default)]
pub struct AffineBitsCache {
    memo: std::collections::BTreeMap<WideCacheKey, Option<Vec<u64>>>,
}

impl AffineBitsCache {
    /// Creates an empty cache.
    pub fn new() -> Self {
        Self::default()
    }

    /// Clears all cached entries.
    pub fn clear(&mut self) {
        self.memo.clear();
    }

    /// Number of cached wide-sum entries.
    pub fn len(&self) -> usize {
        self.memo.len()
    }

    /// Whether the cache has no entries.
    pub fn is_empty(&self) -> bool {
        self.memo.is_empty()
    }
}

/// Exact preimages `v` (`0 <= v < 2^{weights.len()}`) satisfying `sum(v) == k (mod 2^bits)`,
/// sorted, or `None` if there are more than [`MAX_PREIMAGES`] solutions, active bits exceed
/// `max_bits`, or `deadline` expires.
pub(crate) fn preimages(
    sum: &AffineSum,
    k: u64,
    max_bits: u8,
    cache: Option<&mut AffineBitsCache>,
    deadline: Option<Deadline<'_>>,
) -> Option<Vec<u64>> {
    let m = mask_u64(sum.bits);
    let n = sum.weights.len();
    if n > 64 {
        return None;
    }
    let want = k.wrapping_sub(sum.constant) & m;

    // Pre-check 1: 2-adic trailing zeros. If every weight is divisible by 2^tz, then
    // `want` must also be divisible by 2^tz; otherwise UNSAT immediately.
    let mut active_pos: Vec<u8> = Vec::with_capacity(n);
    let mut active_w: Vec<u64> = Vec::with_capacity(n);
    let mut unread_pos: Vec<u8> = Vec::new();
    let mut min_tz = u32::from(sum.bits);
    for (i, &w) in sum.weights.iter().enumerate() {
        let wm = w & m;
        if wm == 0 {
            unread_pos.push(i as u8);
        } else {
            active_pos.push(i as u8);
            active_w.push(wm);
            min_tz = min_tz.min(wm.trailing_zeros());
        }
    }
    if active_w.is_empty() {
        if want != 0 {
            return Some(Vec::new());
        }
        // Every assignment satisfies the sum.
        let count = 1usize.checked_shl(n as u32)?;
        if count > MAX_PREIMAGES {
            return None;
        }
        return Some((0..count as u64).collect());
    }
    if min_tz > 0 && (want & mask_u64(min_tz as u16)) != 0 {
        return Some(Vec::new());
    }

    let n_active = active_w.len();
    if n_active > usize::from(max_bits.min(64)) {
        return None;
    }

    let active_sols = if n_active <= 32 {
        preimages_mitm(&active_w, sum.bits, want, deadline)?
    } else {
        let key: WideCacheKey = (active_w.clone(), 0, sum.bits, want);
        if let Some(c) = cache.as_deref()
            && let Some(hit) = c.memo.get(&key)
        {
            hit.clone()?
        } else {
            let res = preimages_wide_raw(&active_w, sum.bits, want, deadline);
            if let Some(c) = cache {
                if c.memo.len() >= MAX_CACHE_ENTRIES {
                    c.memo.clear();
                }
                c.memo.insert(key, res.clone());
            }
            res?
        }
    };

    if active_sols.is_empty() {
        // UNSAT regardless of how many unread zero-weight bits exist!
        return Some(Vec::new());
    }
    let unread_mult = 1usize.checked_shl(unread_pos.len() as u32)?;
    if active_sols.len().checked_mul(unread_mult)? > MAX_PREIMAGES {
        return None;
    }

    let mut out = Vec::with_capacity(active_sols.len() * unread_mult);
    for compact in active_sols {
        let mut base = 0u64;
        for (j, &pos) in active_pos.iter().enumerate() {
            if (compact >> j) & 1 != 0 {
                base |= 1u64 << pos;
            }
        }
        for u_mask in 0..unread_mult {
            let mut full = base;
            for (j, &pos) in unread_pos.iter().enumerate() {
                if (u_mask >> j) & 1 != 0 {
                    full |= 1u64 << pos;
                }
            }
            out.push(full);
        }
    }
    out.sort_unstable();
    Some(out)
}

/// Exact 2-way meet-in-the-middle for `n <= 32` active weights.
fn preimages_mitm(
    weights: &[u64],
    bits: u16,
    want: u64,
    deadline: Option<Deadline<'_>>,
) -> Option<Vec<u64>> {
    let m = mask_u64(bits);
    let n = weights.len();
    let h = n / 2;

    let mut low: Vec<(u64, u32)> = Vec::with_capacity(1usize << h);
    low.push((0, 0));
    for (i, &w) in weights[..h].iter().enumerate() {
        let bit = 1u32 << i;
        let len = low.len();
        for j in 0..len {
            let (s, v) = low[j];
            low.push((s.wrapping_add(w) & m, v | bit));
        }
    }
    low.sort_unstable_by_key(|&(s, _)| s);

    let hi_len = n - h;
    let mut hi: Vec<(u64, u32)> = Vec::with_capacity(1usize << hi_len);
    hi.push((0, 0));
    for (i, &w) in weights[h..].iter().enumerate() {
        let bit = 1u32 << i;
        let len = hi.len();
        for j in 0..len {
            let (s, v) = hi[j];
            hi.push((s.wrapping_add(w) & m, v | bit));
        }
    }

    let mut out = Vec::new();
    for (idx, &(s, hv)) in hi.iter().enumerate() {
        if (idx & 4095) == 0
            && let Some(d) = deadline
            && d.clock.now_ticks() >= d.at
        {
            return None;
        }
        let need = want.wrapping_sub(s) & m;
        let start = low.partition_point(|&(ls, _)| ls < need);
        let mut pos = start;
        while pos < low.len() && low[pos].0 == need {
            let full = u64::from(low[pos].1) | (u64::from(hv) << h);
            out.push(full);
            if out.len() > MAX_PREIMAGES {
                return None;
            }
            pos += 1;
        }
    }
    out.sort_unstable();
    Some(out)
}

struct WidePart {
    start: Vec<u32>,
    sums: Vec<u64>,
    index: Vec<u32>,
}

impl WidePart {
    fn new(weights: &[u64], m: u64, gm: u64) -> Self {
        let mut list = Vec::with_capacity(1usize << weights.len());
        list.push(0u64);
        for &w in weights {
            let len = list.len();
            for t in 0..len {
                list.push(list[t].wrapping_add(w) & m);
            }
        }
        let mut start = vec![0u32; (gm as usize) + 2];
        for &s in &list {
            start[(s & gm) as usize + 1] += 1;
        }
        for i in 1..start.len() {
            start[i] += start[i - 1];
        }
        let mut next = start.clone();
        let mut sums = vec![0u64; list.len() + 3];
        let mut index = vec![0u32; list.len()];
        for (i, &s) in list.iter().enumerate() {
            let b = (s & gm) as usize;
            let dst = next[b] as usize;
            sums[dst] = s;
            index[dst] = i as u32;
            next[b] += 1;
        }
        Self { start, sums, index }
    }

    fn sums(&self) -> &[u64] {
        &self.sums[..self.index.len()]
    }

    fn pair_sums(
        &self,
        others: &[u64],
        low: u64,
        (m, gm): (u64, u64),
        buf: &mut [u64],
        spare: usize,
    ) -> Option<usize> {
        let mut n = 0usize;
        let mut extra = 0usize;
        for &b in others {
            let r = (low.wrapping_sub(b) & gm) as usize;
            let lo = self.start[r] as usize;
            let hi = self.start[r + 1] as usize;
            let d = hi - lo;
            buf[n] = self.sums[lo].wrapping_add(b) & m;
            buf[n + 1] = self.sums[lo + 1].wrapping_add(b) & m;
            buf[n + 2] = self.sums[lo + 2].wrapping_add(b) & m;
            n += d.min(3);
            if d > 3 {
                extra += d - 3;
                if extra > spare {
                    return None;
                }
                for &a in &self.sums[lo + 3..hi] {
                    buf[n] = a.wrapping_add(b) & m;
                    n += 1;
                }
            }
        }
        Some(n)
    }

    fn pairs_at(
        &self,
        other: &WidePart,
        low: u64,
        (m, gm): (u64, u64),
        sum: u64,
    ) -> Vec<(u32, u32)> {
        let mut out = Vec::new();
        for (j, &b) in other.sums().iter().enumerate() {
            let r = (low.wrapping_sub(b) & gm) as usize;
            for i in self.start[r] as usize..self.start[r + 1] as usize {
                if self.sums[i].wrapping_add(b) & m == sum {
                    out.push((self.index[i], other.index[j]));
                }
            }
        }
        out
    }
}

/// Exact deterministic 4-way Schroeppel-Shamir preimage solver for `33..=64` active bits,
/// polling `deadline` on every low-bit guess `c`.
fn preimages_wide_raw(
    weights: &[u64],
    bits: u16,
    want: u64,
    deadline: Option<Deadline<'_>>,
) -> Option<Vec<u64>> {
    let m = mask_u64(bits);
    let n = weights.len();
    if !(4..=64).contains(&n) {
        return None;
    }
    let cuts = [0, n / 4, n / 2, n / 2 + (n - n / 2) / 2, n];
    let g = ((cuts[2] - cuts[1]) as u16).min(bits);
    let gm = mask_u64(g);
    let parts = [
        WidePart::new(&weights[cuts[0]..cuts[1]], m, gm),
        WidePart::new(&weights[cuts[1]..cuts[2]], m, gm),
        WidePart::new(&weights[cuts[2]..cuts[3]], m, gm),
        WidePart::new(&weights[cuts[3]..cuts[4]], m, gm),
    ];
    let guesses = gm + 1;
    let shifts = [cuts[1] as u32, cuts[2] as u32, cuts[3] as u32];
    let slots = (2 * parts[0].index.len().max(parts[1].index.len()))
        .next_power_of_two()
        .max(2 * WIDE_BUCKET);
    let buckets = slots / WIDE_BUCKET;
    let bm = buckets - 1;
    let tag_shift = u32::from(g) + buckets.trailing_zeros();
    let tag = |s: u64| s.checked_shr(tag_shift).unwrap_or(0) as u32;

    let mut tags = vec![[0u32; WIDE_BUCKET]; buckets];
    let mut count = vec![0u8; buckets];
    let mut buf = vec![0u64; 3 * WIDE_BLOCK + slots + 3];
    let mut matched: Vec<u64> = Vec::new();
    let mut found: Vec<u64> = Vec::new();
    let (p0, p1, p2, p3) = (&parts[0], &parts[1], &parts[2], &parts[3]);

    for c in 0..guesses {
        if let Some(d) = deadline
            && d.clock.now_ticks() >= d.at
        {
            return None;
        }
        count.fill(0);
        let mut kept = 0usize;
        for block in p1.sums().chunks(WIDE_BLOCK) {
            let made = p0.pair_sums(block, c, (m, gm), &mut buf, slots)?;
            if kept + made >= slots {
                return None;
            }
            kept += made;
            for &s in &buf[..made] {
                let mut at = (s >> g) as usize & bm;
                while usize::from(count[at]) == WIDE_BUCKET {
                    at = (at + 1) & bm;
                }
                tags[at][usize::from(count[at])] = tag(s);
                count[at] += 1;
            }
        }
        let c2 = want.wrapping_sub(c) & gm;
        for block in p3.sums().chunks(WIDE_BLOCK) {
            let made = p2.pair_sums(block, c2, (m, gm), &mut buf, slots)?;
            for &s in &buf[..made] {
                let need = want.wrapping_sub(s) & m;
                let t = tag(need);
                let mut at = (need >> g) as usize & bm;
                loop {
                    let held = usize::from(count[at]);
                    let mut hit = 0u32;
                    for (j, &kept_tag) in tags[at].iter().enumerate() {
                        hit |= u32::from(kept_tag == t) << j;
                    }
                    if hit & ((1u32 << held) - 1) != 0 {
                        matched.push(need);
                    }
                    if held < WIDE_BUCKET {
                        break;
                    }
                    at = (at + 1) & bm;
                }
            }
        }
        if matched.is_empty() {
            continue;
        }
        matched.sort_unstable();
        matched.dedup();
        for need in matched.drain(..) {
            let first = p0.pairs_at(p1, c, (m, gm), need);
            if first.is_empty() {
                continue;
            }
            let last = p2.pairs_at(p3, c2, (m, gm), want.wrapping_sub(need) & m);
            for &(i0, i1) in &first {
                for &(i2, i3) in &last {
                    found.push(
                        u64::from(i0)
                            | (u64::from(i1) << shifts[0])
                            | (u64::from(i2) << shifts[1])
                            | (u64::from(i3) << shifts[2]),
                    );
                    if found.len() > MAX_PREIMAGES {
                        return None;
                    }
                }
            }
        }
    }
    found.sort_unstable();
    Some(found)
}

/// Evaluates `root` with `cut_node` overridden to `cut_val`, failing (`None`) if any unbound
/// symbol or unsupported (`> 64`-bit, FP, array, extension) node is reached outside `cut_node`.
fn eval_with_cut(cx: &Context, root: u32, cut_node: u32, cut_val: u64) -> Option<u64> {
    let mut order = Vec::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![(root, false)];
    while let Some((id, ready)) = stack.pop() {
        if ready {
            order.push(id);
            continue;
        }
        if seen.contains_key(&id) {
            continue;
        }
        if seen.len() >= MAX_NODES {
            return None;
        }
        seen.insert(id, ());
        stack.push((id, true));
        if id == cut_node {
            continue;
        }
        let n = cx.node(id);
        if n.width == 0 || n.width > 64 {
            return None;
        }
        let mut kids = [0u32; 3];
        let mut klen = 0usize;
        for c in n.children() {
            if klen < 3 {
                kids[klen] = c;
                klen += 1;
            }
        }
        for &c in kids[..klen].iter().rev() {
            if !seen.contains_key(&c) {
                stack.push((c, false));
            }
        }
    }
    let mut vals: IdMap<u32, u64> = IdMap::default();
    for id in order {
        let n = cx.node(id);
        let w = n.width;
        if w == 0 || w > 64 {
            return None;
        }
        let m = mask_u64(w);
        if id == cut_node {
            vals.insert(id, cut_val & m);
            continue;
        }
        let v = match n.op {
            OpCode::Const => cx.const_val(id)?.to_u64()?,
            OpCode::Sym => return None,
            OpCode::Zext => *vals.get(&n.a)?,
            OpCode::Sext => signed_u64(*vals.get(&n.a)?, cx.wid(n.a)) as u64,
            OpCode::Extract => {
                if cx.wid(n.a) > 64 || n.b >= 64 {
                    return None;
                }
                *vals.get(&n.a)? >> n.b
            }
            OpCode::Concat => {
                let lw = cx.wid(n.b);
                if lw >= 64 {
                    return None;
                }
                (*vals.get(&n.a)? << lw) | *vals.get(&n.b)?
            }
            OpCode::Select => {
                if (*vals.get(&n.a)? & 1) != 0 {
                    *vals.get(&n.b)?
                } else {
                    *vals.get(&n.c)?
                }
            }
            other => {
                if let Some(op) = other.as_un() {
                    let a = *vals.get(&n.a)?;
                    match op {
                        UnOp::Not => !a,
                        UnOp::Neg => a.wrapping_neg(),
                        UnOp::Popcnt => u64::from(a.count_ones()),
                        UnOp::Clz => u64::from(a.leading_zeros() - (64 - u32::from(w))),
                        UnOp::Ctz => u64::from(a.trailing_zeros().min(u32::from(w))),
                        UnOp::Bswap => a.swap_bytes() >> (64 - w),
                        UnOp::BitRev => a.reverse_bits() >> (64 - w),
                    }
                } else if let Some(op) = other.as_bin() {
                    let a = *vals.get(&n.a)?;
                    let b = *vals.get(&n.b)?;
                    eval_bin(op, a, b, w)
                } else {
                    let op = other.as_cmp()?;
                    let cw = cx.wid(n.a);
                    if cw == 0 || cw > 64 {
                        return None;
                    }
                    let a = *vals.get(&n.a)?;
                    let b = *vals.get(&n.b)?;
                    u64::from(match op {
                        CmpOp::Eq => a == b,
                        CmpOp::Ne => a != b,
                        CmpOp::Ult => a < b,
                        CmpOp::Ule => a <= b,
                        CmpOp::Slt => signed_u64(a, cw) < signed_u64(b, cw),
                        CmpOp::Sle => signed_u64(a, cw) <= signed_u64(b, cw),
                    })
                }
            }
        };
        vals.insert(id, v & m);
    }
    vals.get(&root).copied()
}

fn eval_bin(op: BinOp, a: u64, b: u64, w: u16) -> u64 {
    match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::UMulHi => ((u128::from(a) * u128::from(b)) >> w) as u64,
        BinOp::SMulHi => {
            ((i128::from(signed_u64(a, w)) * i128::from(signed_u64(b, w))) >> w) as u64
        }
        BinOp::UDiv => a.checked_div(b).unwrap_or(u64::MAX),
        BinOp::URem => a.checked_rem(b).unwrap_or(a),
        BinOp::SDiv => {
            if b == 0 {
                if signed_u64(a, w) < 0 { 1 } else { u64::MAX }
            } else {
                signed_u64(a, w).wrapping_div(signed_u64(b, w)) as u64
            }
        }
        BinOp::SRem => {
            if b == 0 {
                a
            } else {
                signed_u64(a, w).wrapping_rem(signed_u64(b, w)) as u64
            }
        }
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => {
            if b >= u64::from(w) {
                0
            } else {
                a << b
            }
        }
        BinOp::LShr => {
            if b >= u64::from(w) {
                0
            } else {
                a >> b
            }
        }
        BinOp::AShr => (signed_u64(a, w) >> b.min(u64::from(w - 1))) as u64,
        BinOp::RotL | BinOp::RotR => {
            let n = b % u64::from(w);
            if n == 0 {
                a
            } else if op == BinOp::RotL {
                (a << n) | (a >> (u64::from(w) - n))
            } else {
                (a >> n) | (a << (u64::from(w) - n))
            }
        }
        BinOp::Pdep | BinOp::Pext => {
            let mut m = b;
            let mut out = 0u64;
            let mut bit = 0u32;
            while m != 0 {
                let low = m.isolate_lowest_one();
                if op == BinOp::Pdep {
                    if (a >> bit) & 1 != 0 {
                        out |= low;
                    }
                } else if a & low != 0 {
                    out |= 1u64 << bit;
                }
                bit += 1;
                m &= m - 1;
            }
            out
        }
    }
}

/// Whether `op` is traced bit-by-bit in [`Analysis`].
fn is_bitwise_traced(op: OpCode) -> bool {
    matches!(
        op,
        OpCode::Not
            | OpCode::Bswap
            | OpCode::BitRev
            | OpCode::And
            | OpCode::Or
            | OpCode::Xor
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
            | OpCode::Eq
            | OpCode::Ne
            | OpCode::Select
    )
}

#[derive(Default)]
struct Analysis {
    memo: IdMap<u32, Option<Vec<Deps>>>,
}

impl Analysis {
    fn support(&mut self, cx: &Context, id: u32) -> Option<Vec<Bit>> {
        let deps = self.deps(cx, id)?;
        let mut all: Vec<Bit> = deps.iter().flatten().copied().collect();
        all.sort_unstable();
        all.dedup();
        (all.len() <= MAX_BIT_DEPS).then_some(all)
    }

    fn deps(&mut self, cx: &Context, root: u32) -> Option<Vec<Deps>> {
        if let Some(d) = self.memo.get(&root) {
            return d.clone();
        }
        let mut stack = vec![(root, false)];
        while let Some((n, ready)) = stack.pop() {
            if self.memo.contains_key(&n) {
                continue;
            }
            if !ready {
                stack.push((n, true));
                let node = cx.node(n);
                if is_bitwise_traced(node.op) {
                    for c in node.children() {
                        if !self.memo.contains_key(&c) {
                            stack.push((c, false));
                        }
                    }
                }
                continue;
            }
            let d = self.node_deps(cx, n);
            self.memo.insert(n, d);
        }
        self.memo.get(&root).cloned().flatten()
    }

    fn node_deps(&self, cx: &Context, id: u32) -> Option<Vec<Deps>> {
        let node = cx.node(id);
        let w = node.width;
        if w == 0 || w > 64 {
            return None;
        }
        let wu = usize::from(w);
        let as_input =
            || -> Option<Vec<Deps>> { Some((0..wu).map(|i| vec![(id, i as u8)]).collect()) };
        if node.op == OpCode::Const {
            return Some(vec![Deps::new(); wu]);
        }
        if node.op == OpCode::Sym || !is_bitwise_traced(node.op) {
            return as_input();
        }
        let get_arg = |c: u32| -> Option<&Vec<Deps>> { self.memo.get(&c).and_then(|d| d.as_ref()) };
        let union = |sets: &[&Deps]| -> Option<Deps> {
            let mut out = Deps::new();
            for s in sets {
                for &b in s.iter() {
                    if !out.contains(&b) {
                        out.push(b);
                    }
                }
            }
            (out.len() <= MAX_BIT_DEPS).then_some(out)
        };
        let out: Option<Vec<Deps>> = match node.op {
            OpCode::Not => get_arg(node.a).cloned(),
            OpCode::Bswap if w.is_multiple_of(8) => {
                let p = get_arg(node.a)?;
                let nbytes = wu / 8;
                Some(
                    (0..wu)
                        .map(|i| {
                            let byte = i / 8;
                            let bit = i % 8;
                            let src = (nbytes - 1 - byte) * 8 + bit;
                            p.get(src).cloned().unwrap_or_default()
                        })
                        .collect(),
                )
            }
            OpCode::BitRev => {
                let p = get_arg(node.a)?;
                Some(
                    (0..wu)
                        .map(|i| p.get(wu - 1 - i).cloned().unwrap_or_default())
                        .collect(),
                )
            }
            OpCode::And | OpCode::Or | OpCode::Xor => {
                let (Some(p), Some(q)) = (get_arg(node.a), get_arg(node.b)) else {
                    return as_input();
                };
                let c = cx
                    .const_val(node.b)
                    .or_else(|| cx.const_val(node.a))
                    .and_then(|bv| bv.to_u64());
                (0..wu)
                    .map(|i| match (node.op, c) {
                        (OpCode::And, Some(cv)) if (cv >> i) & 1 == 0 => Some(Deps::new()),
                        (OpCode::Or, Some(cv)) if (cv >> i) & 1 == 1 => Some(Deps::new()),
                        _ => union(&[p.get(i)?, q.get(i)?]),
                    })
                    .collect()
            }
            OpCode::Shl | OpCode::LShr | OpCode::AShr | OpCode::RotL | OpCode::RotR => {
                let (Some(p), Some(k)) = (
                    get_arg(node.a),
                    cx.const_val(node.b).and_then(|bv| bv.to_u64()),
                ) else {
                    return as_input();
                };
                (0..wu)
                    .map(|i| {
                        let from = match node.op {
                            OpCode::Shl => {
                                if k >= u64::from(w) {
                                    None
                                } else {
                                    i.checked_sub(k as usize)
                                }
                            }
                            OpCode::LShr => {
                                if k >= u64::from(w) {
                                    None
                                } else {
                                    let j = i + (k as usize);
                                    (j < wu).then_some(j)
                                }
                            }
                            OpCode::AShr => {
                                let shift = k.min(u64::from(w - 1)) as usize;
                                Some((i + shift).min(wu - 1))
                            }
                            OpCode::RotL => {
                                let r = (k % u64::from(w)) as usize;
                                Some((i + wu - r) % wu)
                            }
                            OpCode::RotR => {
                                let r = (k % u64::from(w)) as usize;
                                Some((i + r) % wu)
                            }
                            _ => None,
                        };
                        Some(from.and_then(|j| p.get(j).cloned()).unwrap_or_default())
                    })
                    .collect()
            }
            OpCode::Pdep => {
                let (Some(p), Some(m_val)) = (
                    get_arg(node.a),
                    cx.const_val(node.b).and_then(|bv| bv.to_u64()),
                ) else {
                    return as_input();
                };
                let mut res = vec![Deps::new(); wu];
                let mut src = 0usize;
                for (dst, slot) in res.iter_mut().enumerate() {
                    if (m_val >> dst) & 1 != 0 {
                        if let Some(d) = p.get(src) {
                            *slot = d.clone();
                        }
                        src += 1;
                    }
                }
                Some(res)
            }
            OpCode::Pext => {
                let (Some(p), Some(m_val)) = (
                    get_arg(node.a),
                    cx.const_val(node.b).and_then(|bv| bv.to_u64()),
                ) else {
                    return as_input();
                };
                let mut res = vec![Deps::new(); wu];
                let mut dst = 0usize;
                for src in 0..wu {
                    if (m_val >> src) & 1 != 0 {
                        if let Some(d) = p.get(src) {
                            res[dst] = d.clone();
                        }
                        dst += 1;
                    }
                }
                Some(res)
            }
            OpCode::Zext => {
                let p = get_arg(node.a)?;
                Some(
                    (0..wu)
                        .map(|i| p.get(i).cloned().unwrap_or_default())
                        .collect(),
                )
            }
            OpCode::Sext => {
                let p = get_arg(node.a)?;
                let top = p.last().cloned().unwrap_or_default();
                Some(
                    (0..wu)
                        .map(|i| p.get(i).cloned().unwrap_or_else(|| top.clone()))
                        .collect(),
                )
            }
            OpCode::Extract => {
                let p = get_arg(node.a)?;
                let off = node.b as usize;
                Some(
                    (0..wu)
                        .map(|i| p.get(off + i).cloned().unwrap_or_default())
                        .collect(),
                )
            }
            OpCode::Concat => {
                let (Some(hi), Some(lo)) = (get_arg(node.a), get_arg(node.b)) else {
                    return as_input();
                };
                let mut res = Vec::with_capacity(wu);
                res.extend(lo.iter().cloned());
                res.extend(hi.iter().cloned());
                Some(res)
            }
            OpCode::Eq | OpCode::Ne => {
                let (Some(p), Some(q)) = (get_arg(node.a), get_arg(node.b)) else {
                    return as_input();
                };
                let mut bits: Vec<Bit> = p.iter().chain(q.iter()).flatten().copied().collect();
                bits.sort_unstable();
                bits.dedup();
                (bits.len() <= MAX_BIT_DEPS).then(|| vec![bits])
            }
            OpCode::Select => {
                let (Some(c), Some(p), Some(q)) =
                    (get_arg(node.a), get_arg(node.b), get_arg(node.c))
                else {
                    return as_input();
                };
                let c0 = c.first().cloned().unwrap_or_default();
                (0..wu)
                    .map(|i| union(&[&c0, p.get(i)?, q.get(i)?]))
                    .collect()
            }
            _ => None,
        };
        match out {
            Some(d) if d.len() == wu => Some(d),
            _ => as_input(),
        }
    }
}

/// Flattens an additive tree (`Add`/`Sub`/`Neg`/`Mul(const)`) into `(term_id, coeff)` pairs.
fn flatten_sum(cx: &Context, root: u32, w: u16) -> Option<Vec<(u32, u64)>> {
    let m = mask_u64(w);
    let mut terms = Vec::new();
    let mut stack = vec![(root, 1u64)];
    let mut saw_add_sub = false;
    while let Some((id, coeff)) = stack.pop() {
        if terms.len() + stack.len() > MAX_TERMS {
            return None;
        }
        let n = cx.node(id);
        if n.width != w {
            return None;
        }
        match n.op {
            OpCode::Add => {
                saw_add_sub = true;
                stack.push((n.b, coeff));
                stack.push((n.a, coeff));
            }
            OpCode::Sub => {
                saw_add_sub = true;
                stack.push((n.b, coeff.wrapping_neg() & m));
                stack.push((n.a, coeff));
            }
            OpCode::Neg => {
                stack.push((n.a, coeff.wrapping_neg() & m));
            }
            OpCode::Mul => {
                if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    stack.push((n.a, coeff.wrapping_mul(c) & m));
                } else if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    stack.push((n.b, coeff.wrapping_mul(c) & m));
                } else {
                    terms.push((id, coeff));
                }
            }
            _ => terms.push((id, coeff)),
        }
    }
    saw_add_sub.then_some(terms)
}

/// Recognizes `root` as an exact bit-affine sum over a single cut node of width `<= max_input`.
fn affine_sum_upto(cx: &Context, a: &mut Analysis, root: u32, max_input: u16) -> Option<AffineSum> {
    let w = cx.wid(root);
    if w == 0 || w > 64 {
        return None;
    }
    let terms = flatten_sum(cx, root, w)?;
    let m = mask_u64(w);
    let mut constant = 0u64;
    let mut input: Option<u32> = None;
    let mut weights_map: IdMap<u8, u64> = IdMap::default();

    for (t, coeff) in terms {
        if (coeff & m) == 0 {
            continue;
        }
        let bits = a.support(cx, t)?;
        if bits.is_empty() {
            let cv = eval_with_cut(cx, t, u32::MAX, 0)?;
            constant = constant.wrapping_add(cv.wrapping_mul(coeff)) & m;
            continue;
        }
        if bits.len() > MAX_TERM_BITS {
            return None;
        }
        for &(u, _) in &bits {
            match input {
                None => input = Some(u),
                Some(v) if v == u => {}
                Some(_) => return None,
            }
        }
        let cut = bits[0].0;
        let at = |set: u32| -> Option<u64> {
            let mut v = 0u64;
            for (j, &(_, bit_i)) in bits.iter().enumerate() {
                if (set >> j) & 1 != 0 {
                    v |= 1u64 << bit_i;
                }
            }
            Some(eval_with_cut(cx, t, cut, v)? & m)
        };
        let base = at(0)?;
        let mut steps = Vec::with_capacity(bits.len());
        for j in 0..bits.len() {
            steps.push(at(1u32 << j)?.wrapping_sub(base) & m);
        }
        for set in 1..(1u32 << bits.len()) {
            let mut want = base;
            for (j, &step) in steps.iter().enumerate() {
                if (set >> j) & 1 != 0 {
                    want = want.wrapping_add(step) & m;
                }
            }
            if at(set)? != want {
                return None;
            }
        }
        constant = constant.wrapping_add(base.wrapping_mul(coeff)) & m;
        for (j, &(_, bit_i)) in bits.iter().enumerate() {
            let delta = steps[j].wrapping_mul(coeff) & m;
            let entry = weights_map.entry(bit_i).or_insert(0);
            *entry = entry.wrapping_add(delta) & m;
        }
    }

    let input = input?;
    let bits_in = cx.wid(input);
    if bits_in == 0 || bits_in > max_input {
        return None;
    }
    let weights = (0..bits_in as u8)
        .map(|i| weights_map.get(&i).copied().unwrap_or(0))
        .collect();
    Some(AffineSum {
        input,
        bits: w,
        constant,
        weights,
    })
}

#[cfg(test)]
pub(crate) fn affine_sum(cx: &Context, root: u32) -> Option<AffineSum> {
    let mut a = Analysis::default();
    affine_sum_upto(cx, &mut a, root, 64)
}

/// Causal 2-adic inversion of a cut node `v` back to a single symbol's low `bits` bits.
struct Inverted {
    sym_id: u32,
    bits: u16,
    steps: Vec<CausalStep>,
    flip: u64,
    cut_mask: u64,
}

#[derive(Clone, Copy)]
enum CausalStep {
    /// `y = x + k` -> `x = y - k`
    Add(u64),
    /// `y = k - x` -> `x = k - y`
    SubFrom(u64),
    /// `y = x ^ k` -> `x = y ^ k`
    Xor(u64),
    /// `y = x * odd_k` -> `x = y * inv(odd_k)` (stores `inv(odd_k)` mod `2^w`)
    MulInv(u64),
}

impl Inverted {
    /// Inverts all `cut_bits` bits of `y` back to `sym`'s low `bits` bits; returns `None` if
    /// constant high bits of `cut` do not match `flip`.
    fn back(&self, y: u64) -> Option<u64> {
        let mut v = y & self.cut_mask;
        for &s in &self.steps {
            v = match s {
                CausalStep::Add(k) => v.wrapping_sub(k) & self.cut_mask,
                CausalStep::SubFrom(k) => k.wrapping_sub(v) & self.cut_mask,
                CausalStep::Xor(k) => (v ^ k) & self.cut_mask,
                CausalStep::MulInv(inv) => v.wrapping_mul(inv) & self.cut_mask,
            };
        }
        let low = mask_u64(self.bits);
        let diff = (v ^ self.flip) & self.cut_mask;
        ((diff & !low) == 0).then_some(diff & low)
    }

    /// Strictly causal 2-adic inversion of the low `n` bits of `y` (`n <= cut_bits`).
    /// Valid because every [`CausalStep`] only carries upward.
    fn low(&self, y: u64, n: u16) -> u64 {
        let nm = mask_u64(n);
        let mut v = y & nm;
        for &s in &self.steps {
            v = match s {
                CausalStep::Add(k) => v.wrapping_sub(k) & nm,
                CausalStep::SubFrom(k) => k.wrapping_sub(v) & nm,
                CausalStep::Xor(k) => (v ^ k) & nm,
                CausalStep::MulInv(inv) => v.wrapping_mul(inv) & nm,
            };
        }
        (v ^ self.flip) & nm
    }
}

/// Attempts to invert `cut` causally to a single `OpCode::Sym`'s low bits.
fn invert_cut(cx: &Context, a: &mut Analysis, cut: u32) -> Option<Inverted> {
    let w = cx.wid(cut);
    if w == 0 || w > 64 {
        return None;
    }
    let m = mask_u64(w);
    let mut steps = Vec::new();
    let mut rest = cut;
    for _ in 0..32 {
        let n = cx.node(rest);
        if n.width != w {
            break;
        }
        match n.op {
            OpCode::Not => {
                steps.push(CausalStep::Xor(m));
                rest = n.a;
            }
            OpCode::Neg => {
                steps.push(CausalStep::SubFrom(0));
                rest = n.a;
            }
            OpCode::Add => {
                if let Some(k) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    steps.push(CausalStep::Add(k & m));
                    rest = n.a;
                } else if let Some(k) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    steps.push(CausalStep::Add(k & m));
                    rest = n.b;
                } else {
                    break;
                }
            }
            OpCode::Sub => {
                if let Some(k) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    steps.push(CausalStep::Add(k.wrapping_neg() & m));
                    rest = n.a;
                } else if let Some(k) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    steps.push(CausalStep::SubFrom(k & m));
                    rest = n.b;
                } else {
                    break;
                }
            }
            OpCode::Xor => {
                if let Some(k) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    steps.push(CausalStep::Xor(k & m));
                    rest = n.a;
                } else if let Some(k) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    steps.push(CausalStep::Xor(k & m));
                    rest = n.b;
                } else {
                    break;
                }
            }
            OpCode::Mul => {
                if let Some(k) = cx.const_val(n.b).and_then(|bv| bv.to_u64())
                    && (k & 1) == 1
                {
                    steps.push(CausalStep::MulInv(mod_inv_odd_u64(k, w)));
                    rest = n.a;
                } else if let Some(k) = cx.const_val(n.a).and_then(|bv| bv.to_u64())
                    && (k & 1) == 1
                {
                    steps.push(CausalStep::MulInv(mod_inv_odd_u64(k, w)));
                    rest = n.b;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }

    let (sym_id, flip, bits) = if cx.node(rest).op == OpCode::Sym {
        (rest, 0u64, w)
    } else {
        let deps = a.deps(cx, rest)?;
        let mut sym_id: Option<u32> = None;
        let mut read = 0u16;
        for (i, d) in deps.iter().enumerate() {
            match d.as_slice() {
                [(u, j)]
                    if cx.node(*u).op == OpCode::Sym
                        && usize::from(*j) == i
                        && usize::from(read) == i
                        && sym_id.is_none_or(|k| k == *u) =>
                {
                    sym_id = Some(*u);
                    read += 1;
                }
                [] if read > 0 => {}
                _ => return None,
            }
        }
        let u = sym_id?;
        let flip = eval_with_cut(cx, rest, u, 0)? & m;
        for i in 0..read {
            let v = eval_with_cut(cx, rest, u, 1u64 << i)? & m;
            if (v ^ flip) != (1u64 << i) {
                return None;
            }
        }
        (u, flip, read)
    };

    Some(Inverted {
        sym_id,
        bits,
        steps,
        flip,
        cut_mask: m,
    })
}

/// Checks whether `q` (on bits `0..bits` of `sym_id`) satisfies `cx.declared_at(sym_id)`.
fn respects_declared(cx: &Context, sym_id: u32, bits: u16, q: u64) -> bool {
    let Some(kb) = cx.declared_at(sym_id) else {
        return true;
    };
    let m = mask_u64(bits);
    let known_zero = kb.known_zero().to_u64().unwrap_or(0) & m;
    let known_one = kb.known_one().to_u64().unwrap_or(0) & m;
    (q & known_zero) == 0 && (!q & known_one) == 0
}

/// Checks whether every symbol reachable from `root` lies behind `cut`.
fn only_through(cx: &Context, root: u32, cut: u32) -> bool {
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if id == cut || seen.contains_key(&id) {
            continue;
        }
        if seen.len() >= MAX_NODES {
            return false;
        }
        seen.insert(id, ());
        let n = cx.node(id);
        match n.op {
            OpCode::Sym => return false,
            OpCode::Const => {}
            _ => {
                for c in n.children() {
                    if !seen.contains_key(&c) {
                        stack.push(c);
                    }
                }
            }
        }
    }
    true
}

/// Reverses a byte-rearrangement OR tree (`(zext(extract(s, at)) << to) | ... == k`) back to
/// `s == value`.
fn rearranged(cx: &Context, e: u32, k: u64) -> Option<(u32, u64)> {
    if cx.node(e).op != OpCode::Or {
        return None;
    }
    let mut terms = Vec::new();
    let mut stack = vec![e];
    while let Some(id) = stack.pop() {
        if terms.len() + stack.len() > 16 {
            return None;
        }
        let n = cx.node(id);
        if n.op == OpCode::Or {
            stack.push(n.b);
            stack.push(n.a);
        } else {
            terms.push(id);
        }
    }
    let mut source: Option<u32> = None;
    let mut fields: Vec<(u16, u16, u16)> = Vec::new();
    for t in terms {
        let mut v = t;
        let mut to = 0u16;
        if cx.node(v).op == OpCode::Shl {
            let n = cx.node(v);
            let sh = cx.const_val(n.b)?.to_u64()?;
            to = u16::try_from(sh).ok()?;
            v = n.a;
        }
        while cx.node(v).op == OpCode::Zext {
            v = cx.node(v).a;
        }
        let n = cx.node(v);
        if n.op != OpCode::Extract || n.width == 0 || n.width > 64 {
            return None;
        }
        let from = n.a;
        let at = u16::try_from(n.b).ok()?;
        let fw = n.width;
        if source.is_some_and(|s| s != from) {
            return None;
        }
        source = Some(from);
        fields.push((at, to, fw));
    }
    let source = source?;
    let bits = cx.wid(source);
    if bits == 0 || bits > 64 || fields.len() < 2 {
        return None;
    }
    let (mut read, mut written, mut value) = (0u64, 0u64, 0u64);
    for (at, to, fw) in fields {
        if at + fw > bits || to.checked_add(fw)? > cx.wid(e) {
            return None;
        }
        let from_mask = mask_u64(fw) << at;
        let to_mask = mask_u64(fw) << to;
        if (read & from_mask) != 0 || (written & to_mask) != 0 {
            return None;
        }
        read |= from_mask;
        written |= to_mask;
        value |= ((k >> to) & mask_u64(fw)) << at;
    }
    (read == mask_u64(bits) && (k & !written) == 0).then_some((source, value))
}

/// Extracts implied equalities `(sum_node, k)` (`sum_node == k`) implied by `e == target`.
fn implied_from(cx: &Context, mut stack: Vec<(u32, u64)>) -> Vec<(u32, u64)> {
    let mut out = Vec::new();
    let mut steps = 0usize;
    while let Some((id, k)) = stack.pop() {
        steps += 1;
        if steps > 64 {
            break;
        }
        let n = cx.node(id);
        let w = n.width;
        if w == 0 || w > 64 {
            continue;
        }
        let m = mask_u64(w);
        let km = k & m;
        if let Some((src, val)) = rearranged(cx, id, km) {
            stack.push((src, val));
            continue;
        }
        match n.op {
            OpCode::Eq if km == 1 => {
                if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    stack.push((n.b, c));
                } else if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    stack.push((n.a, c));
                }
            }
            OpCode::Ne if km == 0 => {
                if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    stack.push((n.b, c));
                } else if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    stack.push((n.a, c));
                }
            }
            OpCode::Eq if km == 0 && cx.wid(n.a) == 1 => {
                if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    stack.push((n.b, (c ^ 1) & 1));
                } else if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    stack.push((n.a, (c ^ 1) & 1));
                }
            }
            OpCode::Ne if km == 1 && cx.wid(n.a) == 1 => {
                if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    stack.push((n.b, (c ^ 1) & 1));
                } else if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    stack.push((n.a, (c ^ 1) & 1));
                }
            }
            OpCode::And if km == 1 && w == 1 => {
                stack.push((n.a, 1));
                stack.push((n.b, 1));
            }
            OpCode::Or if km == 0 => {
                stack.push((n.a, 0));
                stack.push((n.b, 0));
            }
            OpCode::Not => {
                stack.push((n.a, !km & m));
            }
            OpCode::Neg => {
                stack.push((n.a, km.wrapping_neg() & m));
            }
            OpCode::Bswap if w.is_multiple_of(8) => {
                stack.push((n.a, (km.swap_bytes() >> (64 - w)) & m));
            }
            OpCode::BitRev => {
                stack.push((n.a, (km.reverse_bits() >> (64 - w)) & m));
            }
            OpCode::Xor => {
                if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    stack.push((n.b, (km ^ c) & m));
                } else if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    stack.push((n.a, (km ^ c) & m));
                }
            }
            OpCode::RotL | OpCode::RotR => {
                if let Some(sh) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    let inv_op = if n.op == OpCode::RotL {
                        BinOp::RotR
                    } else {
                        BinOp::RotL
                    };
                    stack.push((n.a, eval_bin(inv_op, km, sh, w) & m));
                }
            }
            OpCode::Mul => {
                if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64())
                    && (c & 1) == 1
                {
                    stack.push((n.a, km.wrapping_mul(mod_inv_odd_u64(c, w)) & m));
                } else if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64())
                    && (c & 1) == 1
                {
                    stack.push((n.b, km.wrapping_mul(mod_inv_odd_u64(c, w)) & m));
                }
            }
            OpCode::Add | OpCode::Sub => {
                out.push((id, km));
                // Also peel a trailing constant addend/subtrahend in case the bit-affine sum lies
                // beneath `sum + C` or `C - sum`.
                if n.op == OpCode::Add {
                    if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                        stack.push((n.a, km.wrapping_sub(c) & m));
                    } else if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                        stack.push((n.b, km.wrapping_sub(c) & m));
                    }
                } else if let Some(c) = cx.const_val(n.b).and_then(|bv| bv.to_u64()) {
                    stack.push((n.a, km.wrapping_add(c) & m));
                } else if let Some(c) = cx.const_val(n.a).and_then(|bv| bv.to_u64()) {
                    stack.push((n.b, c.wrapping_sub(km) & m));
                }
            }
            _ => {}
        }
    }
    out
}

/// Decides 1-bit guard `c` for polarity `holds`: returns `(sym_id, bits, values)` where `values`
/// are the EXACT sorted values of `sym_id`'s low `bits` bits at which `c == holds` (respecting
/// global declared known bits on `sym_id`).
fn decided(
    cx: &Context,
    a: &mut Analysis,
    c: u32,
    holds: bool,
    max_bits: u8,
    mut cache: Option<&mut AffineBitsCache>,
    deadline: Option<Deadline<'_>>,
) -> Option<(u32, u16, Vec<u64>)> {
    if cx.wid(c) != 1 {
        return None;
    }
    let there = u64::from(holds);
    for (s, k) in implied_from(cx, vec![(c, there)]) {
        let Some(sum) = affine_sum_upto(cx, a, s, 64) else {
            continue;
        };
        if !only_through(cx, c, sum.input) {
            continue;
        }
        let Some(inv) = invert_cut(cx, a, sum.input) else {
            continue;
        };
        let m = mask_u64(sum.bits);
        let read = sum
            .weights
            .iter()
            .rposition(|&w| (w & m) != 0)
            .map_or(0usize, |i| i + 1);
        if read < sum.weights.len() {
            // Sum reads only the low `read` bits of a wider cut (e.g. `zext64(trunc32(x)) + K`
            // or `extract<0, 16>(x)`).
            if read == 0 {
                if (sum.constant & m) != (k & m) {
                    return Some((inv.sym_id, inv.bits, Vec::new()));
                }
                continue;
            }
            let low_sum = AffineSum {
                input: sum.input,
                bits: sum.bits,
                constant: sum.constant,
                weights: sum.weights[..read].to_vec(),
            };
            let Some(pre) = preimages(&low_sum, k, max_bits, cache.as_deref_mut(), deadline) else {
                continue;
            };
            // If `low_sum == k` has NO preimage over its read bits, `sum == k` (and hence
            // `c == holds`) is unconditionally UNSAT regardless of `inv.bits` or unread bits.
            if pre.is_empty() {
                return Some((inv.sym_id, inv.bits.min(read as u16), Vec::new()));
            }
            let out_bits = if usize::from(inv.bits) <= read {
                inv.bits
            } else if only_through(cx, c, s) {
                // `c` reaches `sum.input` solely through `s`, which reads only `0..read`, and
                // `inv` is strictly 2-adic causal, so `c` depends only on `sym[0..read]`.
                read as u16
            } else {
                continue;
            };
            let mut values = Vec::new();
            for p in pre {
                let q = inv.low(p, read as u16) & mask_u64(out_bits);
                if !respects_declared(cx, inv.sym_id, out_bits, q) {
                    continue;
                }
                let v = eval_with_cut(cx, sum.input, inv.sym_id, q)?;
                if (v & mask_u64(read as u16)) != p {
                    continue;
                }
                match eval_with_cut(cx, c, sum.input, v) {
                    Some(r) if (r & 1) == there => values.push(q),
                    Some(_) => {}
                    None => return None,
                }
            }
            values.sort_unstable();
            values.dedup();
            return Some((inv.sym_id, out_bits, values));
        }

        let Some(pre) = preimages(&sum, k, max_bits, cache.as_deref_mut(), deadline) else {
            continue;
        };
        let mut values = Vec::new();
        for v in pre {
            match eval_with_cut(cx, c, sum.input, v) {
                Some(r) if (r & 1) == there => {
                    if let Some(q) = inv.back(v)
                        && respects_declared(cx, inv.sym_id, inv.bits, q)
                    {
                        values.push(q);
                    }
                }
                Some(_) => {}
                None => return None,
            }
        }
        values.sort_unstable();
        values.dedup();
        return Some((inv.sym_id, inv.bits, values));
    }
    None
}

/// The fewest constant-arm `Select` nodes of a bit-table hash guard.
const MIN_TABLES: usize = 4;

/// Whether the nodes below `roots` include [`MIN_TABLES`] constant-arm `Select` nodes.
fn reads_tables(cx: &Context, roots: &[u32]) -> bool {
    let select = |id: &u32| cx.meta[*id as usize].ops & (1 << OpCode::Select as u32) != 0;
    let mut seen: IdSet<u32> = IdSet::default();
    let mut stack: Vec<u32> = roots.iter().copied().filter(select).collect();
    let mut tables = 0;
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let n = cx.node(id);
        tables += usize::from(n.op == OpCode::Select && cx.is_const(n.b) && cx.is_const(n.c));
        if tables >= MIN_TABLES {
            return true;
        }
        stack.extend(n.children().filter(select));
    }
    false
}

/// Cheap structural pre-screen: returns `true` only if `root` contains at least 4 constant-arm
/// `Select` nodes and at least one `Eq`/`Ne` comparison (the universal signature of bit-table
/// hash guards). Avoids touching ordinary DAGs without bit tables.
pub(crate) fn reads_guard_shape(cx: &Context, root: u32) -> bool {
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![root];
    let mut tables = 0usize;
    let mut has_eq = false;
    while let Some(id) = stack.pop() {
        if seen.contains_key(&id) || seen.len() >= MAX_NODES {
            continue;
        }
        seen.insert(id, ());
        let n = cx.node(id);
        match n.op {
            OpCode::Select
                if cx.node(n.b).op == OpCode::Const && cx.node(n.c).op == OpCode::Const =>
            {
                tables += 1;
            }
            OpCode::Eq | OpCode::Ne => {
                has_eq = true;
            }
            _ => {}
        }
        if has_eq && tables >= MIN_TABLES {
            return true;
        }
        for c in n.children() {
            if !seen.contains_key(&c) {
                stack.push(c);
            }
        }
    }
    has_eq && tables >= MIN_TABLES
}

/// Decides a single 1-bit bit-table hash guard `guard`, returning its exact preimage set over
/// the underlying symbol's low bits.
pub(crate) fn solve_guard(
    cx: &Context,
    guard: Expr,
    max_bits: u8,
    mut cache: Option<&mut AffineBitsCache>,
    deadline: Option<Deadline<'_>>,
) -> Result<Option<GuardPreimages>, Error> {
    if max_bits == 0 {
        return Ok(None);
    }
    let id = cx.id(guard)?;
    if cx.wid(id) != 1 {
        return Ok(None);
    }
    let mut a = Analysis::default();
    let found = if let Some(res) = decided(
        cx,
        &mut a,
        id,
        true,
        max_bits,
        cache.as_deref_mut(),
        deadline,
    ) {
        Some((res, false))
    } else {
        decided(cx, &mut a, id, false, max_bits, cache, deadline).map(|res| (res, true))
    };
    let Some(((sym_id, bits, vals), elsewhere)) = found else {
        return Ok(None);
    };
    let Some(sh) = cx.symbol_id(cx.handle(sym_id))? else {
        return Ok(None);
    };
    let Some(symbol) = cx.symbol_key(sh).cloned() else {
        return Ok(None);
    };
    let width = Width::new(bits)?;
    let values = vals
        .into_iter()
        .map(|v| BitVec::wrapping_from_u64(width, v))
        .collect();
    Ok(Some(GuardPreimages {
        symbol,
        bits,
        values,
        elsewhere,
    }))
}

/// Builds the exact expression `(sym_low == q_0) | ... | (sym_low == q_k)` (negated when
/// `elsewhere == true`), or a constant boolean when `values` is empty.
fn build_guard_replacement(
    cx: &mut Context,
    sym_id: u32,
    bits: u16,
    values: &[u64],
    elsewhere: bool,
) -> Result<u32, Error> {
    if values.is_empty() {
        return cx.mk_const_u64(1, u64::from(elsewhere));
    }
    let sym_w = cx.wid(sym_id);
    let atom = if bits == sym_w {
        sym_id
    } else {
        cx.c_extract(sym_id, 0, bits)?
    };
    let mut disj: Option<u32> = None;
    for &q in values {
        let k = cx.mk_const_u64(bits, q)?;
        let eq = cx.c_cmp(CmpOp::Eq, atom, k)?;
        disj = Some(match disj {
            None => eq,
            Some(prev) => cx.c_bin(BinOp::Or, prev, eq)?,
        });
    }
    let expr = disj.expect("non-empty values");
    if elsewhere {
        cx.c_un(UnOp::Not, expr)
    } else {
        Ok(expr)
    }
}

/// Scans `root` for decided 1-bit bit-table hash guards (both top-level and interior) and
/// replaces each with its exact constant or low-bit equality disjunction (when `<= 8` preimages).
///
/// Designed to run in `prove` **before** `opaque::find` so solvable bit-table hashes are never
/// abandoned as `Unknown::Opaque`.
pub(crate) fn rewrite_guards(
    cx: &mut Context,
    root: u32,
    max_bits: u8,
    mut cache: Option<&mut AffineBitsCache>,
    deadline: Option<Deadline<'_>>,
) -> Result<u32, Error> {
    if max_bits == 0 || !reads_guard_shape(cx, root) {
        return Ok(root);
    }
    let mut a = Analysis::default();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![root];
    let mut found_guards: Vec<(u32, u32, u16, Vec<u64>, bool)> = Vec::new();

    while let Some(id) = stack.pop() {
        if seen.contains_key(&id) {
            continue;
        }
        if seen.len() >= MAX_NODES {
            break;
        }
        if let Some(d) = deadline
            && d.clock.now_ticks() >= d.at
        {
            break;
        }
        seen.insert(id, ());
        let n = cx.node(id);
        if n.width == 1
            && matches!(
                n.op,
                OpCode::Eq | OpCode::Ne | OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not
            )
        {
            let res = if let Some(r) = decided(
                cx,
                &mut a,
                id,
                true,
                max_bits,
                cache.as_deref_mut(),
                deadline,
            ) {
                Some((r, false))
            } else {
                decided(
                    cx,
                    &mut a,
                    id,
                    false,
                    max_bits,
                    cache.as_deref_mut(),
                    deadline,
                )
                .map(|r| (r, true))
            };
            if let Some(((sym_id, bits, values), elsewhere)) = res
                && values.len() <= MAX_REWRITE_VALUES
            {
                found_guards.push((id, sym_id, bits, values, elsewhere));
                continue;
            }
        }
        for c in n.children() {
            if !seen.contains_key(&c) {
                stack.push(c);
            }
        }
    }

    if found_guards.is_empty() {
        return Ok(root);
    }
    found_guards.sort_unstable_by_key(|g| g.0);
    let mut repl: IdMap<u32, u32> = IdMap::default();
    for (guard_id, sym_id, bits, values, elsewhere) in found_guards {
        let rep = build_guard_replacement(cx, sym_id, bits, &values, elsewhere)?;
        if rep != guard_id {
            repl.insert(guard_id, rep);
        }
    }
    if repl.is_empty() {
        return Ok(root);
    }
    Ok(cx.substitute_ids(&[root], &repl)?[0])
}

/// Outcome of checking a slice of solver assertions with bit-affine preimage inversion.
pub(crate) enum SolveOutcome {
    /// Proved unsatisfiable (an assertion's exact preimage set is empty, or no preimage
    /// satisfies all single-symbol assertions).
    Unsat,
    /// Candidate partial model (caller must complete and verify against every assertion).
    Candidate(Vec<(SymbolKey, BitVec)>),
    /// Not decided.
    Unknown,
}

/// Attempts to decide a conjunction of assertions `preds` when at least one conjunct is a
/// bit-table hash guard.
pub(crate) fn solve_assertions(
    cx: &Context,
    preds: &[Expr],
    max_bits: u8,
    mut cache: Option<&mut AffineBitsCache>,
    deadline: Option<Deadline<'_>>,
) -> Result<SolveOutcome, Error> {
    if max_bits == 0 || preds.is_empty() {
        return Ok(SolveOutcome::Unknown);
    }
    // No assertion has the shape unless all of them together have its tables: one walk of what
    // they share, where asking each alone walks it for every one.
    let ids = cx.ids(preds)?;
    if !reads_tables(cx, &ids) {
        return Ok(SolveOutcome::Unknown);
    }
    let mut a = Analysis::default();
    let mut first_candidate: Option<(u32, u16, Vec<u64>)> = None;
    for &p in preds {
        let pid = cx.id(p)?;
        if !reads_guard_shape(cx, pid) {
            continue;
        }
        if let Some((sym_id, bits, vals)) = decided(
            cx,
            &mut a,
            pid,
            true,
            max_bits,
            cache.as_deref_mut(),
            deadline,
        ) {
            if vals.is_empty() {
                return Ok(SolveOutcome::Unsat);
            }
            if first_candidate.is_none() {
                first_candidate = Some((sym_id, bits, vals));
            }
        }
    }
    let Some((sym_id, bits, vals)) = first_candidate else {
        return Ok(SolveOutcome::Unknown);
    };
    // Try each candidate preimage on `sym_id` (setting high bits to declared ones) when every
    // assertion depends only on `sym_id` and `bits == cx.wid(sym_id)`.
    let sym_w = cx.wid(sym_id);
    if bits == sym_w {
        let all_on_sym = preds.iter().all(|&p| {
            cx.id(p)
                .ok()
                .is_some_and(|pid| only_through(cx, pid, sym_id))
        });
        if all_on_sym {
            let mut hit = None;
            for &q in &vals {
                let mut ok = true;
                for &p in preds {
                    let pid = cx.id(p)?;
                    match eval_with_cut(cx, pid, sym_id, q) {
                        Some(r) if (r & 1) != 0 => {}
                        Some(_) => {
                            ok = false;
                            break;
                        }
                        None => return Ok(SolveOutcome::Unknown),
                    }
                }
                if ok {
                    hit = Some(q);
                    break;
                }
            }
            return match hit {
                None => Ok(SolveOutcome::Unsat),
                Some(q) => {
                    let Some(sh) = cx.symbol_id(cx.handle(sym_id))? else {
                        return Ok(SolveOutcome::Unknown);
                    };
                    let Some(key) = cx.symbol_key(sh).cloned() else {
                        return Ok(SolveOutcome::Unknown);
                    };
                    let w = Width::new(sym_w)?;
                    Ok(SolveOutcome::Candidate(vec![(
                        key,
                        BitVec::wrapping_from_u64(w, q),
                    )]))
                }
            };
        }
    }
    // Otherwise still return the first preimage as a cheap candidate for the solver to replay.
    if let Some(&q) = vals.first()
        && let Some(sh) = cx.symbol_id(cx.handle(sym_id))?
        && let Some(key) = cx.symbol_key(sh).cloned()
    {
        let w = Width::new(sym_w)?;
        let high_ones = cx
            .declared_at(sym_id)
            .and_then(|kb| kb.known_one().to_u64())
            .unwrap_or(0)
            & !mask_u64(bits);
        return Ok(SolveOutcome::Candidate(vec![(
            key,
            BitVec::wrapping_from_u64(w, q | high_ones),
        )]));
    }
    Ok(SolveOutcome::Unknown)
}

/// Exact value enumeration for `expr` when an assertion in `preds` pins `sym` via a bit-table
/// guard to a small set of exact values and `expr` depends only on `sym`.
pub(crate) fn enumerate_via_guard(
    cx: &Context,
    expr: Expr,
    preds: &[Expr],
    limit: usize,
    max_bits: u8,
    mut cache: Option<&mut AffineBitsCache>,
    deadline: Option<Deadline<'_>>,
) -> Result<Option<Vec<BitVec>>, Error> {
    if max_bits == 0 || preds.is_empty() {
        return Ok(None);
    }
    let expr_id = cx.id(expr)?;
    let expr_w = cx.wid(expr_id);
    if expr_w == 0 || expr_w > 64 {
        return Ok(None);
    }
    let mut a = Analysis::default();
    for &p in preds {
        let pid = cx.id(p)?;
        if !reads_guard_shape(cx, pid) {
            continue;
        }
        let Some((sym_id, bits, vals)) = decided(
            cx,
            &mut a,
            pid,
            true,
            max_bits,
            cache.as_deref_mut(),
            deadline,
        ) else {
            continue;
        };
        if vals.is_empty() {
            return Ok(Some(Vec::new()));
        }
        if bits != cx.wid(sym_id) || !only_through(cx, expr_id, sym_id) {
            continue;
        }
        let all_on_sym = preds.iter().all(|&q| {
            cx.id(q)
                .ok()
                .is_some_and(|qid| only_through(cx, qid, sym_id))
        });
        if !all_on_sym {
            continue;
        }
        let w = Width::new(expr_w)?;
        let mut out: Vec<u64> = Vec::new();
        for &q in &vals {
            let mut ok = true;
            for &pred in preds {
                let qid = cx.id(pred)?;
                match eval_with_cut(cx, qid, sym_id, q) {
                    Some(r) if (r & 1) != 0 => {}
                    Some(_) => {
                        ok = false;
                        break;
                    }
                    None => return Ok(None),
                }
            }
            if !ok {
                continue;
            }
            let Some(v) = eval_with_cut(cx, expr_id, sym_id, q) else {
                return Ok(None);
            };
            if !out.contains(&v) {
                if out.len() >= limit {
                    return Ok(None);
                }
                out.push(v);
            }
        }
        out.sort_unstable();
        return Ok(Some(
            out.into_iter()
                .map(|v| BitVec::wrapping_from_u64(w, v))
                .collect(),
        ));
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shifted_field_losing_its_top_bit_preserves_both_preimages() {
        use crate::solve::{Solver, Values};

        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        let zero = cx.zero(Width::W8).unwrap();
        let mut sum = zero;
        for i in 0..8 {
            let bit = cx.extract(x, i, Width::W1).unwrap();
            let weight = cx.constant_u64(Width::W8, 1 << i).unwrap();
            let term = cx.select(bit, weight, zero).unwrap();
            sum = cx.add(sum, term).unwrap();
        }
        let nibble = Width::new(4).unwrap();
        let lo = cx.extract(sum, 0, nibble).unwrap();
        let hi = cx.extract(sum, 4, nibble).unwrap();
        let lo = cx.zext(lo, Width::W8).unwrap();
        let hi = cx.zext(hi, Width::W8).unwrap();
        let five = cx.constant_u64(Width::W8, 5).unwrap();
        let shifted = cx.bin(BinOp::Shl, hi, five).unwrap();
        let packed = cx.or(lo, shifted).unwrap();
        let guard = cx.eq(packed, zero).unwrap();
        let mut solver = Solver::default();
        solver.assert(&cx, guard).unwrap();
        assert_eq!(
            solver.enumerate_values(&mut cx, x, 4).unwrap(),
            Values::Exact(vec![
                BitVec::zero(Width::W8),
                BitVec::wrapping_from_u64(Width::W8, 128)
            ])
        );
    }

    fn table_sum(cx: &mut Context, v: Expr, weights: &[u64]) -> Expr {
        let mut sum = cx
            .constant(&BitVec::from_u64(Width::W64, 0x1234).unwrap())
            .unwrap();
        let one8 = cx
            .constant(&BitVec::from_u64(Width::W8, 1).unwrap())
            .unwrap();
        let zero8 = cx.zero(Width::W8).unwrap();
        for (j, pair) in weights.chunks(2).enumerate() {
            let bit = |cx: &mut Context, i: usize| -> Expr {
                let ex = cx.extract(v, i as u16, Width::W1).unwrap();
                let z = cx.zext(ex, Width::W8).unwrap();
                let a = cx.bin(BinOp::And, z, one8).unwrap();
                cx.ne(a, zero8).unwrap()
            };
            let b0 = bit(cx, 2 * j);
            let t1 = pair[0];
            if pair.len() == 2 {
                let b1 = bit(cx, 2 * j + 1);
                let t2 = pair[1];
                let c0 = cx.zero(Width::W64).unwrap();
                let c1 = cx
                    .constant(&BitVec::from_u64(Width::W64, t1).unwrap())
                    .unwrap();
                let c2 = cx
                    .constant(&BitVec::from_u64(Width::W64, t2).unwrap())
                    .unwrap();
                let c3 = cx
                    .constant(&BitVec::from_u64(Width::W64, t1.wrapping_add(t2)).unwrap())
                    .unwrap();
                let hi = cx.select(b0, c3, c2).unwrap();
                let lo = cx.select(b0, c1, c0).unwrap();
                let term = cx.select(b1, hi, lo).unwrap();
                sum = cx.bin(BinOp::Add, sum, term).unwrap();
            } else {
                let c0 = cx.zero(Width::W64).unwrap();
                let c1 = cx
                    .constant(&BitVec::from_u64(Width::W64, t1).unwrap())
                    .unwrap();
                let term = cx.select(b0, c1, c0).unwrap();
                sum = cx.bin(BinOp::Add, sum, term).unwrap();
            }
        }
        sum
    }

    fn sample_weights(n: usize) -> Vec<u64> {
        (0..n as u64)
            .map(|i| {
                (i + 1)
                    .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                    .rotate_left((i as u32) * 7)
            })
            .collect()
    }

    #[test]
    fn recognizes_32bit_cmov_bit_table_and_inverts_key() {
        let mut cx = Context::new();
        let key = cx.symbol("key", Width::W32).unwrap();
        let off = cx
            .constant(&BitVec::from_u64(Width::W32, 0xa73b_41d3).unwrap())
            .unwrap();
        let v = cx.bin(BinOp::Add, key, off).unwrap();
        let w = sample_weights(32);
        let s = table_sum(&mut cx, v, &w);
        let sid = cx.id(s).unwrap();
        let sum = affine_sum(&cx, sid).expect("must recognize 32-bit bit-table sum");
        assert_eq!((sum.bits, sum.weights.len()), (64, 32));

        let secret_key = 0xd52c_5338u64;
        let v_target = secret_key.wrapping_add(0xa73b_41d3) & 0xffff_ffff;
        let hash_val = sum.eval(v_target);
        let k_node = cx
            .constant(&BitVec::from_u64(Width::W64, hash_val).unwrap())
            .unwrap();
        let xored = cx.bin(BinOp::Xor, s, k_node).unwrap();
        let zero = cx.zero(Width::W64).unwrap();
        let guard = cx.eq(xored, zero).unwrap();

        let gp = solve_guard(&cx, guard, 32, None, None)
            .unwrap()
            .expect("guard must be decided");
        assert_eq!(gp.symbol, SymbolKey::Str("key".into()));
        assert_eq!(gp.bits, 32);
        assert!(!gp.elsewhere);
        assert_eq!(
            gp.values,
            vec![BitVec::from_u64(Width::W32, secret_key).unwrap()]
        );

        // Unreachable target constant proves UNSAT (empty values).
        let bad_k = cx
            .constant(&BitVec::from_u64(Width::W64, hash_val ^ 0x1234_5678_9abc_def1).unwrap())
            .unwrap();
        let bad_guard = cx.eq(s, bad_k).unwrap();
        let gp_unsat = solve_guard(&cx, bad_guard, 32, None, None)
            .unwrap()
            .expect("unreachable guard must be decided");
        assert!(!gp_unsat.elsewhere);
        assert!(gp_unsat.values.is_empty());
    }

    #[test]
    fn unread_high_bits_still_prove_unsat_and_respect_declared_known() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W64).unwrap();
        let lo = cx.extract(x, 0, Width::W16).unwrap();
        let w: Vec<u64> = sample_weights(16).into_iter().map(|v| v & !3).collect();
        let s = table_sum(&mut cx, lo, &w);
        // Constant is 0x1234 (0 mod 4); every weight is 0 mod 4; target 0x1235 is 1 mod 4 -> instant UNSAT!
        let odd_target = cx
            .constant(&BitVec::from_u64(Width::W64, 0x1235).unwrap())
            .unwrap();
        let guard = cx.eq(s, odd_target).unwrap();
        let gp = solve_guard(&cx, guard, 32, None, None)
            .unwrap()
            .expect("2-adic trailing zero check must prove UNSAT");
        assert!(gp.values.is_empty());

        // Declared known bits exclude a preimage whose bit 0 is forbidden.
        let y = cx.symbol("y", Width::W16).unwrap();
        let kb = crate::facts::KnownBits::from_masks(
            BitVec::from_u64(Width::W16, 1).unwrap(),
            BitVec::zero(Width::W16),
        );
        cx.declare_known(y, kb).unwrap(); // bit 0 of y MUST be 0
        let w2 = sample_weights(16);
        let s2 = table_sum(&mut cx, y, &w2);
        let sum2 = affine_sum(&cx, cx.id(s2).unwrap()).unwrap();
        let target_odd_y = sum2.eval(0x1337); // y = 0x1337 has bit 0 == 1 (illegal!)
        let k2 = cx
            .constant(&BitVec::from_u64(Width::W64, target_odd_y).unwrap())
            .unwrap();
        let g2 = cx.eq(s2, k2).unwrap();
        let gp2 = solve_guard(&cx, g2, 32, None, None)
            .unwrap()
            .expect("declared known bits must filter illegal preimage");
        assert!(gp2.values.is_empty());
    }
}
