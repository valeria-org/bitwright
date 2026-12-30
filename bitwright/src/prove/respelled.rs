//! Unconditional sub-predicate and operand equivalence matching ("respelled facts").
//!
//! A path fact often names an expression in one algebraic or bit-sliced spelling while the goal
//! tests an equivalent expression in another spelling:
//!
//! 1. **Comparison operand respelling (Pass A):** an assumption holds `a op b` (or an ordering
//!    relation on `(a, b)`), and the goal contains a BV comparison `a' op' b'` that shares one
//!    operand with the fact while the other two operands are unconditionally equal (`p == q`).
//!    Both orientations `(a, b)` and `(b, a)` are checked through [`worlds`], so swapped
//!    equalities and reversed inequalities (e.g., `F' <=u rcx` deciding `rcx <u F`) collapse
//!    immediately. IEEE-754 floating-point comparisons are never touched.
//! 2. **Compound condition respelling (Pass B):** an assumption fixes a compound 1-bit condition
//!    `f` (e.g., a 60-conjunct slice encoding of `(a ^ b) == K`), and the goal uses another
//!    spelling `c` of `f` (or `!f`) as a `select` guard, 1-bit extension source, or spine guard.
//! 3. **Sibling guard unification (Pass C):** two distinct 1-bit guards `g1`, `g2` inside the
//!    same goal (for example, multiple differently-sliced `select` guards encoding the same
//!    equality) are unconditionally proved equal (`g1 == g2`) or complementary (`g1 == !g2`),
//!    substituting the larger spelling with the smaller representative so downstream
//!    simplification and case splitting see a single guard.

use std::collections::BTreeMap;

use crate::engine::{Allowance, Budget, Deadline, Engine, Run};
use crate::error::Error;
use crate::expr::{Context, OpCode};
use crate::facts::Assumptions;
use crate::facts::constraint::worlds;
use crate::hash::IdMap;
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::threads::Threads;

use super::aig::{self, Cnf};
use super::anf;
use super::lazy;
use super::sat::{Answer, Solver};
use super::{Blaster, Config, Limits, sample_words};

/// Maximum goal DAG nodes inspected by [`apply`].
const MAX_NODES: usize = 8192;
/// Maximum extracted assumption comparison or condition facts.
const MAX_FACTS: usize = 64;
/// Maximum distinct 1-bit guards collected inside `goal` for Passes B & C.
const MAX_GUARDS: usize = 64;
/// Maximum unconditional sub-proof calls per [`apply`] invocation.
pub(super) const MAX_PROOFS: usize = 16;
/// Maximum distinct equivalence representatives kept per canonical signature bucket in Pass C.
const MAX_REPS_PER_BUCKET: usize = 4;
/// Maximum fuel for one unconditional sub-proof's `Engine::run`.
const SUB_ENGINE_FUEL: u64 = 4096;
/// Maximum word-DAG nodes admitted to the unconditional mini-SAT fallback.
const SUB_SAT_MAX_WORD_NODES: usize = 1024;
/// Maximum AIG nodes for the unconditional mini-SAT fallback.
const SUB_SAT_MAX_AIG_NODES: usize = 16_384;
/// Maximum SAT conflicts for the unconditional mini-SAT fallback.
const SUB_SAT_MAX_CONFLICTS: u64 = 512;
/// Maximum SAT propagations for the unconditional mini-SAT fallback.
const SUB_SAT_MAX_PROPAGATIONS: u64 = 16_384;

/// Number of declared-legal random samples used for fast pre-filtering.
const SAMPLES: usize = 8;

#[inline]
fn mask_u64(w: u16) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

#[inline]
fn signed_u64(v: u64, w: u16) -> i64 {
    let shift = 64 - u32::from(w);
    ((v << shift) as i64) >> shift
}

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Fast 8-point declared-legal fingerprint + symbol-bloom table over the DAG of `goal` and facts.
struct Fingerprints {
    vals: IdMap<u32, Option<[u64; SAMPLES]>>,
    bloom: IdMap<u32, u64>,
    size: IdMap<u32, u32>,
}

impl Fingerprints {
    fn build(cx: &Context, roots: &[u32], limit: usize) -> Option<Self> {
        let mut order = Vec::new();
        let mut seen: IdMap<u32, ()> = IdMap::default();
        let mut stack: Vec<(u32, bool)> = Vec::new();
        for &r in roots.iter().rev() {
            stack.push((r, false));
        }
        while let Some((id, done)) = stack.pop() {
            if done {
                order.push(id);
                continue;
            }
            if seen.contains_key(&id) {
                continue;
            }
            if seen.len() >= limit {
                return None;
            }
            seen.insert(id, ());
            stack.push((id, true));
            let n = cx.node(id);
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
        let mut vals: IdMap<u32, Option<[u64; SAMPLES]>> = IdMap::default();
        let mut bloom: IdMap<u32, u64> = IdMap::default();
        let mut size: IdMap<u32, u32> = IdMap::default();
        let mut sym_idx = 0u64;
        for id in order {
            let n = cx.node(id);
            let w = n.width;
            let mut b = 0u64;
            let mut sz = 1u32;
            for c in n.children() {
                b |= bloom.get(&c).copied().unwrap_or(u64::MAX);
                sz = sz.saturating_add(size.get(&c).copied().unwrap_or(1));
            }
            if n.op == OpCode::Sym {
                b |= 1u64 << (id & 63);
            }
            bloom.insert(id, b);
            size.insert(id, sz);

            let v = if w == 0 || w > 64 {
                None
            } else {
                let m = mask_u64(w);
                match n.op {
                    OpCode::Const => cx
                        .const_val(id)
                        .and_then(|bv| bv.to_u64())
                        .map(|c| [c & m; SAMPLES]),
                    OpCode::Sym => {
                        let (ones, zeros) = cx.declared_at(id).map_or((0, 0), |k| {
                            (
                                k.known_one().to_u64().unwrap_or(0),
                                k.known_zero().to_u64().unwrap_or(0),
                            )
                        });
                        let free = m & !(ones | zeros);
                        let seed_base = sym_idx.wrapping_mul(0x9e37_79b9_7f4a_7c15)
                            ^ u64::from(id).wrapping_mul(0x517c_c1b7_2722_0a95);
                        sym_idx += 1;
                        let mut out = [0u64; SAMPLES];
                        for (lane, slot) in out.iter_mut().enumerate() {
                            let r = match lane {
                                0 => 0,
                                1 => u64::MAX,
                                _ => splitmix64(seed_base.wrapping_add(
                                    (lane as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9),
                                )),
                            };
                            *slot = (ones | (r & free)) & m;
                        }
                        Some(out)
                    }
                    OpCode::Zext => vals.get(&n.a).copied().flatten().map(|a| {
                        let mut out = [0u64; SAMPLES];
                        for i in 0..SAMPLES {
                            out[i] = a[i] & m;
                        }
                        out
                    }),
                    OpCode::Sext => vals.get(&n.a).copied().flatten().map(|a| {
                        let wa = cx.wid(n.a);
                        let mut out = [0u64; SAMPLES];
                        for i in 0..SAMPLES {
                            out[i] = (signed_u64(a[i], wa) as u64) & m;
                        }
                        out
                    }),
                    OpCode::Extract => {
                        if cx.wid(n.a) <= 64 && n.b < 64 {
                            vals.get(&n.a).copied().flatten().map(|a| {
                                let lo = n.b;
                                let mut out = [0u64; SAMPLES];
                                for i in 0..SAMPLES {
                                    out[i] = (a[i] >> lo) & m;
                                }
                                out
                            })
                        } else {
                            None
                        }
                    }
                    OpCode::Concat => {
                        let lw = cx.wid(n.b);
                        match (
                            vals.get(&n.a).copied().flatten(),
                            vals.get(&n.b).copied().flatten(),
                        ) {
                            (Some(hi), Some(lo)) if lw < 64 => {
                                let mut out = [0u64; SAMPLES];
                                for i in 0..SAMPLES {
                                    out[i] = ((hi[i] << lw) | lo[i]) & m;
                                }
                                Some(out)
                            }
                            _ => None,
                        }
                    }
                    OpCode::Select => match (
                        vals.get(&n.a).copied().flatten(),
                        vals.get(&n.b).copied().flatten(),
                        vals.get(&n.c).copied().flatten(),
                    ) {
                        (Some(c), Some(t), Some(e)) => {
                            let mut out = [0u64; SAMPLES];
                            for i in 0..SAMPLES {
                                out[i] = (if c[i] & 1 != 0 { t[i] } else { e[i] }) & m;
                            }
                            Some(out)
                        }
                        _ => None,
                    },
                    other => {
                        if let Some(op) = other.as_un() {
                            vals.get(&n.a).copied().flatten().map(|a| {
                                let mut out = [0u64; SAMPLES];
                                for i in 0..SAMPLES {
                                    out[i] = eval_un(op, a[i], w) & m;
                                }
                                out
                            })
                        } else if let Some(op) = other.as_bin() {
                            match (
                                vals.get(&n.a).copied().flatten(),
                                vals.get(&n.b).copied().flatten(),
                            ) {
                                (Some(a), Some(b)) => {
                                    let mut out = [0u64; SAMPLES];
                                    for i in 0..SAMPLES {
                                        out[i] = eval_bin(op, a[i], b[i], w) & m;
                                    }
                                    Some(out)
                                }
                                _ => None,
                            }
                        } else if let Some(op) = other.as_cmp() {
                            let cw = cx.wid(n.a);
                            match (
                                vals.get(&n.a).copied().flatten(),
                                vals.get(&n.b).copied().flatten(),
                            ) {
                                (Some(a), Some(b)) if cw <= 64 => {
                                    let mut out = [0u64; SAMPLES];
                                    for i in 0..SAMPLES {
                                        out[i] = u64::from(eval_cmp(op, a[i], b[i], cw));
                                    }
                                    Some(out)
                                }
                                _ => None,
                            }
                        } else {
                            None
                        }
                    }
                }
            };
            vals.insert(id, v);
        }
        Some(Self { vals, bloom, size })
    }

    fn bool_sig(&self, id: u32) -> Option<u8> {
        let arr = self.vals.get(&id).copied().flatten()?;
        let mut sig = 0u8;
        for (i, &v) in arr.iter().enumerate() {
            if v & 1 != 0 {
                sig |= 1u8 << i;
            }
        }
        Some(sig)
    }

    fn words_compatible(&self, a: u32, b: u32) -> bool {
        match (
            self.vals.get(&a).copied().flatten(),
            self.vals.get(&b).copied().flatten(),
        ) {
            (Some(va), Some(vb)) => va == vb,
            _ => true,
        }
    }

    fn shares_symbol(&self, a: u32, b: u32) -> bool {
        let ba = self.bloom.get(&a).copied().unwrap_or(u64::MAX);
        let bb = self.bloom.get(&b).copied().unwrap_or(u64::MAX);
        // Constant expressions (`bloom == 0`) or overlapping symbols are compatible.
        ba == 0 || bb == 0 || (ba & bb) != 0
    }

    /// For sparse all-0 or all-1 8-point boolean signatures (e.g. random 32/64-bit constant
    /// equalities that are false on every sample), require identical symbol sets unless either
    /// expression has constants only (`bloom == 0`).
    fn same_sparse_bloom(&self, a: u32, b: u32) -> bool {
        let ba = self.bloom.get(&a).copied().unwrap_or(u64::MAX);
        let bb = self.bloom.get(&b).copied().unwrap_or(u64::MAX);
        ba == 0 || bb == 0 || ba == bb
    }

    fn dag_size(&self, id: u32) -> u32 {
        self.size.get(&id).copied().unwrap_or(u32::MAX)
    }
}

/// Fast-reject pairs of equalities `x == C1` vs `x == C2` (`C1 != C2`) over the same bare symbol
/// of width `>= 2` when `!differs`: they cannot be identically equal.
fn disjoint_symbol_eqs(cx: &Context, a: u32, b: u32, differs: bool) -> bool {
    if differs {
        return false;
    }
    let eq_sym_const = |id: u32| -> Option<(u32, u32)> {
        let n = cx.node(id);
        if n.op != OpCode::Eq {
            return None;
        }
        let na = cx.node(n.a);
        let nb = cx.node(n.b);
        if na.op == OpCode::Sym && nb.op == OpCode::Const {
            Some((n.a, n.b))
        } else if nb.op == OpCode::Sym && na.op == OpCode::Const {
            Some((n.b, n.a))
        } else {
            None
        }
    };
    let Some((sa, ca)) = eq_sym_const(a) else {
        return false;
    };
    let Some((sb, cb)) = eq_sym_const(b) else {
        return false;
    };
    sa == sb
        && ca != cb
        && cx.wid(sa) >= 2
        && cx.declared_at(sa).is_none()
        && cx.const_val(ca) != cx.const_val(cb)
}

fn eval_un(op: UnOp, a: u64, w: u16) -> u64 {
    match op {
        UnOp::Not => !a,
        UnOp::Neg => a.wrapping_neg(),
        UnOp::Popcnt => u64::from(a.count_ones()),
        UnOp::Clz => u64::from(a.leading_zeros() - (64 - u32::from(w))),
        UnOp::Ctz => u64::from(a.trailing_zeros().min(u32::from(w))),
        UnOp::Bswap => a.swap_bytes() >> (64 - w),
        UnOp::BitRev => a.reverse_bits() >> (64 - w),
    }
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

fn eval_cmp(op: CmpOp, a: u64, b: u64, w: u16) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Ult => a < b,
        CmpOp::Ule => a <= b,
        CmpOp::Slt => signed_u64(a, w) < signed_u64(b, w),
        CmpOp::Sle => signed_u64(a, w) <= signed_u64(b, w),
    }
}

/// Counts unique DAG nodes reachable from `root`, capped at `cap + 1`.
fn dag_size_capped(cx: &Context, root: u32, cap: usize) -> usize {
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if seen.contains_key(&id) {
            continue;
        }
        seen.insert(id, ());
        if seen.len() > cap {
            return seen.len();
        }
        for c in cx.node(id).children() {
            if !seen.contains_key(&c) {
                stack.push(c);
            }
        }
    }
    seen.len()
}

/// Whether `id` is a compound 1-bit condition worth matching in Pass B (not a bare constant,
/// symbol, or simple leaf comparison of two symbols/constants).
fn is_compound_condition(cx: &Context, id: u32) -> bool {
    let n = cx.node(id);
    if n.width != 1 {
        return false;
    }
    match n.op {
        OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not | OpCode::Select => true,
        OpCode::Eq | OpCode::Ne => {
            // Catch bit-sliced guards encoded as `(wide_and_tree) != 0` or `== 0`.
            let a = cx.node(n.a);
            let b = cx.node(n.b);
            matches!(a.op, OpCode::And | OpCode::Or | OpCode::Xor)
                || matches!(b.op, OpCode::And | OpCode::Or | OpCode::Xor)
        }
        _ => false,
    }
}

type CollectedFacts = (Vec<(u32, u32, u8)>, Vec<(u32, bool)>, IdMap<u32, bool>);

/// Extracts BV comparison facts `(fa, fb, worlds_mask)` and compound 1-bit condition facts
/// `(cond_id, holds)` from `assumptions` and optional `extra_facts`.
fn collect_facts(
    cx: &Context,
    assumptions: Option<&Assumptions>,
    extra_facts: &[(u32, bool)],
) -> CollectedFacts {
    let mut cmp_facts: Vec<(u32, u32, u8)> = Vec::new();
    let mut cond_facts: Vec<(u32, bool)> = Vec::new();
    let mut direct: IdMap<u32, bool> = IdMap::default();
    let mut work: Vec<(u32, bool)> = Vec::new();

    if let Some(a) = assumptions {
        for (_, expr, facts) in a.constraints() {
            if facts.width() == crate::Width::W1
                && let Some(cv) = facts.as_constant()
            {
                work.push((expr.index(), !cv.is_zero()));
            }
        }
        for (x, y, left, _) in a.store.env.sorted_relations() {
            if cmp_facts.len() >= MAX_FACTS {
                break;
            }
            if worlds::is_order(left) {
                cmp_facts.push((x, y, left));
            }
        }
    }
    work.extend_from_slice(extra_facts);

    let mut visited: IdMap<(u32, bool), ()> = IdMap::default();
    while let Some((id, val)) = work.pop() {
        if visited.len() >= MAX_FACTS * 4 || visited.contains_key(&(id, val)) {
            continue;
        }
        visited.insert((id, val), ());
        if cx.wid(id) != 1 {
            continue;
        }
        direct.entry(id).or_insert(val);
        let n = cx.node(id);
        match n.op {
            OpCode::Const | OpCode::Sym => {}
            OpCode::Not => {
                work.push((n.a, !val));
            }
            OpCode::And if val => {
                if cond_facts.len() < MAX_FACTS {
                    cond_facts.push((id, true));
                }
                work.push((n.a, true));
                work.push((n.b, true));
            }
            OpCode::Or if !val => {
                if cond_facts.len() < MAX_FACTS {
                    cond_facts.push((id, false));
                }
                work.push((n.a, false));
                work.push((n.b, false));
            }
            other => {
                if let Some(op) = other.as_cmp() {
                    if cmp_facts.len() < MAX_FACTS {
                        let wmask = if val {
                            worlds::holding(op)
                        } else {
                            worlds::ALL & !worlds::holding(op)
                        };
                        if worlds::is_order(wmask) {
                            cmp_facts.push((n.a, n.b, wmask));
                        }
                    }
                    if cond_facts.len() < MAX_FACTS && is_compound_condition(cx, id) {
                        cond_facts.push((id, val));
                    }
                } else if cond_facts.len() < MAX_FACTS && is_compound_condition(cx, id) {
                    // Explicitly ignores IEEE-754 comparisons (they are not `as_cmp()` and not
                    // `is_compound_condition()`).
                    cond_facts.push((id, val));
                }
            }
        }
    }

    cmp_facts.sort_unstable();
    cmp_facts.dedup();
    cmp_facts.truncate(MAX_FACTS);
    cond_facts.sort_unstable();
    cond_facts.dedup();
    cond_facts.truncate(MAX_FACTS);
    (cmp_facts, cond_facts, direct)
}

/// Non-reentrant unconditional sub-prover used by Passes A, B, and C.
struct SubProver<'a> {
    engine: &'a Engine,
    cfg: &'a Config,
    per_call: Budget,
    deadline: Option<Deadline<'a>>,
    proofs_left: usize,
    bitpos_ws: crate::engine::pass::bitpos_mba::LinearWorkspace,
    eq_cache: BTreeMap<(u32, u32), bool>,
    xor_cache: BTreeMap<(u32, u32, bool), bool>,
}

fn quarter(b: Budget) -> Budget {
    Budget {
        node_visits: b.node_visits.div_ceil(4),
        candidates: b.candidates.div_ceil(4),
        match_steps: b.match_steps.div_ceil(4),
        rewrites: b.rewrites.div_ceil(4),
        new_nodes: b.new_nodes.div_ceil(4),
        fact_work: b.fact_work.div_ceil(4),
        pass_work: b.pass_work.div_ceil(4),
        mba_calls: b.mba_calls.div_ceil(4),
        mba_steps: b.mba_steps.div_ceil(4),
        eqsat_nodes: b.eqsat_nodes.div_ceil(4),
        eqsat_work: b.eqsat_work.div_ceil(4),
    }
}

impl<'a> SubProver<'a> {
    fn new(
        engine: &'a Engine,
        cfg: &'a Config,
        deadline: Option<Deadline<'a>>,
        proofs_left: usize,
    ) -> Self {
        Self {
            engine,
            cfg,
            per_call: Budget::fuel(SUB_ENGINE_FUEL).min(&quarter(cfg.simplify_budget)),
            deadline,
            proofs_left,
            bitpos_ws: crate::engine::pass::bitpos_mba::LinearWorkspace::new(),
            eq_cache: BTreeMap::new(),
            xor_cache: BTreeMap::new(),
        }
    }

    fn expired(&self) -> bool {
        self.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at)
    }

    /// Unconditionally checks whether `p == q` holds for every declared-legal assignment.
    fn prove_equal(
        &mut self,
        cx: &mut Context,
        p: u32,
        q: u32,
        fp: &Fingerprints,
        allowance: &mut Allowance,
    ) -> Result<bool, Error> {
        if p == q {
            return Ok(true);
        }
        let w = cx.wid(p);
        if w != cx.wid(q) {
            return Ok(false);
        }
        if !fp.words_compatible(p, q) {
            return Ok(false);
        }
        let key = if p < q { (p, q) } else { (q, p) };
        if let Some(&res) = self.eq_cache.get(&key) {
            return Ok(res);
        }
        if self.proofs_left == 0 || self.expired() || !charge_work(allowance, 1) {
            return Ok(false);
        }
        self.proofs_left -= 1;

        let res = if w == 1 {
            self.prove_bool_equiv_uncached(cx, p, q, false, allowance)?
        } else {
            let mut proved = false;
            let linear_work = allowance.remaining().pass_work.min(1 << 14);
            if w <= 64 && linear_work > 0 {
                let lcfg = crate::engine::pass::bitpos_mba::LinearConfig::default()
                    .with_max_work(linear_work);
                let mut work = 0u64;
                let equal = crate::engine::pass::bitpos_mba::decide_linear_equal_id(
                    cx,
                    p,
                    q,
                    None,
                    &lcfg,
                    &mut self.bitpos_ws,
                    &mut work,
                )?;
                proved = charge_work(allowance, work) && equal;
            }
            if !proved && !self.expired() {
                let eq = cx.c_cmp(CmpOp::Eq, p, q)?;
                proved = self.prove_goal_uncond(cx, eq, allowance)?;
            }
            proved
        };
        self.eq_cache.insert(key, res);
        Ok(res)
    }

    /// Unconditionally checks whether `(a ^ b) == differs` holds for every declared-legal
    /// assignment (`differs = false` means `a == b`; `differs = true` means `a == !b`).
    fn prove_bool_equiv(
        &mut self,
        cx: &mut Context,
        a: u32,
        b: u32,
        differs: bool,
        fp: &Fingerprints,
        allowance: &mut Allowance,
    ) -> Result<bool, Error> {
        if !differs && a == b {
            return Ok(true);
        }
        if differs && cx.are_bitwise_complements(a, b) {
            return Ok(true);
        }
        if let (Some(sa), Some(sb)) = (fp.bool_sig(a), fp.bool_sig(b)) {
            let expected = if differs { !sa } else { sa };
            if sb != expected {
                return Ok(false);
            }
        }
        let key = if a < b {
            (a, b, differs)
        } else {
            (b, a, differs)
        };
        if let Some(&res) = self.xor_cache.get(&key) {
            return Ok(res);
        }
        if self.proofs_left == 0 || self.expired() || !charge_work(allowance, 1) {
            return Ok(false);
        }
        self.proofs_left -= 1;

        let res = self.prove_bool_equiv_uncached(cx, a, b, differs, allowance)?;
        self.xor_cache.insert(key, res);
        Ok(res)
    }

    fn prove_bool_equiv_uncached(
        &mut self,
        cx: &mut Context,
        a: u32,
        b: u32,
        differs: bool,
        allowance: &mut Allowance,
    ) -> Result<bool, Error> {
        let goal = if differs {
            cx.c_bin(BinOp::Xor, a, b)?
        } else {
            cx.c_cmp(CmpOp::Eq, a, b)?
        };
        self.prove_goal_uncond(cx, goal, allowance)
    }

    /// Proves a 1-bit `goal` unconditionally: tries a fast bounded SAT refutation/proof probe
    /// first so unequal pairs bail out in microseconds instead of invoking the full MBA engine,
    /// then falls back to bounded `Engine::run` + demanded enumeration + full mini-SAT.
    /// Never re-enters `Question::build`.
    fn prove_goal_uncond(
        &mut self,
        cx: &mut Context,
        goal: u32,
        allowance: &mut Allowance,
    ) -> Result<bool, Error> {
        if let Some(cv) = cx.const_val(goal) {
            return Ok(!cv.is_zero());
        }
        if !self.expired() && allowance.remaining().pass_work > 0 {
            let init_words = dag_size_capped(cx, goal, SUB_SAT_MAX_WORD_NODES);
            if init_words <= SUB_SAT_MAX_WORD_NODES {
                let (max_nodes, max_vars, max_conflicts, max_props) =
                    if self.cfg.simplify_budget.node_visits >= 262_144 {
                        (32_768, 512, 16_384, 512)
                    } else {
                        (16_384, 256, 8_192, 512)
                    };
                match mini_sat_probe(
                    cx,
                    goal,
                    self.cfg,
                    allowance,
                    max_nodes,
                    max_vars,
                    max_conflicts,
                    max_props,
                )? {
                    MiniSat::Proved => return Ok(true),
                    MiniSat::Disproved => return Ok(false),
                    MiniSat::Unknown => {}
                }
            }
        }
        if self.expired() || allowance.remaining().pass_work == 0 {
            return Ok(false);
        }
        // Bounded unconditional simplification.
        let mut run = Run::default()
            .with_per_call(self.per_call)
            .with_allowance(allowance);
        if let Some(d) = self.deadline {
            run = run.with_deadline(d);
        }
        let handle = cx.handle(goal);
        let simplified = self.engine.run(cx, &[handle], run)?.roots[0].expr;
        let sid = cx.id(simplified)?;
        if let Some(cv) = cx.const_val(sid) {
            return Ok(!cv.is_zero());
        }
        if self.expired() || allowance.remaining().pass_work == 0 {
            return Ok(false);
        }
        let walk_cap = allowance.remaining().pass_work.min(65_536) as usize;
        let words = dag_size_capped(cx, sid, walk_cap);
        if !charge_work(allowance, words as u64) || words > walk_cap {
            return Ok(false);
        }
        // Small unconditional demanded-bits enumeration (handles narrow slice checks fast).
        let enum_cfg = Config::default()
            .with_early_enumeration_bits(self.cfg.early_enumeration_bits.min(10))
            .with_enumeration_work(
                self.cfg
                    .enumeration_work
                    .min(1 << 18)
                    .min(allowance.remaining().pass_work),
            );
        if let Some((out, _, word_evaluations, false)) =
            // (Ten bits are no work to share.)
            sample_words::try_early_enumerate(
                cx,
                sid,
                &[],
                None,
                &enum_cfg,
                self.deadline,
                &Threads::One,
            )
        {
            if !charge_work(allowance, word_evaluations) {
                return Ok(false);
            }
            match out {
                super::Outcome::Proved(_) => return Ok(true),
                super::Outcome::Refuted(_) => return Ok(false),
                super::Outcome::Unknown(_) => {}
            }
        }
        if words > SUB_SAT_MAX_WORD_NODES || self.expired() {
            return Ok(false);
        }
        mini_sat_valid(cx, sid, self.cfg, allowance)
    }
}

/// Candidate evaluation, AIG nodes and mini-search operations all use the shared
/// simplification pass-work account, including across calls on sibling conjuncts.
fn charge_work(allowance: &mut Allowance, units: u64) -> bool {
    let available = allowance.remaining().pass_work;
    allowance.spend(&Budget {
        pass_work: units.min(available),
        ..Budget::ZERO
    });
    units <= available
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum MiniSat {
    Proved,
    Disproved,
    Unknown,
}

/// Non-reentrant bit-blast + ANF + mini-SAT validity probe on a small unconditional 1-bit goal.
#[allow(clippy::too_many_arguments)]
fn mini_sat_probe(
    cx: &mut Context,
    goal: u32,
    cfg: &Config,
    allowance: &mut Allowance,
    max_aig: usize,
    max_conflicts: u64,
    max_propagations: u64,
    max_algebra: u64,
) -> Result<MiniSat, Error> {
    let max_nodes = max_aig
        .min(cfg.max_nodes)
        .min(allowance.remaining().pass_work.min(usize::MAX as u64) as usize);
    if max_nodes <= 1 {
        return Ok(MiniSat::Unknown);
    }
    let mut b = Blaster::new(cx, max_nodes);
    b.records = Some(lazy::Records::new(lazy::Floor::TRIAL));
    b.g.limit_nodes(max_nodes);
    b.compact_adders = true;
    let result = b.blast(goal);
    let within_budget = charge_work(allowance, b.g.len() as u64);
    let records = b.records.as_ref().is_some_and(|r| !r.is_empty());
    let lit = match result {
        Ok(bits) if within_budget && b.g.len() <= max_nodes => bits[0],
        _ => return Ok(MiniSat::Unknown),
    };
    if !b.ext_calls.is_empty() || !b.arrays.is_empty() {
        return Ok(MiniSat::Unknown);
    }
    if lit == aig::TRUE {
        return Ok(MiniSat::Proved);
    }
    if lit == aig::FALSE {
        return Ok(if records {
            MiniSat::Unknown
        } else {
            MiniSat::Disproved
        });
    }
    let algebra_work = allowance
        .remaining()
        .pass_work
        .min(cfg.algebra_work)
        .min(max_algebra);
    if algebra_work != 0 {
        let alarm = super::Alarm::SILENT;
        let (verdict, stats) = anf::decide(&b.g, lit, &b.ext_axioms, algebra_work, alarm);
        if !charge_work(allowance, stats.products) {
            return Ok(MiniSat::Unknown);
        }
        match verdict {
            anf::Verdict::Valid => return Ok(MiniSat::Proved),
            anf::Verdict::Fails(_) if !records => return Ok(MiniSat::Disproved),
            _ => {}
        }
    }
    if cfg.max_conflicts == 0
        || cfg.max_propagations == 0
        || !charge_work(allowance, b.g.len() as u64)
    {
        return Ok(MiniSat::Unknown);
    }
    let mut solver = Solver::new();
    let mut roots = Vec::with_capacity(1 + b.ext_axioms.len());
    roots.push(lit);
    roots.extend_from_slice(&b.ext_axioms);
    let mut cnf = Cnf::encode_with_xor3(&b.g, &roots, &mut solver, false, false);
    for &e in &b.ext_axioms {
        cnf.assert(e, &mut solver);
    }
    cnf.assert(lit ^ 1, &mut solver);
    let remaining = allowance.remaining().pass_work;
    let limits = Limits {
        conflicts: cfg.max_conflicts.min(max_conflicts).min(remaining),
        propagations: cfg.max_propagations.min(max_propagations).min(remaining),
    };
    let answer = solver.solve_within(limits);
    if !charge_work(allowance, solver.propagations.max(solver.conflicts)) {
        return Ok(MiniSat::Unknown);
    }
    Ok(match answer {
        Answer::Unsat => MiniSat::Proved,
        Answer::Sat(_) if !records => MiniSat::Disproved,
        Answer::Sat(_) | Answer::Unknown => MiniSat::Unknown,
    })
}

/// Non-reentrant bit-blast + ANF + mini-SAT validity check on a small unconditional 1-bit goal.
fn mini_sat_valid(
    cx: &mut Context,
    goal: u32,
    cfg: &Config,
    allowance: &mut Allowance,
) -> Result<bool, Error> {
    Ok(matches!(
        mini_sat_probe(
            cx,
            goal,
            cfg,
            allowance,
            SUB_SAT_MAX_AIG_NODES,
            SUB_SAT_MAX_CONFLICTS,
            SUB_SAT_MAX_PROPAGATIONS,
            4096,
        )?,
        MiniSat::Proved
    ))
}

/// This optional prepass precedes the question's ordinary simplification. Leave three
/// quarters of the original budget for that simplification, even when several
/// sibling conjuncts are respelled in succession.
#[allow(clippy::too_many_arguments)]
pub(super) fn before_simplification(
    cx: &mut Context,
    goal: u32,
    assumptions: Option<&Assumptions>,
    extra_facts: &[(u32, bool)],
    cfg: &Config,
    engine: &Engine,
    shared: &mut Allowance,
    deadline: Option<Deadline<'_>>,
) -> Result<u32, Error> {
    let mut proofs_left = MAX_PROOFS;
    before_simplification_with_budget(
        cx,
        goal,
        assumptions,
        extra_facts,
        cfg,
        engine,
        shared,
        deadline,
        &mut proofs_left,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn before_simplification_with_budget(
    cx: &mut Context,
    goal: u32,
    assumptions: Option<&Assumptions>,
    extra_facts: &[(u32, bool)],
    cfg: &Config,
    engine: &Engine,
    shared: &mut Allowance,
    deadline: Option<Deadline<'_>>,
    proofs_left: &mut usize,
) -> Result<u32, Error> {
    let initial = cfg.simplify_budget;
    let reserved = initial.saturating_sub(&quarter(initial));
    let mut allowance = Allowance::new(shared.remaining().saturating_sub(&reserved));
    let result = apply_with_budget(
        cx,
        goal,
        assumptions,
        extra_facts,
        cfg,
        engine,
        &mut allowance,
        deadline,
        proofs_left,
    );
    shared.spend(&allowance.spent());
    result
}

/// Rewrites `goal` by replacing BV comparisons and 1-bit guards that are unconditionally
/// equivalent (or complementary) to facts in `assumptions`/`extra_facts` or to simpler sibling
/// guards inside `goal`.
///
/// Returns `Ok(goal)` unchanged when nothing is respelled or `goal` exceeds [`MAX_NODES`].
#[allow(clippy::too_many_arguments)]
pub(super) fn apply(
    cx: &mut Context,
    goal: u32,
    assumptions: Option<&Assumptions>,
    extra_facts: &[(u32, bool)],
    cfg: &Config,
    engine: &Engine,
    allowance: &mut Allowance,
    deadline: Option<Deadline<'_>>,
) -> Result<u32, Error> {
    let mut proofs_left = MAX_PROOFS;
    apply_with_budget(
        cx,
        goal,
        assumptions,
        extra_facts,
        cfg,
        engine,
        allowance,
        deadline,
        &mut proofs_left,
    )
}

#[allow(clippy::too_many_arguments)]
fn apply_with_budget(
    cx: &mut Context,
    goal: u32,
    assumptions: Option<&Assumptions>,
    extra_facts: &[(u32, bool)],
    cfg: &Config,
    engine: &Engine,
    allowance: &mut Allowance,
    deadline: Option<Deadline<'_>>,
    proofs_left: &mut usize,
) -> Result<u32, Error> {
    if *proofs_left == 0 || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
        return Ok(goal);
    }
    let current = assumptions.map(|a| a.refreshed(cx)).transpose()?;
    if allowance.remaining().pass_work == 0 {
        return Ok(goal);
    }
    let (cmp_facts, cond_facts, direct_facts) = collect_facts(cx, current.as_deref(), extra_facts);

    // Single bounded walk of `goal` to collect comparisons and candidate 1-bit guards.
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![goal];
    let mut compares: Vec<(u32, CmpOp, u32, u32)> = Vec::new();
    let mut select_guards: Vec<u32> = Vec::new();
    let mut cond_candidates: Vec<u32> = Vec::new();
    while let Some(id) = stack.pop() {
        if seen.contains_key(&id) {
            continue;
        }
        if seen.len() >= MAX_NODES {
            return Ok(goal);
        }
        seen.insert(id, ());
        let n = cx.node(id);
        match n.op {
            OpCode::Select => {
                let c = n.a;
                if cx.wid(c) == 1 && !matches!(cx.node(c).op, OpCode::Const | OpCode::Sym) {
                    select_guards.push(c);
                    if !direct_facts.contains_key(&c) {
                        cond_candidates.push(c);
                    }
                }
            }
            OpCode::Zext | OpCode::Sext => {
                if cx.wid(n.a) == 1
                    && !matches!(cx.node(n.a).op, OpCode::Const | OpCode::Sym)
                    && is_compound_condition(cx, n.a)
                {
                    select_guards.push(n.a);
                    if !direct_facts.contains_key(&n.a) {
                        cond_candidates.push(n.a);
                    }
                }
            }
            other => {
                if let Some(op) = other.as_cmp()
                    && !direct_facts.contains_key(&id)
                {
                    compares.push((id, op, n.a, n.b));
                }
            }
        }
        for c in n.children() {
            if !seen.contains_key(&c) {
                stack.push(c);
            }
        }
    }
    // Also collect non-trivial compound 1-bit conditions along the top boolean spine of `goal`
    // (for Pass B when `goal` is a boolean formula containing a respelled condition directly).
    if !cond_facts.is_empty() && cx.wid(goal) == 1 {
        let mut spine_seen: IdMap<u32, ()> = IdMap::default();
        let mut spine: Vec<(u32, u8)> = vec![(goal, 0)];
        while let Some((id, depth)) = spine.pop() {
            if depth > 8 || spine_seen.contains_key(&id) {
                continue;
            }
            spine_seen.insert(id, ());
            if !direct_facts.contains_key(&id) && is_compound_condition(cx, id) {
                cond_candidates.push(id);
            }
            let n = cx.node(id);
            match n.op {
                OpCode::Not => spine.push((n.a, depth + 1)),
                OpCode::And | OpCode::Or | OpCode::Xor => {
                    spine.push((n.a, depth + 1));
                    spine.push((n.b, depth + 1));
                }
                _ => {}
            }
        }
    }

    select_guards.sort_unstable();
    select_guards.dedup();
    select_guards.truncate(MAX_GUARDS);
    cond_candidates.sort_unstable();
    cond_candidates.dedup();
    cond_candidates.truncate(MAX_GUARDS);
    compares.sort_unstable_by_key(|c| c.0);

    let has_pass_a = !cmp_facts.is_empty() && !compares.is_empty();
    let has_pass_b = !cond_facts.is_empty() && !cond_candidates.is_empty();
    let has_pass_c = select_guards.len() >= 2;
    if !has_pass_a && !has_pass_b && !has_pass_c {
        return Ok(goal);
    }

    // Build shared 8-point declared-legal fingerprints over `goal` + all fact roots.
    let mut fp_roots = Vec::with_capacity(1 + cmp_facts.len() * 2 + cond_facts.len());
    fp_roots.push(goal);
    for &(fa, fb, _) in &cmp_facts {
        fp_roots.push(fa);
        fp_roots.push(fb);
    }
    for &(f, _) in &cond_facts {
        fp_roots.push(f);
    }
    let fp_limit =
        (allowance.remaining().pass_work / SAMPLES as u64).min((MAX_NODES * 2) as u64) as usize;
    if fp_limit == 0 {
        return Ok(goal);
    }
    let Some(fp) = Fingerprints::build(cx, &fp_roots, fp_limit) else {
        // The prefilter could not inspect the whole candidate. Missing samples
        // must not turn a tight budget into extra speculative proof attempts.
        charge_work(allowance, fp_limit as u64);
        return Ok(goal);
    };
    charge_work(allowance, fp.vals.len() as u64 * SAMPLES as u64);

    let mut prover = SubProver::new(engine, cfg, deadline, *proofs_left);
    let mut repl: IdMap<u32, u32> = IdMap::default();
    let mut const_true: Option<u32> = None;
    let mut const_false: Option<u32> = None;
    let mut get_bool = |cx: &mut Context, v: bool| -> Result<u32, Error> {
        if v {
            match const_true {
                Some(id) => Ok(id),
                None => {
                    let id = cx.mk_const_u64(1, 1)?;
                    const_true = Some(id);
                    Ok(id)
                }
            }
        } else {
            match const_false {
                Some(id) => Ok(id),
                None => {
                    let id = cx.mk_const_u64(1, 0)?;
                    const_false = Some(id);
                    Ok(id)
                }
            }
        }
    };

    // Pass A: BV comparisons differing from an assumed relation in one operand.
    if has_pass_a {
        'cmps: for (id, op, a, b) in compares {
            if prover.proofs_left == 0 || prover.expired() {
                break;
            }
            for &(fa, fb, wmask) in &cmp_facts {
                if !charge_work(allowance, 1) {
                    break 'cmps;
                }
                // Same orientation: (a, b) vs (fa, fb).
                if let Some(val) = worlds::decide(wmask, op) {
                    let pair = if a == fa && b != fb {
                        Some((b, fb))
                    } else if b == fb && a != fa {
                        Some((a, fa))
                    } else {
                        None
                    };
                    if let Some((p, q)) = pair
                        && prover.prove_equal(cx, p, q, &fp, allowance)?
                    {
                        let k = get_bool(cx, val)?;
                        repl.insert(id, k);
                        continue 'cmps;
                    }
                }
                // Swapped orientation: (a, b) vs (fb, fa).
                if let Some(val) = worlds::decide(worlds::swap(wmask), op) {
                    let pair = if a == fb && b != fa {
                        Some((b, fa))
                    } else if b == fa && a != fb {
                        Some((a, fb))
                    } else {
                        None
                    };
                    if let Some((p, q)) = pair
                        && prover.prove_equal(cx, p, q, &fp, allowance)?
                    {
                        let k = get_bool(cx, val)?;
                        repl.insert(id, k);
                        continue 'cmps;
                    }
                }
            }
        }
    }

    // Pass B: Compound 1-bit assumption conditions matching guards inside `goal`.
    if has_pass_b && prover.proofs_left > 0 && !prover.expired() {
        'cands: for c in cond_candidates {
            if repl.contains_key(&c) {
                continue;
            }
            if prover.proofs_left == 0 || prover.expired() {
                break;
            }
            let c_sig = fp.bool_sig(c);
            for &(f, val) in &cond_facts {
                if !charge_work(allowance, 1) {
                    break 'cands;
                }
                if c == f || !fp.shares_symbol(c, f) {
                    continue;
                }
                let polarities: [Option<bool>; 2] = match (c_sig, fp.bool_sig(f)) {
                    (Some(sc), Some(sf)) => {
                        if (sc == 0 || sc == 0xff)
                            && (sf == 0 || sf == 0xff)
                            && !fp.same_sparse_bloom(c, f)
                        {
                            continue;
                        }
                        if sc == sf {
                            [Some(false), None]
                        } else if sc == !sf {
                            [Some(true), None]
                        } else {
                            continue;
                        }
                    }
                    _ => [Some(false), Some(true)],
                };
                for differs in polarities.into_iter().flatten() {
                    if disjoint_symbol_eqs(cx, c, f, differs) {
                        continue;
                    }
                    if prover.prove_bool_equiv(cx, c, f, differs, &fp, allowance)? {
                        let k = get_bool(cx, val ^ differs)?;
                        repl.insert(c, k);
                        continue 'cands;
                    }
                }
            }
        }
    }

    // Pass C: Unify equivalent or complementary sibling `select` / 1-bit extension guards
    // inside `goal`. Order by `(dag_size, id)` so the smallest spelling is the canonical rep.
    if has_pass_c && prover.proofs_left > 0 && !prover.expired() {
        let mut ordered: Vec<(u32, u32)> = select_guards
            .into_iter()
            .filter(|g| !repl.contains_key(g))
            .map(|g| (fp.dag_size(g), g))
            .collect();
        ordered.sort_unstable();

        // Group by canonical 8-bit signature `min(sig, !sig)` so only signature-compatible
        // guards are compared.
        let mut buckets: BTreeMap<u8, Vec<(u32, u8)>> = BTreeMap::new();
        'guards: for (sz, g) in ordered {
            if prover.proofs_left == 0 || prover.expired() {
                break;
            }
            let Some(sig) = fp.bool_sig(g) else {
                continue;
            };
            let canon = sig.min(!sig);
            let reps = buckets.entry(canon).or_default();
            let mut matched: Option<(u32, bool)> = None;
            for &(rep, rep_sig) in reps.iter() {
                if !charge_work(allowance, 1) {
                    break 'guards;
                }
                if !fp.shares_symbol(rep, g) {
                    continue;
                }
                // Avoid wasting proofs on pairs of tiny unrelated comparisons (`a == 0` vs `b == 0`).
                if sz < 6 && fp.dag_size(rep) < 6 {
                    continue;
                }
                if (sig == 0 || sig == 0xff)
                    && (rep_sig == 0 || rep_sig == 0xff)
                    && !fp.same_sparse_bloom(rep, g)
                {
                    continue;
                }
                let differs = sig != rep_sig;
                if disjoint_symbol_eqs(cx, rep, g, differs) {
                    continue;
                }
                if prover.prove_bool_equiv(cx, rep, g, differs, &fp, allowance)? {
                    matched = Some((rep, differs));
                    break;
                }
            }
            if let Some((rep, differs)) = matched {
                let target = if differs {
                    cx.c_un(UnOp::Not, rep)?
                } else {
                    rep
                };
                if target != g {
                    repl.insert(g, target);
                }
            } else if reps.len() < MAX_REPS_PER_BUCKET {
                reps.push((g, sig));
            }
        }
    }

    *proofs_left = prover.proofs_left;
    if repl.is_empty() {
        return Ok(goal);
    }
    Ok(cx.substitute_ids(&[goal], &repl)?[0])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Width;

    #[test]
    fn division_gate_budget_in_respell_uses_the_shared_account() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W128).unwrap();
        let y = cx.symbol("y", Width::W128).unwrap();
        let z = cx.symbol("z", Width::W128).unwrap();
        let q = cx.udiv(x, y).unwrap();
        let rem = cx.urem(x, y).unwrap();
        let aligned = cx.sub(x, rem).unwrap();
        let q2 = cx.udiv(aligned, y).unwrap();
        let condition = cx.eq(z, q2).unwrap();
        let equivalent = cx.eq(z, q).unwrap();
        let mut facts = Assumptions::new();
        facts.assume_true(&mut cx, equivalent).unwrap();
        let no_fuel = Config::default().with_simplify_fuel(0);
        assert_eq!(
            super::super::respell(&mut cx, condition, &facts, &no_fuel).unwrap(),
            condition
        );

        let cfg = Config::default();
        let true_id = cx.bool(true).unwrap().index();
        let mut allowance = Allowance::new(Budget {
            pass_work: 500,
            ..Budget::ZERO
        });
        assert!(!mini_sat_valid(&mut cx, condition.index(), &cfg, &mut allowance).unwrap());
        assert_eq!(allowance.spent().pass_work, 500);
        // The same account carries into the next candidate even for a trivial circuit.
        assert!(!mini_sat_valid(&mut cx, true_id, &cfg, &mut allowance).unwrap());
        let mut fresh = Allowance::new(Budget::fuel(16));
        assert!(mini_sat_valid(&mut cx, true_id, &cfg, &mut fresh).unwrap());
        let before = fresh.spent();
        assert!(!mini_sat_valid(&mut cx, true_id, &cfg.with_max_nodes(1), &mut fresh).unwrap());
        assert_eq!(fresh.spent(), before);
    }

    #[test]
    fn mini_sat_probe_abstracts_heavy_ops_without_false_disproof() -> Result<(), Error> {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W64)?;
        let y = cx.symbol("y", Width::W64)?;
        let z = cx.symbol("z", Width::W64)?;
        let d = cx.udiv(x, y)?;
        let one = cx.constant_u128(Width::W64, 1)?;
        let lhs = cx.bin(BinOp::Xor, d, z)?;
        let rhs = cx.bin(BinOp::Xor, z, d)?;
        let valid_id = cx.eq(lhs, rhs)?.index();
        let cfg = Config::default();
        let mut a1 = Allowance::new(Budget::fuel(65_536));
        assert_eq!(
            mini_sat_probe(&mut cx, valid_id, &cfg, &mut a1, 32_768, 512, 16_384, 512)?,
            MiniSat::Proved
        );
        // `udiv(x, x | 1) <=u 1` holds for all `x`, so abstracting `udiv` makes the
        // uninterpreted relaxation SAT; `mini_sat_probe` must return Unknown, never Disproved.
        let denom = cx.bin(BinOp::Or, x, one)?;
        let q_bounded = cx.udiv(x, denom)?;
        let prop = cx.cmp(CmpOp::Ule, q_bounded, one)?.index();
        let mut a2 = Allowance::new(Budget::fuel(65_536));
        assert_eq!(
            mini_sat_probe(&mut cx, prop, &cfg, &mut a2, 32_768, 512, 16_384, 512)?,
            MiniSat::Unknown
        );
        Ok(())
    }
}
