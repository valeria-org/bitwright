//! Full-width and complement relations across widths `1..=512` in a settled DAG.
//!
//! Candidate pairs are nominated by deterministic sample buckets (favoring representatives already
//! kept alive by other roots in multi-root runs, then smaller trees in `Context::order`), and
//! discharged through a tiered proof ladder:
//! 1. Bit-provenance (`shuffle::decide_cmp_by_bits`),
//! 2. Ring polynomials with slice/mask refinement (`poly::equal`),
//! 3. Bitwise truth tables (`bitwise::equal`),
//! 4. Linear MBA corner signatures (`linear_mba::equal`),
//! 5. Non-destructive integer-floor forms (`words::prove_equal`),
//! 6. Bounded circuit equivalence (`circuit_equality`), caching refutations so refuted pairs are
//!    never re-queried across rounds.

use super::{Fin, PassKind, Runner, Step, Stop, finish};
use crate::BitVec;
use crate::engine::Sharing;
use crate::engine::budget::Counter;
use crate::engine::dispatch::bit;
use crate::engine::oracle::{EqualityCaps, EqualityVerdict};
use crate::expr::{Context, OpCode};
use crate::hash::{IdMap, combine};
use crate::ops::{CmpOp, UnOp};

const VIEWS: u128 =
    bit(OpCode::Extract) | bit(OpCode::Zext) | bit(OpCode::Sext) | bit(OpCode::Concat);
const DIV_REM: u128 = bit(OpCode::UDiv) | bit(OpCode::URem) | bit(OpCode::SDiv) | bit(OpCode::SRem);
const MIN_CAP: u64 = 256;
pub(super) const LANES: usize = 8;

fn hash_bv(v: &BitVec) -> u64 {
    v.limbs()
        .iter()
        .fold(u64::from(v.width().bits()), |h, &w| combine(h, w))
}

fn view_point(seed: u64, w: crate::Width, k: usize) -> BitVec {
    match k {
        0 => BitVec::zero(w),
        1 => BitVec::ones(w),
        _ => {
            let mut x = seed ^ (k as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let mut limbs = [0u64; 8];
            for slot in &mut limbs {
                x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = x;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                *slot = z ^ (z >> 31);
            }
            BitVec::wrapping_from_limbs(w, &limbs)
        }
    }
}

/// Evaluates deterministic `BitVec` signatures across `order` at widths `1..=512` into
/// `r.demanded.view_sigs`, charging only `Counter::PassWork` for newly evaluated nodes (never
/// `Counter::NodeVisits`, preserving phase-memoized visit counts).
pub(super) fn eval_sigs(r: &mut Runner<'_, '_>, cx: &Context, order: &[u32]) -> Result<(), Stop> {
    let mut fresh = 0u64;
    for &i in order {
        if !r.demanded.view_sigs.contains_key(&i) {
            fresh += 1;
        }
    }
    if fresh == 0 {
        return Ok(());
    }
    r.meter.charge(Counter::PassWork, fresh * LANES as u64)?;
    for &i in order {
        if r.demanded.view_sigs.contains_key(&i) {
            continue;
        }
        let op = cx.node(i).op;
        if op.is_array_sort() {
            continue;
        }
        let seed = cx.meta[i as usize].shash;
        let declared = cx.declared_at(i);
        let w = cx.width_of(i);
        if op.is_arr() {
            let mut vals = [BitVec::zero(w); LANES];
            for (k, out) in vals.iter_mut().enumerate() {
                *out = view_point(seed, w, k);
            }
            r.demanded.view_sigs.insert(i, vals);
            continue;
        }
        let mut kids: [(u32, Option<[BitVec; LANES]>); 3] = [(u32::MAX, None); 3];
        for (slot, c) in cx.node(i).children().enumerate() {
            kids[slot] = (c, r.demanded.view_sigs.get(&c).copied());
        }
        let mut vals = [BitVec::zero(w); LANES];
        for (k, out) in vals.iter_mut().enumerate() {
            let at = |j: u32| -> BitVec {
                for &(cid, ref opt) in &kids {
                    if cid == j
                        && let Some(arr) = opt
                    {
                        return arr[k];
                    }
                }
                r.demanded
                    .view_sigs
                    .get(&j)
                    .map_or_else(|| BitVec::zero(cx.width_of(j)), |arr| arr[k])
            };
            let sym = |_: &crate::SymbolKey, sw: crate::Width| {
                let v = view_point(seed, sw, k);
                Some(declared.map_or(v, |d| d.fit(&v)))
            };
            *out = cx.eval_node(i, at, sym).map_err(Stop::Error)?;
        }
        r.demanded.view_sigs.insert(i, vals);
    }
    Ok(())
}

/// Tiered full-width equality prover across widths `1..=512`.
/// Positive answers are cached with their `Fin` reliance; refuted pairs are cached in
/// `view_refuted` so later sweeps skip them immediately.
pub(super) fn prove_pair(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    remaining: &mut u8,
) -> Result<Option<Fin>, Stop> {
    if a == b {
        return Ok(Some(Fin::FINAL));
    }
    if cx.wid(a) != cx.wid(b) {
        return Ok(None);
    }
    let key = (a.min(b), a.max(b));
    let all = BitVec::ones(cx.width_of(a));
    if let Some((diff, fin)) = super::relations::xor_on(r, cx, a, b, &all)? {
        return Ok(diff.is_zero().then_some(fin));
    }
    if r.demanded.view_refuted.contains_key(&key) {
        return Ok(None);
    }
    let (ma, mb) = (cx.meta[a as usize], cx.meta[b as usize]);
    let ops = ma.ops | mb.ops;
    if ops >= bit(OpCode::Ext1o0) {
        return Ok(None);
    }

    // Tier 1: Bit-provenance (`1..=512`).
    match super::shuffle::decide_cmp_by_bits(r, cx, CmpOp::Eq, a, b)? {
        Some(true) => {
            r.relations.record(a, b, all, Fin::FINAL);
            return Ok(Some(Fin::FINAL));
        }
        Some(false) => {
            r.demanded.view_refuted.insert(key, ());
            return Ok(None);
        }
        None => {}
    }

    // Tier 2: Ring polynomials + slice/mask basis refinement (`1..=512`).
    if super::poly::equal(r, cx, a, b)? {
        r.relations.record(a, b, all, Fin::FINAL);
        return Ok(Some(Fin::FINAL));
    }

    // Tier 3: Bitwise truth tables (`1..=512`).
    match super::bitwise::equal(r, cx, a, b)? {
        (Some(true), fin) => {
            r.relations.record(a, b, all, fin);
            return Ok(Some(fin));
        }
        (Some(false), fin) if fin.rel.is_none() => {
            r.demanded.view_refuted.insert(key, ());
            return Ok(None);
        }
        _ => {}
    }

    // Tier 4: Linear MBA corner signatures (`1..=512`).
    if super::linear_mba::equal(r, cx, a, b)? {
        r.relations.record(a, b, all, Fin::FINAL);
        return Ok(Some(Fin::FINAL));
    }

    // Tier 5: Non-destructive Z-floor (`words`) lens (`1..=128`).
    let lens_cap = (r.meter.limit.pass_work / 16)
        .saturating_sub(r.demanded.lens_work)
        .min(super::words::LENS_WORK);
    if lens_cap >= 1024 {
        let before_pw = r.meter.spent.pass_work;
        let res = super::words::prove_equal_within(r, cx, a, b, cx.wid(a), lens_cap)?;
        r.demanded.lens_work = r
            .demanded
            .lens_work
            .saturating_add(r.meter.spent.pass_work.saturating_sub(before_pw));
        if let Some(fin) = res {
            r.relations.record(a, b, all, fin);
            return Ok(Some(fin));
        }
    }

    // Tier 6: Bounded circuit equality (`1..=512`), reserved for mixed-width view expressions
    // within the small-tree region cap so large multiplier/limb DAGs stay with `Phase::Words`.
    if ops & VIEWS == 0 || ma.tree.saturating_add(mb.tree) > 48.min(r.inner.strategy.max_region) {
        return Ok(None);
    }
    let left = r.meter.left_in(|b| b.pass_work);
    let allowance = (r.meter.limit.pass_work / 32).saturating_sub(r.demanded.view_work);
    let cap = (allowance / 2).min(left / 24).min(1 << 16);
    if *remaining == 0 || cap < MIN_CAP {
        return Ok(None);
    }
    *remaining -= 1;
    r.meter.deadline_now()?;
    let mut scratch = Context::new();
    let terms = if ops & DIV_REM != 0 {
        let mut pre: Vec<(u32, u32)> = Vec::new();
        let mut seen: crate::hash::IdMap<u32, ()> = crate::hash::IdMap::default();
        let mut stack = vec![a, b];
        let mut tag = 0u32;
        while let Some(i) = stack.pop() {
            if seen.insert(i, ()).is_some() {
                continue;
            }
            let node = cx.node(i);
            if matches!(
                node.op,
                OpCode::UDiv | OpCode::URem | OpCode::SDiv | OpCode::SRem
            ) && node.width > 8
            {
                let mut key = crate::SymbolKey::from(format!("__bw_view_{tag}"));
                while cx.find_symbol(&key).is_some() {
                    tag += 1;
                    key = crate::SymbolKey::from(format!("__bw_view_{tag}"));
                }
                tag += 1;
                let sym = scratch.symbol(key, cx.width_of(i)).map_err(Stop::Error)?;
                let sym_id = scratch.id(sym).map_err(Stop::Error)?;
                pre.push((i, sym_id));
                continue;
            }
            stack.extend(node.children());
        }
        scratch
            .import_mapped(cx, &[cx.handle(a), cx.handle(b)], &pre)
            .map_err(Stop::Error)?
    } else {
        scratch
            .import(cx, &[cx.handle(a), cx.handle(b)])
            .map_err(Stop::Error)?
    };
    let caps = EqualityCaps {
        samples: 0,
        max_nodes: cap as usize,
        max_propagations: cap,
    };
    let proof =
        crate::circuit_equality()(&mut scratch, terms[0], terms[1], &caps).map_err(Stop::Error)?;
    let cost = (proof.nodes as u64).saturating_add(proof.propagations);
    r.demanded.view_work = r.demanded.view_work.saturating_add(cost);
    r.meter.charge(Counter::PassWork, cost.min(left))?;
    match proof.verdict {
        EqualityVerdict::Proved => {
            r.relations.record(a, b, all, Fin::FINAL);
            Ok(Some(Fin::FINAL))
        }
        EqualityVerdict::Refuted | EqualityVerdict::Budget => {
            r.demanded.view_refuted.insert(key, ());
            Ok(None)
        }
        EqualityVerdict::Unknown => Ok(None),
    }
}

/// Existing view nomination is capped. When the complete sibling set is
/// larger, preserve the original DFS prefix rather than changing tie breaks.
const PIN_LIMIT: u32 = 4096;

/// View candidates prefer terms kept by another output. The live use
/// count already walks precisely these nodes, ignoring memo aliases.
/// If it has not run, build its bounded fallback only on the first query.
#[derive(Default)]
pub(super) struct Pinned(Option<IdMap<u32, ()>>);

impl Pinned {
    pub(super) fn contains(&mut self, r: &Runner<'_, '_>, cx: &Context, id: u32) -> bool {
        if r.inner.strategy.sharing != Sharing::Roots || r.life.live_roots.len() <= 1 {
            return false;
        }
        if let Some(reach) = r.life.live.others.exact_reach(r.active, PIN_LIMIT) {
            return reach.contains(id);
        }
        self.0
            .get_or_insert_with(|| other_roots_reach(r, cx))
            .contains_key(&id)
    }
}

fn other_roots_reach(r: &Runner<'_, '_>, cx: &Context) -> IdMap<u32, ()> {
    let mut reach = IdMap::default();
    let mut stack: Vec<u32> = r
        .life
        .live_roots
        .iter()
        .enumerate()
        .filter_map(|(idx, &rt)| (idx != r.active).then_some(rt))
        .collect();
    while let Some(i) = stack.pop() {
        if reach.len() >= PIN_LIMIT as usize || reach.insert(i, ()).is_some() {
            continue;
        }
        stack.extend(cx.node(i).children());
    }
    reach
}

// Each bit of the result describes the value at a full-word assignment
// of zeros and ones. At each position a symbol chooses
// zero or all ones. The sparse choice often exposes distinct tests for
// all-zero fields that agree on ordinary dense input words.
fn endpoints(cx: &Context, i: u32, left: &mut u32) -> Option<u64> {
    *left = left.checked_sub(1)?;
    let n = cx.node(i);
    Some(match n.op {
        OpCode::Sym if cx.declared_at(i).is_none() => {
            let h = cx.meta[i as usize].shash;
            h & h.rotate_left(31)
        }
        OpCode::Const => {
            let v = cx.const_val(i)?;
            if v.is_zero() {
                0
            } else if v.is_ones() {
                u64::MAX
            } else {
                return None;
            }
        }
        OpCode::Extract | OpCode::Sext => endpoints(cx, n.a, left)?,
        OpCode::Not => !endpoints(cx, n.a, left)?,
        OpCode::And => endpoints(cx, n.a, left)? & endpoints(cx, n.b, left)?,
        OpCode::Or => endpoints(cx, n.a, left)? | endpoints(cx, n.b, left)?,
        OpCode::Xor | OpCode::Ne => endpoints(cx, n.a, left)? ^ endpoints(cx, n.b, left)?,
        OpCode::Eq => !(endpoints(cx, n.a, left)? ^ endpoints(cx, n.b, left)?),
        _ => return None,
    })
}

/// At a settled root (`1..=512` bits), discover and merge full-word and bitwise-complement
/// equivalences across the DAG.
pub(super) fn merge(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
    remaining: &mut u8,
) -> Result<Option<(u32, Fin)>, Stop> {
    let meta = cx.meta[root as usize];
    let limit = 64.min(r.inner.strategy.max_region);
    if meta.height > limit
        || meta.ops >= bit(OpCode::Ext1o0)
        || r.meter.left_in(|b| b.pass_work) < 16 * MIN_CAP
    {
        return Ok(None);
    }
    let size = cx
        .dag_size(&[cx.handle(root)], limit)
        .map_err(Stop::Error)?;
    let crate::expr::Bounded::Exact(size) = size else {
        r.meter.charge(Counter::PassWork, u64::from(limit) + 1)?;
        return Ok(None);
    };
    r.meter.charge(Counter::PassWork, u64::from(size) * 2)?;
    let order = cx.post_order_ids(&[root]);
    eval_sigs(r, cx, &order)?;
    let mut pinned = Pinned::default();
    let mut by_size = order.clone();
    by_size.sort_by(|&a, &b| {
        let pa = !pinned.contains(r, cx, a);
        let pb = !pinned.contains(r, cx, b);
        pa.cmp(&pb)
            .then_with(|| cx.meta[a as usize].tree.cmp(&cx.meta[b as usize].tree))
            .then_with(|| cx.order(a, b))
    });
    let mut pairs: Vec<(u32, u32, bool)> = Vec::new();
    let mut buckets: IdMap<(u16, u64, u64), Vec<u32>> = IdMap::default();
    for b in by_size {
        let values = r.demanded.view_sigs[&b];
        // Skip nodes that appear constant across all lanes (handled by constant sweeps, and
        // point-equalities `x == c` at wide widths evaluate to `0` at every random point).
        if values.iter().all(|v| *v == values[0]) {
            continue;
        }
        let w = cx.wid(b);
        let key = (w, hash_bv(&values[2]), hash_bv(&values[3]));
        if cx.node(b).op.arity() != 0 {
            if let Some(bucket) = buckets.get(&key) {
                r.meter.charge(Counter::PassWork, 1 + bucket.len() as u64)?;
                for &a in bucket {
                    if r.demanded.view_sigs[&a] == values {
                        pairs.push((a, b, false));
                    }
                }
            }
            if w > 1 && cx.node(b).op != OpCode::Not {
                let comp2 = BitVec::un_unchecked(UnOp::Not, &values[2]);
                let comp3 = BitVec::un_unchecked(UnOp::Not, &values[3]);
                let comp_key = (w, hash_bv(&comp2), hash_bv(&comp3));
                if let Some(bucket) = buckets.get(&comp_key) {
                    for &a in bucket {
                        if cx.meta[a as usize].tree.saturating_add(1) <= cx.meta[b as usize].tree
                            && r.demanded.view_sigs[&a]
                                .iter()
                                .zip(values.iter())
                                .all(|(va, vb)| BitVec::un_unchecked(UnOp::Not, va) == *vb)
                        {
                            pairs.push((a, b, true));
                        }
                    }
                }
            }
        }
        let bucket = buckets.entry(key).or_default();
        if bucket.len() < 4 {
            bucket.push(b);
        }
    }
    let before = cx.len() as u32;
    let root_vals = r.demanded.view_sigs[&root];
    if meta.ops & VIEWS != 0 && cx.wid(root) == 1 && root_vals.iter().all(|v| *v == root_vals[0]) {
        let v = root_vals[0];
        let c = r.build(cx, |cx| cx.mk_const(&v))?;
        pairs.push((c, root, false));
    }
    let mut reps: IdMap<u32, u32> = IdMap::default();
    let mut merge_fin = Fin::FINAL;
    // A declaration can restrict which assignments are legal. Keep the
    // normal proof path and work budget in any such context.
    let screen = meta.ops & VIEWS != 0 && cx.declaration_revision == 0;
    for (a, b, is_comp) in pairs {
        if reps.contains_key(&b)
            || (!is_comp
                && cx.is_const(a)
                && r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(b))))
        {
            continue;
        }
        // A disagreement discards one candidate. Agreement never
        // authorizes a merge and all six proof tiers remain available.
        if screen && !is_comp && cx.wid(a) == 1 {
            const LIMIT: u32 = 48;
            let mut left = LIMIT;
            let differs = endpoints(cx, a, &mut left)
                .is_some_and(|x| endpoints(cx, b, &mut left).is_some_and(|y| x != y));
            r.meter.charge(Counter::PassWork, u64::from(LIMIT - left))?;
            if differs {
                continue;
            }
        }
        let mark = cx.len() as u32;
        let cand_a = if is_comp {
            r.build(cx, |cx| cx.c_un(UnOp::Not, a))?
        } else {
            a
        };
        if let Some(pf) = prove_pair(r, cx, cand_a, b, remaining)? {
            if is_comp {
                let all = BitVec::ones(cx.width_of(a));
                r.relations.link(a, b, all, all, pf);
            }
            merge_fin = merge_fin.and(pf);
            reps.insert(b, cand_a);
            if b == root {
                break;
            }
        } else if is_comp {
            super::discard(r, cx, mark);
        }
    }
    if reps.is_empty() {
        super::discard(r, cx, before);
        return Ok(None);
    }
    for i in order {
        if reps.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        let mut kids = [node.a, node.b, node.c];
        let mut changed = false;
        for child in kids.iter_mut().take(node.op.arity()) {
            if let Some(&e) = reps.get(child) {
                changed |= e != *child;
                *child = e;
            }
        }
        if changed {
            let e = r.build(cx, |cx| cx.rebuild(i, kids))?;
            reps.insert(i, e);
        }
    }
    if let Some(&e) = reps.get(&root)
        && !(cx.is_const(e) && r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(root))))
    {
        super::discard_but(r, cx, before, e);
        if let Step::To(e, f) = finish(r, cx, PassKind::Demanded, root, e, before, &[], merge_fin)?
        {
            return Ok(Some((e, f)));
        }
    } else {
        super::discard(r, cx, before);
    }
    Ok(None)
}

#[cfg(test)]
mod endpoint_tests {
    use super::*;
    use crate::{KnownBits, SymbolKey, Width};
    use std::collections::BTreeMap;

    #[test]
    fn packed_endpoints_follow_symbol_keys_and_declarations() {
        let mut cx = Context::new();
        let w = Width::new(65).unwrap();
        let keys = [SymbolKey::from(0u64), SymbolKey::from("#0")];
        let x = cx.symbol(keys[0].clone(), w).unwrap();
        let y = cx.symbol(keys[1].clone(), w).unwrap();
        let low = cx.trunc(x, Width::W8).unwrap();
        let wide = cx.sext(low, w).unwrap();
        let eq = cx.cmp(CmpOp::Eq, wide, y).unwrap();
        let id = cx.id(eq).unwrap();
        let packed = endpoints(&cx, id, &mut 48).unwrap();
        for lane in 0..64 {
            let env: BTreeMap<_, _> = [x, y]
                .iter()
                .zip(&keys)
                .map(|(&e, key)| {
                    let h = cx.structural_hash(e).unwrap();
                    let v = if (h & h.rotate_left(31)) >> lane & 1 == 0 {
                        BitVec::zero(w)
                    } else {
                        BitVec::ones(w)
                    };
                    (key.clone(), v)
                })
                .collect();
            let value = cx.eval(&[eq], &env).unwrap()[0];
            assert_eq!(packed >> lane & 1, value.to_u64().unwrap());
        }
        let mut left = 1;
        assert_eq!(endpoints(&cx, id, &mut left), None);
        assert_eq!(left, 0);
        cx.declare_known(x, KnownBits::constant(&BitVec::one(w)))
            .unwrap();
        assert_eq!(endpoints(&cx, id, &mut 48), None);
        cx.declare_known(x, KnownBits::unknown(w)).unwrap();
        assert_eq!(endpoints(&cx, id, &mut 48), Some(packed));
    }

    #[test]
    fn zero_fields_can_disagree_despite_dense_samples() {
        let mut cx = Context::new();
        let w = Width::W64;
        let x = cx.symbol("x", w).unwrap();
        let y = cx.symbol("y", w).unwrap();
        let zero = cx.zero(Width::W32).unwrap();
        let mut field = |word, offset| {
            let lo = cx.extract(word, offset, Width::W32).unwrap();
            cx.cmp(CmpOp::Eq, lo, zero).unwrap()
        };
        let a = field(x, 0);
        let b = field(y, 0);
        let hi = field(x, 32);
        let sig = |e| endpoints(&cx, cx.id(e).unwrap(), &mut 48).unwrap();
        assert_ne!(sig(a), sig(b));
        // Every endpoint gives the same answer on both halves of a word.
        // Agreement must still take the normal proof path.
        assert_eq!(sig(a), sig(hi));
        let root = cx.bin(crate::BinOp::And, a, hi).unwrap();
        let out = crate::engine::Engine::standard()
            .simplify(&mut cx, root)
            .unwrap()
            .expr;
        for value in [0, 1, 1u64 << 32, u64::MAX] {
            let env = BTreeMap::from([(SymbolKey::from("x"), BitVec::wrapping_from_u64(w, value))]);
            let result = cx.eval(&[out], &env).unwrap()[0];
            assert_eq!(result.is_zero(), value != 0);
        }
    }
}
