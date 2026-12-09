//! Word-level propagation-based local search (Bitwuzla `prop`-style engine) over `1..=512`-bit
//! bit-vectors, IEEE-754 floating-point operators, and invertible extension operations.
//!
//! Instead of bit-blasting wide arithmetic/division/shift/FP formulas to CNF, this engine walks
//! downward from an unsatisfied 1-bit root choosing exact inverse values (`inv`) or consistent
//! values (`cons`) at each operator, propagates the resulting leaf assignment upward through an
//! incremental topological DAG with early cutoff, and verifies any satisfying model independently
//! before returning it.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::engine::Deadline;
use crate::error::Error;
use crate::expr::{Context, Expr, OpCode};
use crate::facts::KnownBits;
use crate::facts::known::{
    bv_and, bv_lshr, bv_not, bv_or, bv_shl, bv_xor, count_ones, high_mask, leading_zeros, low_mask,
    trailing_zeros,
};
use crate::fp::{FpFormat, FpOp, FpTest};
use crate::hash::IdMap;
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, SymbolKey, Width};

use super::{Model, Unknown};

const MAX_PROP_NODES: usize = 65_536;
const MAX_WALK_DEPTH: usize = 512;

/// Budget for one propagation local-search run.
#[derive(Copy, Clone, Debug)]
pub(crate) struct PropBudget {
    /// Maximum propagation moves (leaf updates).
    pub(crate) max_moves: u32,
    /// Maximum incremental node re-evaluations across the entire search.
    pub(crate) max_updates: u64,
}

impl PropBudget {
    pub(crate) fn moves(max_moves: u32) -> Self {
        Self {
            max_moves,
            max_updates: u64::from(max_moves).saturating_mul(256).max(32_768),
        }
    }
}

/// Deterministic SplitMix64 PRNG.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[inline]
    fn usize_below(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }

    #[inline]
    fn coin(&mut self) -> bool {
        (self.next_u64() & 1) != 0
    }

    fn random_bv(&mut self, w: Width) -> BitVec {
        let mut limbs = [0u64; 8];
        let n = usize::from(w.bits()).div_ceil(64);
        for slot in &mut limbs[..n] {
            *slot = self.next_u64();
        }
        BitVec::wrapping_from_limbs(w, &limbs)
    }

    /// Picks a random `BitVec` in unsigned inclusive `[lo, hi]` (mixing boundary values and
    /// uniform interior samples).
    fn sample_urange(&mut self, lo: &BitVec, hi: &BitVec) -> BitVec {
        if lo == hi {
            return *lo;
        }
        match self.next_u64() % 5 {
            0 => *lo,
            1 => *hi,
            _ => {
                let span = BitVec::bin_unchecked(BinOp::Sub, hi, lo);
                if span.is_ones() {
                    return self.random_bv(lo.width());
                }
                let count = BitVec::bin_unchecked(BinOp::Add, &span, &BitVec::one(lo.width()));
                let r = self.random_bv(lo.width());
                let off = BitVec::bin_unchecked(BinOp::URem, &r, &count);
                BitVec::bin_unchecked(BinOp::Add, lo, &off)
            }
        }
    }
}

fn luby(mut i: u32) -> u32 {
    let mut k = 1u32;
    loop {
        let m = 1u32.checked_shl(k).map_or(u32::MAX, |v| v - 1);
        if i == m {
            return 1u32.checked_shl(k - 1).unwrap_or(1 << 30);
        }
        if i < m {
            let half = 1u32 << (k - 1);
            i -= half - 1;
            k = 1;
        } else {
            k += 1;
        }
    }
}

struct SymSlot {
    slot: u32,
    key: SymbolKey,
    width: Width,
    declared: Option<KnownBits>,
    fp_specials: Option<Vec<BitVec>>,
}

struct PropDag {
    nodes: Vec<u32>,
    id_to_slot: IdMap<u32, u32>,
    vals: Vec<BitVec>,
    has_sym: Vec<bool>,
    parent_off: Vec<u32>,
    parent_idx: Vec<u32>,
    root_slots: Vec<u32>,
    slot_to_root: Vec<u32>,
    unsat_roots: Vec<u32>,
    unsat_pos: Vec<u32>,
    syms: Vec<SymSlot>,
    sym_by_slot: IdMap<u32, usize>,
    dirty: Vec<bool>,
    heap: BinaryHeap<Reverse<u32>>,
    updates: u64,
}

impl PropDag {
    fn build(cx: &mut Context, preds: &[Expr]) -> Result<Option<Self>, Error> {
        // Flatten top-level `And` and `Not(Or(..))` conjuncts.
        let mut root_ids: Vec<u32> = Vec::with_capacity(preds.len());
        let mut stack: Vec<(u32, bool)> = Vec::with_capacity(preds.len());
        for &p in preds.iter().rev() {
            let id = cx.id(p)?;
            if cx.wid(id) != 1 {
                return Ok(None);
            }
            stack.push((id, true));
        }
        while let Some((id, want)) = stack.pop() {
            let n = cx.node(id);
            if want && n.op == OpCode::And {
                stack.push((n.b, true));
                stack.push((n.a, true));
            } else if want && n.op == OpCode::Not {
                stack.push((n.a, false));
            } else if !want && n.op == OpCode::Or {
                stack.push((n.b, false));
                stack.push((n.a, false));
            } else if !want && n.op == OpCode::Not {
                stack.push((n.a, true));
            } else if want {
                if !root_ids.contains(&id) {
                    root_ids.push(id);
                }
            } else {
                // Can't flatten negated non-Or without creating nodes; keep the original predicate.
                root_ids.clear();
                for &p in preds {
                    let pid = cx.id(p)?;
                    if !root_ids.contains(&pid) {
                        root_ids.push(pid);
                    }
                }
                break;
            }
        }
        if root_ids.is_empty() || root_ids.iter().any(|&id| cx.has_arrays(id)) {
            return Ok(None);
        }
        let nodes = cx.post_order_ids(&root_ids);
        if nodes.is_empty() || nodes.len() > MAX_PROP_NODES {
            return Ok(None);
        }
        let n_nodes = nodes.len();
        let mut id_to_slot: IdMap<u32, u32> = IdMap::default();
        id_to_slot.reserve(n_nodes);
        for (slot, &id) in nodes.iter().enumerate() {
            id_to_slot.insert(id, slot as u32);
        }

        // Detect FP formats used on symbols so restarts include FP special values.
        let mut fp_fmts: IdMap<u32, FpFormat> = IdMap::default();
        for &id in &nodes {
            if let Some(d) = cx.fp_desc(id)
                && !matches!(d.op, FpOp::FromSInt(_) | FpOp::FromUInt(_))
            {
                let fw = d.format.width().bits();
                for c in cx.node(id).children() {
                    if cx.node(c).op == OpCode::Sym && cx.wid(c) == fw {
                        fp_fmts.entry(c).or_insert(d.format);
                    }
                }
            }
        }

        // Build CSR parent lists, `has_sym`, and symbol list.
        let mut parent_deg = vec![0u32; n_nodes];
        let mut has_sym = vec![false; n_nodes];
        let mut syms = Vec::new();
        let mut sym_by_slot: IdMap<u32, usize> = IdMap::default();
        for (slot, &id) in nodes.iter().enumerate() {
            let nd = cx.node(id);
            if nd.op == OpCode::Sym {
                has_sym[slot] = true;
                let Some(key) = cx
                    .symbol_id(cx.handle(id))
                    .ok()
                    .flatten()
                    .and_then(|sid| cx.symbol_key(sid))
                    .cloned()
                else {
                    return Ok(None);
                };
                let width = cx.width_of(id);
                let declared = cx.declared_at(id);
                let fp_specials = fp_fmts.get(&id).copied().map(FpFormat::special_values);
                sym_by_slot.insert(slot as u32, syms.len());
                syms.push(SymSlot {
                    slot: slot as u32,
                    key,
                    width,
                    declared,
                    fp_specials,
                });
            } else {
                for c in nd.children() {
                    if let Some(&cs) = id_to_slot.get(&c) {
                        parent_deg[cs as usize] += 1;
                        if has_sym[cs as usize] {
                            has_sym[slot] = true;
                        }
                    }
                }
            }
        }
        if syms.is_empty() {
            return Ok(None);
        }

        let mut parent_off = vec![0u32; n_nodes + 1];
        for i in 0..n_nodes {
            parent_off[i + 1] = parent_off[i] + parent_deg[i];
        }
        let mut parent_idx = vec![0u32; parent_off[n_nodes] as usize];
        let mut cursor = parent_off[..n_nodes].to_vec();
        for (slot, &id) in nodes.iter().enumerate() {
            for c in cx.node(id).children() {
                if let Some(&cs) = id_to_slot.get(&c) {
                    let pos = cursor[cs as usize] as usize;
                    parent_idx[pos] = slot as u32;
                    cursor[cs as usize] += 1;
                }
            }
        }

        let mut root_slots = Vec::with_capacity(root_ids.len());
        let mut slot_to_root = vec![u32::MAX; n_nodes];
        for &rid in &root_ids {
            if let Some(&rs) = id_to_slot.get(&rid) {
                let ridx = root_slots.len() as u32;
                root_slots.push(rs);
                slot_to_root[rs as usize] = ridx;
            }
        }
        let n_roots = root_slots.len();
        let vals = nodes
            .iter()
            .map(|&id| BitVec::zero(cx.width_of(id)))
            .collect();

        Ok(Some(Self {
            nodes,
            id_to_slot,
            vals,
            has_sym,
            parent_off,
            parent_idx,
            root_slots,
            slot_to_root,
            unsat_roots: Vec::with_capacity(n_roots),
            unsat_pos: vec![u32::MAX; n_roots],
            syms,
            sym_by_slot,
            dirty: vec![false; n_nodes],
            heap: BinaryHeap::new(),
            updates: 0,
        }))
    }

    fn init_eval(&mut self, cx: &Context, seed: &[(SymbolKey, BitVec)]) -> Result<(), Error> {
        let mut seed_map: std::collections::HashMap<&SymbolKey, BitVec> =
            seed.iter().map(|(k, v)| (k, *v)).collect();
        for s in &self.syms {
            let raw = seed_map
                .remove(&s.key)
                .filter(|v| v.width() == s.width)
                .unwrap_or_else(|| BitVec::zero(s.width));
            let val = match s.declared {
                Some(kb) => kb.fit(&raw),
                None => raw,
            };
            self.vals[s.slot as usize] = val;
        }
        self.full_eval(cx)
    }

    fn full_eval(&mut self, cx: &Context) -> Result<(), Error> {
        self.unsat_roots.clear();
        self.unsat_pos.fill(u32::MAX);
        for slot in 0..self.nodes.len() {
            let id = self.nodes[slot];
            let nd = cx.node(id);
            if nd.op == OpCode::Sym {
                continue;
            }
            let v = self.eval_slot(cx, slot)?;
            self.vals[slot] = v;
            self.updates += 1;
        }
        for (ridx, &rslot) in self.root_slots.iter().enumerate() {
            if self.vals[rslot as usize].is_zero() {
                self.unsat_pos[ridx] = self.unsat_roots.len() as u32;
                self.unsat_roots.push(ridx as u32);
            }
        }
        Ok(())
    }

    #[inline]
    fn eval_slot(&self, cx: &Context, slot: usize) -> Result<BitVec, Error> {
        let id = self.nodes[slot];
        cx.eval_node(
            id,
            |cid| self.vals[self.id_to_slot[&cid] as usize],
            |_, w| Some(BitVec::zero(w)),
        )
    }

    fn set_root_sat(&mut self, ridx: usize, sat: bool) {
        let pos = self.unsat_pos[ridx];
        if sat {
            if pos != u32::MAX {
                let last = self.unsat_roots.pop().expect("non-empty");
                if (pos as usize) < self.unsat_roots.len() {
                    self.unsat_roots[pos as usize] = last;
                    self.unsat_pos[last as usize] = pos;
                }
                self.unsat_pos[ridx] = u32::MAX;
            }
        } else if pos == u32::MAX {
            self.unsat_pos[ridx] = self.unsat_roots.len() as u32;
            self.unsat_roots.push(ridx as u32);
        }
    }

    /// Updates symbol at `sym_slot` (clamped through `declared_known`), propagates upward in
    /// topological order with early cutoff on unchanged values.
    fn update_symbol(
        &mut self,
        cx: &Context,
        sym_slot: u32,
        target: BitVec,
    ) -> Result<bool, Error> {
        let sym_idx = self.sym_by_slot[&sym_slot];
        let val = match self.syms[sym_idx].declared {
            Some(kb) => kb.fit(&target),
            None => target,
        };
        if self.vals[sym_slot as usize] == val {
            return Ok(false);
        }
        self.vals[sym_slot as usize] = val;
        let r = self.slot_to_root[sym_slot as usize];
        if r != u32::MAX {
            self.set_root_sat(r as usize, !val.is_zero());
        }
        let start = self.parent_off[sym_slot as usize] as usize;
        let end = self.parent_off[sym_slot as usize + 1] as usize;
        for &p in &self.parent_idx[start..end] {
            if !self.dirty[p as usize] {
                self.dirty[p as usize] = true;
                self.heap.push(Reverse(p));
            }
        }
        while let Some(Reverse(slot)) = self.heap.pop() {
            self.dirty[slot as usize] = false;
            let new_v = self.eval_slot(cx, slot as usize)?;
            self.updates += 1;
            if new_v == self.vals[slot as usize] {
                continue;
            }
            self.vals[slot as usize] = new_v;
            let r = self.slot_to_root[slot as usize];
            if r != u32::MAX {
                self.set_root_sat(r as usize, !new_v.is_zero());
            }
            let p0 = self.parent_off[slot as usize] as usize;
            let p1 = self.parent_off[slot as usize + 1] as usize;
            for &p in &self.parent_idx[p0..p1] {
                if !self.dirty[p as usize] {
                    self.dirty[p as usize] = true;
                    self.heap.push(Reverse(p));
                }
            }
        }
        Ok(true)
    }

    fn snapshot_model(&self) -> Model {
        self.syms
            .iter()
            .map(|s| (s.key.clone(), self.vals[s.slot as usize]))
            .collect()
    }
}

/// Runs word-level propagation local search on `preds`, returning `Ok(Some(model))` if a
/// satisfying assignment is found, `Ok(None)` if budget exhausted, or `Err(Unknown::Deadline)`.
pub(crate) fn search(
    cx: &mut Context,
    preds: &[Expr],
    seed: &[(SymbolKey, BitVec)],
    budget: PropBudget,
    deadline: Option<Deadline<'_>>,
) -> Result<Result<Option<Model>, Unknown>, Error> {
    if budget.max_moves == 0 || preds.is_empty() {
        return Ok(Ok(None));
    }
    let Some(mut dag) = PropDag::build(cx, preds)? else {
        return Ok(Ok(None));
    };
    dag.init_eval(cx, seed)?;
    if dag.unsat_roots.is_empty() {
        return Ok(Ok(Some(dag.snapshot_model())));
    }

    let mut rng = Rng::new(0x517c_c1b7_2722_0a95 ^ (dag.nodes.len() as u64).wrapping_mul(0x9e37));
    let mut best_unsat = dag.unsat_roots.len();
    let mut best_vals: Vec<BitVec> = dag.syms.iter().map(|s| dag.vals[s.slot as usize]).collect();

    let mut restart_idx = 1u32;
    let mut next_restart = 64u32 * luby(restart_idx);
    let mut moves_since_restart = 0u32;

    for mv in 0..budget.max_moves {
        if mv.is_multiple_of(64) && deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
            return Ok(Err(Unknown::Deadline));
        }
        if dag.updates >= budget.max_updates {
            break;
        }
        if moves_since_restart >= next_restart {
            restart_idx = restart_idx.saturating_add(1);
            next_restart = 64u32.saturating_mul(luby(restart_idx));
            moves_since_restart = 0;
            reseed(&mut dag, cx, &best_vals, restart_idx, &mut rng)?;
            if dag.unsat_roots.is_empty() {
                return Ok(Ok(Some(dag.snapshot_model())));
            }
        }
        moves_since_restart += 1;

        // Pick a broken root uniformly at random and walk down to a symbol leaf.
        let r_pick = dag.unsat_roots[rng.usize_below(dag.unsat_roots.len())] as usize;
        let start_slot = dag.root_slots[r_pick];
        let mut cur = start_slot;
        let mut target = BitVec::from_bool(true);
        let mut leaf_update: Option<(u32, BitVec)> = None;

        for _ in 0..MAX_WALK_DEPTH {
            let id = dag.nodes[cur as usize];
            let nd = cx.node(id);
            if nd.op == OpCode::Sym {
                leaf_update = Some((cur, target));
                break;
            }
            let arity = nd.op.arity();
            if arity == 0 {
                break;
            }
            let mut kid_slots = [0u32; 3];
            let mut kid_vals = [BitVec::zero(Width::W1); 3];
            let mut selectable = [false; 3];
            let mut n_sel = 0usize;
            for (k, cid) in nd.children().enumerate() {
                let cs = dag.id_to_slot[&cid];
                kid_slots[k] = cs;
                kid_vals[k] = dag.vals[cs as usize];
                if dag.has_sym[cs as usize] {
                    selectable[k] = true;
                    n_sel += 1;
                }
            }
            if n_sel == 0 {
                break;
            }
            // Collect exact inverse candidates for selectable children.
            let mut inv_cands: [(usize, BitVec); 3] = [(0, BitVec::zero(Width::W1)); 3];
            let mut n_inv = 0usize;
            let force_cons = rng.next_u64().is_multiple_of(100);
            if !force_cons {
                for (pos, &ok) in selectable.iter().enumerate().take(arity) {
                    if !ok {
                        continue;
                    }
                    if let Some(iv) = inv_value(cx, id, pos, &target, &kid_vals[..arity], &mut rng)
                    {
                        inv_cands[n_inv] = (pos, iv);
                        n_inv += 1;
                    }
                }
            }
            let chosen = if n_inv > 0 {
                inv_cands[rng.usize_below(n_inv)]
            } else {
                // Fall back to a consistent value (`cons`) on a random selectable child.
                let mut sel_pos = [0usize; 3];
                let mut m = 0usize;
                for (pos, &ok) in selectable.iter().enumerate().take(arity) {
                    if ok {
                        sel_pos[m] = pos;
                        m += 1;
                    }
                }
                let start_i = rng.usize_below(m);
                let mut found = None;
                for off in 0..m {
                    let pos = sel_pos[(start_i + off) % m];
                    if let Some(cv) = cons_value(cx, id, pos, &target, &kid_vals[..arity], &mut rng)
                    {
                        found = Some((pos, cv));
                        break;
                    }
                }
                let Some(pair) = found else {
                    break;
                };
                pair
            };
            cur = kid_slots[chosen.0];
            target = chosen.1;
        }

        let moved = if let Some((sym_slot, new_val)) = leaf_update {
            dag.update_symbol(cx, sym_slot, new_val)?
        } else {
            false
        };
        if !moved {
            // Random perturbation on a symbol to escape dead ends or `declared_known` clamps.
            let si = rng.usize_below(dag.syms.len());
            let slot = dag.syms[si].slot;
            let w = dag.syms[si].width;
            let cur_v = dag.vals[slot as usize];
            let mut_v = if rng.coin() {
                let bit = rng.usize_below(usize::from(w.bits())) as u32;
                bv_xor(&cur_v, &bv_shl(&BitVec::one(w), bit))
            } else if let Some(sp) = &dag.syms[si].fp_specials
                && !sp.is_empty()
                && rng.coin()
            {
                sp[rng.usize_below(sp.len())]
            } else {
                rng.random_bv(w)
            };
            let _ = dag.update_symbol(cx, slot, mut_v)?;
        }

        if dag.unsat_roots.is_empty() {
            return Ok(Ok(Some(dag.snapshot_model())));
        }
        if dag.unsat_roots.len() < best_unsat {
            best_unsat = dag.unsat_roots.len();
            for (i, s) in dag.syms.iter().enumerate() {
                best_vals[i] = dag.vals[s.slot as usize];
            }
        }
    }
    Ok(Ok(None))
}

fn reseed(
    dag: &mut PropDag,
    cx: &Context,
    best_vals: &[BitVec],
    restart_idx: u32,
    rng: &mut Rng,
) -> Result<(), Error> {
    let mode = restart_idx % 5;
    for (i, s) in dag.syms.iter().enumerate() {
        let raw = match mode {
            0 => {
                // Perturb best assignment.
                let base = best_vals[i];
                if rng.coin() {
                    let bit = rng.usize_below(usize::from(s.width.bits())) as u32;
                    bv_xor(&base, &bv_shl(&BitVec::one(s.width), bit))
                } else {
                    base
                }
            }
            1 => BitVec::zero(s.width),
            2 => BitVec::ones(s.width),
            3 if s.fp_specials.as_ref().is_some_and(|v| !v.is_empty()) => {
                let sp = s.fp_specials.as_ref().unwrap();
                sp[rng.usize_below(sp.len())]
            }
            _ => rng.random_bv(s.width),
        };
        let val = match s.declared {
            Some(kb) => kb.fit(&raw),
            None => raw,
        };
        dag.vals[s.slot as usize] = val;
    }
    dag.full_eval(cx)
}

/// Exact inverse-value rule: returns `Some(v)` such that replacing child `pos` with `v` (holding
/// all other children at `s`) makes node `id` evaluate to `target`.
fn inv_value(
    cx: &Context,
    id: u32,
    pos: usize,
    t: &BitVec,
    s: &[BitVec],
    rng: &mut Rng,
) -> Option<BitVec> {
    let n = cx.node(id);
    let w = cx.width_of(id);
    match n.op {
        OpCode::Not => Some(bv_not(t)),
        OpCode::Neg => Some(BitVec::un_unchecked(UnOp::Neg, t)),
        OpCode::Bswap => Some(BitVec::un_unchecked(UnOp::Bswap, t)),
        OpCode::BitRev => Some(BitVec::un_unchecked(UnOp::BitRev, t)),
        OpCode::Popcnt => inv_popcnt(t, &s[0], rng),
        OpCode::Clz => inv_clz(t, &s[0], rng),
        OpCode::Ctz => inv_ctz(t, &s[0], rng),
        OpCode::Zext => {
            let aw = s[0].width();
            let tr = t.trunc(aw).ok()?;
            (tr.zext(w).ok()? == *t).then_some(tr)
        }
        OpCode::Sext => {
            let aw = s[0].width();
            let tr = t.trunc(aw).ok()?;
            (tr.sext(w).ok()? == *t).then_some(tr)
        }
        OpCode::Extract => {
            let lo = n.b;
            let sw = s[0].width();
            let wide_t = t.zext(sw).ok()?;
            let mask = bv_shl(&low_mask(sw, u32::from(n.width)), lo);
            let placed = bv_shl(&wide_t, lo);
            Some(bv_or(&bv_and(&s[0], &bv_not(&mask)), &placed))
        }
        OpCode::Concat => {
            let lw = s[1].width();
            let hw = s[0].width();
            let t_hi = t.extract(lw.bits(), hw).ok()?;
            let t_lo = t.extract(0, lw).ok()?;
            if pos == 0 {
                (s[1] == t_lo).then_some(t_hi)
            } else {
                (s[0] == t_hi).then_some(t_lo)
            }
        }
        OpCode::Select => match pos {
            0 => {
                let a_eq = s[1] == *t;
                let b_eq = s[2] == *t;
                match (a_eq, b_eq) {
                    (true, false) => Some(BitVec::from_bool(true)),
                    (false, true) => Some(BitVec::from_bool(false)),
                    (true, true) => Some(BitVec::from_bool(rng.coin())),
                    (false, false) => None,
                }
            }
            1 => (!s[0].is_zero()).then_some(*t),
            2 => s[0].is_zero().then_some(*t),
            _ => None,
        },
        OpCode::Add => {
            let other = &s[1 - pos];
            Some(BitVec::bin_unchecked(BinOp::Sub, t, other))
        }
        OpCode::Sub => {
            if pos == 0 {
                Some(BitVec::bin_unchecked(BinOp::Add, t, &s[1]))
            } else {
                Some(BitVec::bin_unchecked(BinOp::Sub, &s[0], t))
            }
        }
        OpCode::Xor => Some(bv_xor(t, &s[1 - pos])),
        OpCode::And => {
            let other = &s[1 - pos];
            if !bv_and(t, &bv_not(other)).is_zero() {
                return None;
            }
            let r = if rng.coin() { s[pos] } else { rng.random_bv(w) };
            Some(bv_or(t, &bv_and(&r, &bv_not(other))))
        }
        OpCode::Or => {
            let other = &s[1 - pos];
            if !bv_and(other, &bv_not(t)).is_zero() {
                return None;
            }
            let r = if rng.coin() { s[pos] } else { rng.random_bv(w) };
            Some(bv_or(&bv_and(t, &bv_not(other)), &bv_and(&r, other)))
        }
        OpCode::Mul => inv_mul(t, &s[pos], &s[1 - pos], rng),
        OpCode::UDiv => inv_udiv(pos, t, &s[1 - pos], rng),
        OpCode::URem => inv_urem(pos, t, &s[1 - pos], rng),
        OpCode::SDiv => inv_sdiv(pos, t, &s[1 - pos], rng),
        OpCode::SRem => inv_srem(pos, t, &s[1 - pos], rng),
        OpCode::Shl => inv_shl(pos, t, &s[pos], &s[1 - pos], rng),
        OpCode::LShr => inv_lshr(pos, t, &s[pos], &s[1 - pos], rng),
        OpCode::AShr => inv_ashr(pos, t, &s[pos], &s[1 - pos], rng),
        OpCode::RotL | OpCode::RotR => {
            let is_l = n.op == OpCode::RotL;
            if pos == 0 {
                let back = if is_l { BinOp::RotR } else { BinOp::RotL };
                Some(BitVec::bin_unchecked(back, t, &s[1]))
            } else {
                let wb = usize::from(w.bits());
                let fwd = if is_l { BinOp::RotL } else { BinOp::RotR };
                let start = rng.usize_below(wb);
                for off in 0..wb {
                    let k = (start + off) % wb;
                    let kv = BitVec::wrapping_from_u64(w, k as u64);
                    if BitVec::bin_unchecked(fwd, &s[0], &kv) == *t {
                        return Some(kv);
                    }
                }
                None
            }
        }
        OpCode::UMulHi => inv_umulhi(t, &s[1 - pos], rng),
        OpCode::Pdep => {
            if pos == 0 {
                let m = &s[1];
                if !bv_and(t, &bv_not(m)).is_zero() {
                    return None;
                }
                let lo = BitVec::bin_unchecked(BinOp::Pext, t, m);
                let pc = count_ones(m);
                if pc >= u32::from(w.bits()) {
                    return Some(lo);
                }
                let r = if rng.coin() { s[0] } else { rng.random_bv(w) };
                let hi_mask = bv_not(&low_mask(w, pc));
                Some(bv_or(&lo, &bv_and(&r, &hi_mask)))
            } else {
                None
            }
        }
        OpCode::Pext => {
            if pos == 0 {
                let m = &s[1];
                let pc = count_ones(m);
                if pc < u32::from(w.bits()) && !bv_lshr(t, pc).is_zero() {
                    return None;
                }
                let dep = BitVec::bin_unchecked(BinOp::Pdep, t, m);
                let r = if rng.coin() { s[0] } else { rng.random_bv(w) };
                Some(bv_or(&dep, &bv_and(&r, &bv_not(m))))
            } else {
                None
            }
        }
        op if op.as_cmp().is_some() => {
            let cmp = op.as_cmp().unwrap();
            let want = !t.is_zero();
            inv_cmp(cmp, want, pos, &s[1 - pos], rng)
        }
        op if op.as_ext().is_some() => {
            let (_, out_idx) = op.as_ext().unwrap();
            let reg = cx.registry.as_ref()?;
            let ext_op = reg.op_at(n.aux)?;
            let pre = ext_op.invert(out_idx as u8, pos as u8, s, t)?;
            if pre.width() != s[pos].width() {
                return None;
            }
            let mut check = s.to_vec();
            check[pos] = pre;
            let outs = crate::ext::run_eval(ext_op, &check).ok()?;
            (outs.get(out_idx) == Some(t)).then_some(pre)
        }
        op if op.is_fp() => inv_fp(cx, id, pos, t, s, rng),
        _ => None,
    }
}

/// Consistent-value rule (`cons`): returns `Some(v)` such that there *exists* some assignment to
/// the sibling operands making node `id` evaluate to `target`.
fn cons_value(
    cx: &Context,
    id: u32,
    pos: usize,
    t: &BitVec,
    s: &[BitVec],
    rng: &mut Rng,
) -> Option<BitVec> {
    let n = cx.node(id);
    let w = cx.width_of(id);
    match n.op {
        OpCode::And => {
            let r = rng.random_bv(w);
            Some(bv_or(t, &r))
        }
        OpCode::Or => {
            let r = rng.random_bv(w);
            Some(bv_and(t, &r))
        }
        OpCode::Mul => {
            if t.is_zero() {
                return Some(if rng.coin() {
                    BitVec::zero(w)
                } else {
                    rng.random_bv(w)
                });
            }
            let tz = trailing_zeros(t);
            let c = rng.usize_below((tz as usize) + 1) as u32;
            let odd = bv_or(&rng.random_bv(w), &BitVec::one(w));
            Some(bv_shl(&odd, c))
        }
        OpCode::UDiv => {
            let ones = BitVec::ones(w);
            if pos == 0 {
                if *t == ones {
                    Some(rng.random_bv(w))
                } else if t.is_zero() {
                    Some(rng.sample_urange(
                        &BitVec::zero(w),
                        &BitVec::bin_unchecked(BinOp::Sub, &ones, &BitVec::one(w)),
                    ))
                } else {
                    let y_max = BitVec::bin_unchecked(BinOp::UDiv, &ones, t);
                    let y = rng.sample_urange(&BitVec::one(w), &y_max);
                    inv_udiv(0, t, &y, rng)
                }
            } else if *t == ones {
                Some(if rng.coin() {
                    BitVec::zero(w)
                } else {
                    BitVec::one(w)
                })
            } else if t.is_zero() {
                Some(rng.sample_urange(&BitVec::one(w), &ones))
            } else {
                let y_max = BitVec::bin_unchecked(BinOp::UDiv, &ones, t);
                Some(rng.sample_urange(&BitVec::one(w), &y_max))
            }
        }
        OpCode::URem => {
            let ones = BitVec::ones(w);
            if pos == 0 {
                Some(*t)
            } else if *t == ones || rng.coin() {
                Some(BitVec::zero(w))
            } else {
                let lo = BitVec::bin_unchecked(BinOp::Add, t, &BitVec::one(w));
                Some(rng.sample_urange(&lo, &ones))
            }
        }
        OpCode::SDiv => {
            if pos == 0 {
                Some(if rng.coin() {
                    *t
                } else {
                    BitVec::un_unchecked(UnOp::Neg, t)
                })
            } else {
                let one = BitVec::one(w);
                let neg_one = BitVec::ones(w);
                if (*t == one || *t == neg_one) && rng.coin() {
                    Some(BitVec::zero(w))
                } else {
                    Some(if rng.coin() { one } else { neg_one })
                }
            }
        }
        OpCode::SRem => {
            if pos == 0 {
                Some(*t)
            } else {
                Some(BitVec::zero(w))
            }
        }
        OpCode::Shl => {
            if pos == 0 {
                if t.is_zero() {
                    return Some(rng.random_bv(w));
                }
                let tz = trailing_zeros(t);
                let k = rng.usize_below((tz as usize) + 1) as u32;
                let base = bv_lshr(t, k);
                let hi = bv_and(&rng.random_bv(w), &high_mask(w, k));
                Some(bv_or(&base, &hi))
            } else if t.is_zero() {
                Some(rng.random_bv(w))
            } else {
                let tz = trailing_zeros(t);
                let k = rng.usize_below((tz as usize) + 1) as u64;
                Some(BitVec::wrapping_from_u64(w, k))
            }
        }
        OpCode::LShr => {
            if pos == 0 {
                if t.is_zero() {
                    return Some(rng.random_bv(w));
                }
                let lz = leading_zeros(t);
                let k = rng.usize_below((lz as usize) + 1) as u32;
                let base = bv_shl(t, k);
                let lo = bv_and(&rng.random_bv(w), &low_mask(w, k));
                Some(bv_or(&base, &lo))
            } else if t.is_zero() {
                Some(rng.random_bv(w))
            } else {
                let lz = leading_zeros(t);
                let k = rng.usize_below((lz as usize) + 1) as u64;
                Some(BitVec::wrapping_from_u64(w, k))
            }
        }
        OpCode::AShr => {
            let sign_run = ashr_sign_run(t);
            if pos == 0 {
                if sign_run == u32::from(w.bits()) {
                    let r = rng.random_bv(w);
                    let smin = BitVec::smin(w);
                    return Some(if t.msb() {
                        bv_or(&r, &smin)
                    } else {
                        bv_and(&r, &bv_not(&smin))
                    });
                }
                let k = rng.usize_below(sign_run as usize) as u32;
                let base = bv_shl(t, k);
                let lo = bv_and(&rng.random_bv(w), &low_mask(w, k));
                Some(bv_or(&base, &lo))
            } else if sign_run == u32::from(w.bits()) {
                Some(rng.random_bv(w))
            } else {
                let k = rng.usize_below(sign_run as usize) as u64;
                Some(BitVec::wrapping_from_u64(w, k))
            }
        }
        OpCode::Select => match pos {
            0 => Some(BitVec::from_bool(s[0].is_zero())),
            1 | 2 => Some(*t),
            _ => None,
        },
        OpCode::Concat => {
            let lw = s[1].width();
            let hw = s[0].width();
            if pos == 0 {
                t.extract(lw.bits(), hw).ok()
            } else {
                t.extract(0, lw).ok()
            }
        }
        op if op.as_cmp().is_some() => {
            let cmp = op.as_cmp().unwrap();
            let want = !t.is_zero();
            cons_cmp(cmp, want, pos, s[0].width(), rng)
        }
        op if op.is_fp() => cons_fp(cx, id, pos, rng),
        _ => inv_value(cx, id, pos, t, s, rng),
    }
}

fn inv_popcnt(t: &BitVec, cur: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = cur.width();
    let want = t.to_u64()? as usize;
    let wb = usize::from(w.bits());
    if want > wb {
        return None;
    }
    let mut v = *cur;
    let mut have = count_ones(&v) as usize;
    if want == 0 {
        return Some(BitVec::zero(w));
    }
    if want == wb {
        return Some(BitVec::ones(w));
    }
    if !rng.coin() {
        // Flip minimal difference of random bits from `cur`.
        let mut tries = 0usize;
        while have != want && tries < wb * 4 {
            tries += 1;
            let bit = rng.usize_below(wb);
            let is_one = v.bit(bit as u16) == Some(true);
            if (have < want && !is_one) || (have > want && is_one) {
                v = bv_xor(&v, &bv_shl(&BitVec::one(w), bit as u32));
                have = if is_one { have - 1 } else { have + 1 };
            }
        }
        if have == want {
            return Some(v);
        }
    }
    // Exact Fisher-Yates subset of `want` bit positions.
    let mut idx: Vec<u16> = (0..wb as u16).collect();
    let mut limbs = [0u64; 8];
    for i in 0..want {
        let j = i + rng.usize_below(wb - i);
        idx.swap(i, j);
        let b = usize::from(idx[i]);
        limbs[b / 64] |= 1u64 << (b % 64);
    }
    Some(BitVec::wrapping_from_limbs(w, &limbs))
}

fn inv_clz(t: &BitVec, cur: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = cur.width();
    let k = t.to_u64()? as u32;
    let wb = u32::from(w.bits());
    if k > wb {
        return None;
    }
    if k == wb {
        return Some(BitVec::zero(w));
    }
    let r = if rng.coin() { *cur } else { rng.random_bv(w) };
    let rem = wb - 1 - k;
    let one_bit = bv_shl(&BitVec::one(w), rem);
    let low_part = bv_and(&r, &low_mask(w, rem));
    Some(bv_or(&one_bit, &low_part))
}

fn inv_ctz(t: &BitVec, cur: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = cur.width();
    let k = t.to_u64()? as u32;
    let wb = u32::from(w.bits());
    if k > wb {
        return None;
    }
    if k == wb {
        return Some(BitVec::zero(w));
    }
    let r = if rng.coin() { *cur } else { rng.random_bv(w) };
    let one_bit = bv_shl(&BitVec::one(w), k);
    let hi_mask = bv_not(&low_mask(w, k + 1));
    Some(bv_or(&one_bit, &bv_and(&r, &hi_mask)))
}

fn inv_mul(t: &BitVec, cur: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    if other.is_zero() {
        return t.is_zero().then(|| rng.random_bv(w));
    }
    let k = trailing_zeros(other);
    let wb = u32::from(w.bits());
    if k > 0 && !bv_and(t, &low_mask(w, k)).is_zero() {
        return None;
    }
    let s_odd = bv_lshr(other, k);
    let inv_s = crate::invert::mul_inverse(&s_odd)?;
    let t_sh = bv_lshr(t, k);
    let prod = BitVec::bin_unchecked(BinOp::Mul, &t_sh, &inv_s);
    if k == 0 {
        return Some(prod);
    }
    let lo = bv_and(&prod, &low_mask(w, wb - k));
    let r = if rng.coin() { *cur } else { rng.random_bv(w) };
    let hi = bv_and(&r, &high_mask(w, k));
    Some(bv_or(&lo, &hi))
}

fn inv_udiv(pos: usize, t: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    let ones = BitVec::ones(w);
    let one = BitVec::one(w);
    if pos == 0 {
        if other.is_zero() {
            return (*t == ones).then(|| rng.random_bv(w));
        }
        if !BitVec::bin_unchecked(BinOp::UMulHi, t, other).is_zero() {
            return None;
        }
        let lo = BitVec::bin_unchecked(BinOp::Mul, t, other);
        let rem = BitVec::bin_unchecked(BinOp::Sub, other, &one);
        let room = BitVec::bin_unchecked(BinOp::Sub, &ones, &lo);
        let delta = if BitVec::cmp_unchecked(CmpOp::Ule, &rem, &room) {
            rem
        } else {
            room
        };
        let hi = BitVec::bin_unchecked(BinOp::Add, &lo, &delta);
        Some(rng.sample_urange(&lo, &hi))
    } else if *t == ones {
        if *other == ones && rng.coin() {
            Some(one)
        } else {
            Some(BitVec::zero(w))
        }
    } else if t.is_zero() {
        if *other == ones {
            return None;
        }
        let lo = BitVec::bin_unchecked(BinOp::Add, other, &one);
        Some(rng.sample_urange(&lo, &ones))
    } else {
        let t_plus_1 = BitVec::bin_unchecked(BinOp::Add, t, &one);
        let q_lo = BitVec::bin_unchecked(BinOp::UDiv, other, &t_plus_1);
        let x_lo = BitVec::bin_unchecked(BinOp::Add, &q_lo, &one);
        let x_hi = BitVec::bin_unchecked(BinOp::UDiv, other, t);
        if BitVec::cmp_unchecked(CmpOp::Ult, &x_hi, &x_lo) {
            return None;
        }
        Some(rng.sample_urange(&x_lo, &x_hi))
    }
}

fn inv_urem(pos: usize, t: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    let ones = BitVec::ones(w);
    let one = BitVec::one(w);
    if pos == 0 {
        if other.is_zero() {
            return Some(*t);
        }
        if !BitVec::cmp_unchecked(CmpOp::Ult, t, other) {
            return None;
        }
        let room = BitVec::bin_unchecked(BinOp::Sub, &ones, t);
        let q_max = BitVec::bin_unchecked(BinOp::UDiv, &room, other);
        let q = rng.sample_urange(&BitVec::zero(w), &q_max);
        let qs = BitVec::bin_unchecked(BinOp::Mul, &q, other);
        Some(BitVec::bin_unchecked(BinOp::Add, &qs, t))
    } else if *t == *other {
        if *other == ones || rng.coin() {
            Some(BitVec::zero(w))
        } else {
            let lo = BitVec::bin_unchecked(BinOp::Add, other, &one);
            Some(rng.sample_urange(&lo, &ones))
        }
    } else if BitVec::cmp_unchecked(CmpOp::Ult, other, t) {
        None
    } else {
        // `other %u y == t` with `t <u other`: `y` divides `d = other - t` and `y >u t`.
        let d = BitVec::bin_unchecked(BinOp::Sub, other, t);
        if !BitVec::cmp_unchecked(CmpOp::Ult, t, &d) {
            return None;
        }
        if rng.coin() {
            // Try a small quotient `k` dividing `d` with `d / k >u t`.
            for k in [2u64, 3, 4, 5, 6, 8] {
                let kv = BitVec::wrapping_from_u64(w, k);
                if !kv.is_zero() && BitVec::bin_unchecked(BinOp::URem, &d, &kv).is_zero() {
                    let cand = BitVec::bin_unchecked(BinOp::UDiv, &d, &kv);
                    if BitVec::cmp_unchecked(CmpOp::Ult, t, &cand) {
                        return Some(cand);
                    }
                }
            }
        }
        Some(d)
    }
}

fn abs_bv(v: &BitVec) -> BitVec {
    if v.msb() {
        BitVec::un_unchecked(UnOp::Neg, v)
    } else {
        *v
    }
}

fn inv_sdiv(pos: usize, t: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    let one = BitVec::one(w);
    let neg_one = BitVec::ones(w);
    let smin = BitVec::smin(w);
    let smax = BitVec::smax(w);
    let check = |cand: BitVec| -> Option<BitVec> {
        let ok = if pos == 0 {
            BitVec::bin_unchecked(BinOp::SDiv, &cand, other) == *t
        } else {
            BitVec::bin_unchecked(BinOp::SDiv, other, &cand) == *t
        };
        ok.then_some(cand)
    };
    if pos == 0 {
        if other.is_zero() {
            return if *t == one {
                check(rng.sample_urange(&smin, &neg_one))
            } else if *t == neg_one {
                check(rng.sample_urange(&BitVec::zero(w), &smax))
            } else {
                None
            };
        }
        if *other == neg_one {
            return check(BitVec::un_unchecked(UnOp::Neg, t));
        }
        let abs_b = abs_bv(other);
        let abs_t = abs_bv(t);
        let prod_hi = BitVec::bin_unchecked(BinOp::UMulHi, &abs_t, &abs_b);
        if !prod_hi.is_zero() {
            return None;
        }
        let lo = BitVec::bin_unchecked(BinOp::Mul, &abs_t, &abs_b);
        let rem = BitVec::bin_unchecked(BinOp::Sub, &abs_b, &one);
        let neg_result = if t.is_zero() {
            rng.coin()
        } else {
            t.msb() ^ other.msb()
        };
        let max_mag = if neg_result { smin } else { smax };
        if BitVec::cmp_unchecked(CmpOp::Ult, &max_mag, &lo) {
            return None;
        }
        let room = BitVec::bin_unchecked(BinOp::Sub, &max_mag, &lo);
        let delta = if BitVec::cmp_unchecked(CmpOp::Ule, &rem, &room) {
            rem
        } else {
            room
        };
        let hi = BitVec::bin_unchecked(BinOp::Add, &lo, &delta);
        let mag = rng.sample_urange(&lo, &hi);
        let cand = if neg_result {
            BitVec::un_unchecked(UnOp::Neg, &mag)
        } else {
            mag
        };
        check(cand)
    } else {
        // Division by zero shortcut.
        if ((other.msb() && *t == one) || (!other.msb() && *t == neg_one))
            && rng.coin()
            && let Some(c) = check(BitVec::zero(w))
        {
            return Some(c);
        }
        if t.is_zero() {
            let abs_a = abs_bv(other);
            if abs_a == smin {
                return None;
            }
            let lo = BitVec::bin_unchecked(BinOp::Add, &abs_a, &one);
            let want_neg = rng.coin();
            let hi = if want_neg { smin } else { smax };
            if BitVec::cmp_unchecked(CmpOp::Ult, &hi, &lo) {
                return check(smin);
            }
            let mag = rng.sample_urange(&lo, &hi);
            let cand = if want_neg {
                BitVec::un_unchecked(UnOp::Neg, &mag)
            } else {
                mag
            };
            return check(cand);
        }
        // `smin /s -1 == smin` special case.
        if *other == smin && *t == smin {
            return check(neg_one);
        }
        let abs_a = abs_bv(other);
        let abs_t = abs_bv(t);
        if let Some(mag) = inv_udiv(1, &abs_t, &abs_a, rng) {
            let want_neg = other.msb() ^ t.msb();
            let cand = if want_neg {
                BitVec::un_unchecked(UnOp::Neg, &mag)
            } else {
                mag
            };
            if let Some(c) = check(cand) {
                return Some(c);
            }
        }
        check(BitVec::zero(w))
    }
}

fn inv_srem(pos: usize, t: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    let smin = BitVec::smin(w);
    let smax = BitVec::smax(w);
    let check = |cand: BitVec| -> Option<BitVec> {
        let ok = if pos == 0 {
            BitVec::bin_unchecked(BinOp::SRem, &cand, other) == *t
        } else {
            BitVec::bin_unchecked(BinOp::SRem, other, &cand) == *t
        };
        ok.then_some(cand)
    };
    if pos == 0 {
        if other.is_zero() {
            return check(*t);
        }
        let abs_b = abs_bv(other);
        let abs_t = abs_bv(t);
        if !BitVec::cmp_unchecked(CmpOp::Ult, &abs_t, &abs_b) {
            return None;
        }
        let neg_a = if t.is_zero() { rng.coin() } else { t.msb() };
        let max_mag = if neg_a { smin } else { smax };
        if BitVec::cmp_unchecked(CmpOp::Ult, &max_mag, &abs_t) {
            return None;
        }
        let room = BitVec::bin_unchecked(BinOp::Sub, &max_mag, &abs_t);
        let q_max = BitVec::bin_unchecked(BinOp::UDiv, &room, &abs_b);
        let q = rng.sample_urange(&BitVec::zero(w), &q_max);
        let qb = BitVec::bin_unchecked(BinOp::Mul, &q, &abs_b);
        let mag = BitVec::bin_unchecked(BinOp::Add, &qb, &abs_t);
        let cand = if neg_a {
            BitVec::un_unchecked(UnOp::Neg, &mag)
        } else {
            mag
        };
        check(cand)
    } else {
        if *t == *other && rng.coin() {
            return check(BitVec::zero(w));
        }
        if !t.is_zero() && t.msb() != other.msb() {
            return None;
        }
        let abs_a = abs_bv(other);
        let abs_t = abs_bv(t);
        if let Some(mag) = inv_urem(1, &abs_t, &abs_a, rng) {
            let cand = if rng.coin() {
                BitVec::un_unchecked(UnOp::Neg, &mag)
            } else {
                mag
            };
            if let Some(c) = check(cand) {
                return Some(c);
            }
            if let Some(c) = check(mag) {
                return Some(c);
            }
        }
        check(BitVec::zero(w))
    }
}

fn inv_shl(pos: usize, t: &BitVec, cur: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    let wb = u32::from(w.bits());
    if pos == 0 {
        let Some(k) = other.to_u64() else {
            return t.is_zero().then(|| rng.random_bv(w));
        };
        if k >= u64::from(wb) {
            return t.is_zero().then(|| rng.random_bv(w));
        }
        let k = k as u32;
        if k > 0 && !bv_and(t, &low_mask(w, k)).is_zero() {
            return None;
        }
        let base = bv_lshr(t, k);
        let r = if rng.coin() { *cur } else { rng.random_bv(w) };
        Some(bv_or(&base, &bv_and(&r, &high_mask(w, k))))
    } else if t.is_zero() {
        if other.is_zero() {
            return Some(rng.random_bv(w));
        }
        let min_k = wb - trailing_zeros(other);
        let lo = BitVec::wrapping_from_u64(w, u64::from(min_k));
        if min_k as u64 >= (1u64.checked_shl(wb).unwrap_or(u64::MAX)) && wb < 64 {
            return None;
        }
        Some(rng.sample_urange(&lo, &BitVec::ones(w)))
    } else {
        if other.is_zero() {
            return None;
        }
        let tz_s = trailing_zeros(other);
        let tz_t = trailing_zeros(t);
        if tz_t < tz_s {
            return None;
        }
        let k = tz_t - tz_s;
        let kv = BitVec::wrapping_from_u64(w, u64::from(k));
        (BitVec::bin_unchecked(BinOp::Shl, other, &kv) == *t).then_some(kv)
    }
}

fn inv_lshr(pos: usize, t: &BitVec, cur: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    let wb = u32::from(w.bits());
    if pos == 0 {
        let Some(k) = other.to_u64() else {
            return t.is_zero().then(|| rng.random_bv(w));
        };
        if k >= u64::from(wb) {
            return t.is_zero().then(|| rng.random_bv(w));
        }
        let k = k as u32;
        if k > 0 && !bv_and(t, &high_mask(w, k)).is_zero() {
            return None;
        }
        let base = bv_shl(t, k);
        let r = if rng.coin() { *cur } else { rng.random_bv(w) };
        Some(bv_or(&base, &bv_and(&r, &low_mask(w, k))))
    } else if t.is_zero() {
        if other.is_zero() {
            return Some(rng.random_bv(w));
        }
        let min_k = wb - leading_zeros(other);
        let lo = BitVec::wrapping_from_u64(w, u64::from(min_k));
        if min_k as u64 >= (1u64.checked_shl(wb).unwrap_or(u64::MAX)) && wb < 64 {
            return None;
        }
        Some(rng.sample_urange(&lo, &BitVec::ones(w)))
    } else {
        if other.is_zero() {
            return None;
        }
        let lz_s = leading_zeros(other);
        let lz_t = leading_zeros(t);
        if lz_t < lz_s {
            return None;
        }
        let k = lz_t - lz_s;
        let kv = BitVec::wrapping_from_u64(w, u64::from(k));
        (BitVec::bin_unchecked(BinOp::LShr, other, &kv) == *t).then_some(kv)
    }
}

fn ashr_sign_run(v: &BitVec) -> u32 {
    if v.msb() {
        leading_zeros(&bv_not(v))
    } else {
        leading_zeros(v)
    }
}

fn inv_ashr(pos: usize, t: &BitVec, cur: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    let wb = u32::from(w.bits());
    let run_t = ashr_sign_run(t);
    if pos == 0 {
        let k = other.to_u64().map_or(wb, |v| v.min(u64::from(wb)) as u32);
        if k >= wb {
            if run_t != wb {
                return None;
            }
            let r = if rng.coin() { *cur } else { rng.random_bv(w) };
            let smin = BitVec::smin(w);
            return Some(if t.msb() {
                bv_or(&r, &smin)
            } else {
                bv_and(&r, &bv_not(&smin))
            });
        }
        if run_t < k + 1 {
            return None;
        }
        let base = bv_shl(t, k);
        let r = if rng.coin() { *cur } else { rng.random_bv(w) };
        Some(bv_or(&base, &bv_and(&r, &low_mask(w, k))))
    } else {
        if t.msb() != other.msb() {
            return None;
        }
        let run_s = ashr_sign_run(other);
        if run_t == wb {
            if run_s == wb {
                return Some(rng.random_bv(w));
            }
            let min_k = wb - run_s;
            let lo = BitVec::wrapping_from_u64(w, u64::from(min_k));
            if min_k as u64 >= (1u64.checked_shl(wb).unwrap_or(u64::MAX)) && wb < 64 {
                return None;
            }
            return Some(rng.sample_urange(&lo, &BitVec::ones(w)));
        }
        if run_t < run_s {
            return None;
        }
        let k = run_t - run_s;
        let kv = BitVec::wrapping_from_u64(w, u64::from(k));
        (BitVec::bin_unchecked(BinOp::AShr, other, &kv) == *t).then_some(kv)
    }
}

fn inv_umulhi(t: &BitVec, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = t.width();
    if w.bits() > 64 {
        return None;
    }
    let s = u128::from(other.to_u64()?);
    let tv = u128::from(t.to_u64()?);
    if s == 0 {
        return (tv == 0).then(|| rng.random_bv(w));
    }
    let pow2 = 1u128 << w.bits();
    let max_v = pow2 - 1;
    let min_product = tv * pow2;
    let lo = min_product.div_ceil(s);
    let hi = (min_product + max_v) / s;
    let hi = hi.min(max_v);
    if lo > hi {
        return None;
    }
    let lo_bv = BitVec::wrapping_from_u64(w, lo as u64);
    let hi_bv = BitVec::wrapping_from_u64(w, hi as u64);
    Some(rng.sample_urange(&lo_bv, &hi_bv))
}

fn inv_cmp(cmp: CmpOp, want: bool, pos: usize, other: &BitVec, rng: &mut Rng) -> Option<BitVec> {
    let w = other.width();
    let (op, flip_pos) = match (cmp, want) {
        (CmpOp::Eq, true) | (CmpOp::Ne, false) => return Some(*other),
        (CmpOp::Eq, false) | (CmpOp::Ne, true) => {
            let r = rng.random_bv(w);
            return Some(if r != *other {
                r
            } else {
                bv_xor(other, &BitVec::one(w))
            });
        }
        (CmpOp::Ult, true) => (CmpOp::Ult, false),
        (CmpOp::Ult, false) => (CmpOp::Ule, true),
        (CmpOp::Ule, true) => (CmpOp::Ule, false),
        (CmpOp::Ule, false) => (CmpOp::Ult, true),
        (CmpOp::Slt, true) => (CmpOp::Slt, false),
        (CmpOp::Slt, false) => (CmpOp::Sle, true),
        (CmpOp::Sle, true) => (CmpOp::Sle, false),
        (CmpOp::Sle, false) => (CmpOp::Slt, true),
    };
    let eff_pos = if flip_pos { 1 - pos } else { pos };
    let signed = matches!(op, CmpOp::Slt | CmpOp::Sle);
    let strict = matches!(op, CmpOp::Ult | CmpOp::Slt);
    let smin = BitVec::smin(w);
    let other_u = if signed { bv_xor(other, &smin) } else { *other };
    let one = BitVec::one(w);
    let ones = BitVec::ones(w);
    let zero = BitVec::zero(w);
    let res_u = if eff_pos == 0 {
        if strict {
            if other_u.is_zero() {
                return None;
            }
            let hi = BitVec::bin_unchecked(BinOp::Sub, &other_u, &one);
            rng.sample_urange(&zero, &hi)
        } else {
            rng.sample_urange(&zero, &other_u)
        }
    } else if strict {
        if other_u == ones {
            return None;
        }
        let lo = BitVec::bin_unchecked(BinOp::Add, &other_u, &one);
        rng.sample_urange(&lo, &ones)
    } else {
        rng.sample_urange(&other_u, &ones)
    };
    Some(if signed { bv_xor(&res_u, &smin) } else { res_u })
}

fn cons_cmp(cmp: CmpOp, want: bool, pos: usize, w: Width, rng: &mut Rng) -> Option<BitVec> {
    let (op, flip_pos) = match (cmp, want) {
        (CmpOp::Eq, _) | (CmpOp::Ne, _) => return Some(rng.random_bv(w)),
        (CmpOp::Ult, true) => (CmpOp::Ult, false),
        (CmpOp::Ult, false) => (CmpOp::Ule, true),
        (CmpOp::Ule, true) => (CmpOp::Ule, false),
        (CmpOp::Ule, false) => (CmpOp::Ult, true),
        (CmpOp::Slt, true) => (CmpOp::Slt, false),
        (CmpOp::Slt, false) => (CmpOp::Sle, true),
        (CmpOp::Sle, true) => (CmpOp::Sle, false),
        (CmpOp::Sle, false) => (CmpOp::Slt, true),
    };
    let eff_pos = if flip_pos { 1 - pos } else { pos };
    let signed = matches!(op, CmpOp::Slt | CmpOp::Sle);
    let strict = matches!(op, CmpOp::Ult | CmpOp::Slt);
    let one = BitVec::one(w);
    let ones = BitVec::ones(w);
    let zero = BitVec::zero(w);
    let res_u = if !strict {
        rng.random_bv(w)
    } else if eff_pos == 0 {
        let hi = BitVec::bin_unchecked(BinOp::Sub, &ones, &one);
        rng.sample_urange(&zero, &hi)
    } else {
        rng.sample_urange(&one, &ones)
    };
    let smin = BitVec::smin(w);
    Some(if signed { bv_xor(&res_u, &smin) } else { res_u })
}

fn fp_to_order_key(f: FpFormat, v: &BitVec) -> BitVec {
    let w = f.width();
    let smin = BitVec::smin(w);
    if v.msb() { bv_not(v) } else { bv_xor(v, &smin) }
}

fn fp_from_order_key(f: FpFormat, k: &BitVec) -> BitVec {
    let w = f.width();
    let smin = BitVec::smin(w);
    if k.msb() { bv_xor(k, &smin) } else { bv_not(k) }
}

fn inv_fp(
    cx: &Context,
    id: u32,
    pos: usize,
    t: &BitVec,
    s: &[BitVec],
    rng: &mut Rng,
) -> Option<BitVec> {
    let d = cx.fp_desc(id)?;
    let f = d.format;
    let try_candidates = |cands: &[BitVec]| -> Option<BitVec> {
        let mut args = s.to_vec();
        for &c in cands {
            if c.width() != s[pos].width() {
                continue;
            }
            args[pos] = c;
            if crate::fp::eval(&d, &args) == *t {
                return Some(c);
            }
        }
        None
    };
    let ulp_neighbors = |c: BitVec| -> [BitVec; 3] {
        let one = BitVec::one(c.width());
        [
            c,
            BitVec::bin_unchecked(BinOp::Add, &c, &one),
            BitVec::bin_unchecked(BinOp::Sub, &c, &one),
        ]
    };
    match d.op {
        FpOp::Eq | FpOp::Lt | FpOp::Le => {
            let want = !t.is_zero();
            let other = &s[1 - pos];
            let other_nan = f.test(FpTest::Nan, other).ok()?;
            if other_nan {
                return (!want).then(|| rng.random_bv(f.width()));
            }
            if !want && rng.coin() {
                return Some(f.nan());
            }
            let min_k = fp_to_order_key(f, &f.inf(true));
            let max_k = fp_to_order_key(f, &f.inf(false));
            let ok = fp_to_order_key(f, other);
            let one = BitVec::one(f.width());
            let mut cands = Vec::with_capacity(4);
            match (d.op, want) {
                (FpOp::Eq, true) => {
                    cands.push(*other);
                    if f.test(FpTest::Zero, other).ok() == Some(true) {
                        cands.push(f.zero(!other.msb()));
                    }
                }
                (FpOp::Eq, false) => {
                    cands.push(f.nan());
                    cands.push(fp_from_order_key(f, &rng.sample_urange(&min_k, &max_k)));
                }
                _ => {
                    let want_less = (d.op == FpOp::Lt && want && pos == 0)
                        || (d.op == FpOp::Le && want && pos == 0)
                        || (d.op == FpOp::Lt && !want && pos == 1)
                        || (d.op == FpOp::Le && !want && pos == 1);
                    let k = if want_less {
                        let hi = if BitVec::cmp_unchecked(CmpOp::Ult, &min_k, &ok) {
                            BitVec::bin_unchecked(BinOp::Sub, &ok, &one)
                        } else {
                            min_k
                        };
                        rng.sample_urange(&min_k, &hi)
                    } else {
                        let lo = if BitVec::cmp_unchecked(CmpOp::Ult, &ok, &max_k) {
                            BitVec::bin_unchecked(BinOp::Add, &ok, &one)
                        } else {
                            max_k
                        };
                        rng.sample_urange(&lo, &max_k)
                    };
                    cands.push(fp_from_order_key(f, &k));
                    cands.push(*other);
                }
            }
            try_candidates(&cands)
        }
        FpOp::Add(rm) => {
            let approx = f.sub(rm, t, &s[1 - pos]).ok()?;
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::Mul(rm) => {
            let approx = f.div(rm, t, &s[1 - pos]).ok()?;
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::Div(rm) => {
            let approx = if pos == 0 {
                f.mul(rm, t, &s[1]).ok()?
            } else {
                f.div(rm, &s[0], t).ok()?
            };
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::Sqrt(rm) => {
            let approx = f.mul(rm, t, t).ok()?;
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::Convert { to, rm } => {
            let approx = to.convert(f, rm, t).ok()?;
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::FromSInt(rm) => {
            let approx = f.to_sint(rm, t, s[0].width()).ok()?;
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::FromUInt(rm) => {
            let approx = f.to_uint(rm, t, s[0].width()).ok()?;
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::ToSInt(rm, _) => {
            let approx = f.from_sint(rm, t);
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::ToUInt(rm, _) => {
            let approx = f.from_uint(rm, t);
            try_candidates(&ulp_neighbors(approx))
        }
        FpOp::Min | FpOp::Max => try_candidates(&[*t, f.nan()]),
        _ => None,
    }
}

fn cons_fp(cx: &Context, id: u32, pos: usize, rng: &mut Rng) -> Option<BitVec> {
    let d = cx.fp_desc(id)?;
    let f = d.format;
    if matches!(d.op, FpOp::FromSInt(_) | FpOp::FromUInt(_)) {
        let aw = cx.width_of(cx.node(id).a);
        return Some(rng.random_bv(aw));
    }
    let _ = pos;
    let sp = f.special_values();
    if !sp.is_empty() && rng.coin() {
        Some(sp[rng.usize_below(sp.len())])
    } else {
        Some(rng.random_bv(f.width()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inverse_high_product_handles_the_largest_64_bit_targets() {
        let all = BitVec::ones(Width::W64);
        let largest_high = BitVec::wrapping_from_u64(Width::W64, u64::MAX - 1);
        let mut rng = Rng::new(1);
        assert_eq!(inv_umulhi(&all, &all, &mut rng), None);
        assert_eq!(inv_umulhi(&largest_high, &all, &mut rng), Some(all));
    }
}
