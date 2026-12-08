//! Difference-bound / zone domain (`U(x) - U(y) <= c` and `S(x) - S(y) <= c`) layered inside
//! [`super::constraint::Env`].
//!
//! Two strictly separated integer-embedding zones are maintained per bit-width:
//! - Unsigned (`signed = false`): mathematical integers `U(x) ∈ [0, 2^W - 1]`.
//! - Signed (`signed = true`): mathematical integers `S(x) ∈ [-2^(W-1), 2^(W-1) - 1]`.
//!
//! Every derived inequality tracks exact [`Reliance`] provenance and clamps weights to
//! `±BOUND_MAX` (`±2^124`) so sums of up to three weights can never overflow `i128` at any
//! bit-width `1..=512`. Modular wrap-around is handled soundly: unconditional edges reflect both
//! wrap and non-wrap residues, and exact `s - x == k` tightening fires only when no-wrap is
//! proved.

use crate::expr::{Context, OpCode};
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, Width};

use super::Facts;
use super::constraint::{Env, Reliance, worlds};

/// Maximum variables (including the virtual `ZERO` anchor at index 0) tracked in one zone.
const MAX_ZONE_VARS: usize = 32;
/// Maximum `(Width, signed)` zone tables per `Env`.
const MAX_ZONES: usize = 4;
/// Safe magnitude cap for zone weights (`3 * BOUND_MAX < i128::MAX`).
const BOUND_MAX: i128 = 1i128 << 124;

/// Outcome of a single zone update.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum ZoneStep {
    Unchanged,
    Updated,
    Truncated,
    Infeasible(Reliance),
}

/// Tight facts inferred by zone closure to feed back into `Propagation`.
#[derive(Default, Debug)]
pub(crate) struct ZoneDerived {
    /// Pairwise orderings `(op, a, b, rel)` (`Eq`, `Ult`, `Slt`).
    pub(crate) relations: Vec<(CmpOp, u32, u32, Reliance)>,
    /// Exact modular offsets `(a, b, off, rel)` meaning `a == b + off (mod 2^W)`.
    pub(crate) offsets: Vec<(u32, u32, BitVec, Reliance)>,
    /// Tightened unary facts `(node, facts, rel)`.
    pub(crate) unary: Vec<(u32, Facts, Reliance)>,
}

/// One difference-bound matrix for a fixed `(width, signed)` embedding.
///
/// Index `0` is the virtual zero anchor (`U(0) = S(0) = 0`); indices `1..nodes.len()` are
/// canonical class representatives from `Env::find`. Entry `(u, v) = Some((c, rel))` means
/// `val(u) - val(v) <= c` relying on `rel`.
#[derive(Clone, Debug)]
struct Zone {
    width: Width,
    signed: bool,
    nodes: Vec<u32>,
    entries: Vec<Option<(i128, Reliance)>>,
}

impl Zone {
    fn new(width: Width, signed: bool) -> Self {
        Self {
            width,
            signed,
            nodes: vec![u32::MAX],
            entries: vec![Some((0, Reliance::NONE))],
        }
    }

    #[inline]
    fn dim(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    fn get(&self, u: usize, v: usize) -> Option<(i128, Reliance)> {
        self.entries[u * self.dim() + v]
    }

    #[inline]
    fn set(&mut self, u: usize, v: usize, val: Option<(i128, Reliance)>) {
        let d = self.dim();
        self.entries[u * d + v] = val;
    }

    fn var_idx(&self, node: u32) -> Option<usize> {
        self.nodes
            .iter()
            .skip(1)
            .position(|&n| n == node)
            .map(|p| p + 1)
    }

    /// Returns the index of `node`, inserting it with its domain's natural unary bounds if space
    /// remains and preserving Floyd-Warshall closure.
    fn get_or_add(&mut self, node: u32) -> Option<usize> {
        if let Some(idx) = self.var_idx(node) {
            return Some(idx);
        }
        let old_dim = self.dim();
        if old_dim >= MAX_ZONE_VARS {
            return None;
        }
        let new_dim = old_dim + 1;
        let mut next = vec![None; new_dim * new_dim];
        for i in 0..old_dim {
            let src = &self.entries[i * old_dim..(i + 1) * old_dim];
            next[i * new_dim..i * new_dim + old_dim].copy_from_slice(src);
        }
        self.nodes.push(node);
        self.entries = next;
        let k = old_dim;
        self.set(k, k, Some((0, Reliance::NONE)));

        // Seed natural bit-vector domain bounds against the zero anchor.
        let bits = self.width.bits();
        let (hi, neg_lo) = if !self.signed {
            let hi = if bits <= 124 {
                Some((1i128 << bits) - 1)
            } else {
                None
            };
            (hi, Some(0i128))
        } else if bits <= 124 {
            let half = 1i128 << (bits - 1);
            (Some(half - 1), Some(half))
        } else {
            (None, None)
        };
        if let Some(h) = hi {
            self.set(k, 0, Some((h, Reliance::NONE)));
        }
        if let Some(nl) = neg_lo {
            self.set(0, k, Some((nl, Reliance::NONE)));
        }
        // Maintain closure through the zero anchor for existing variables.
        for j in 1..k {
            if let (Some((k0, _)), Some((z_j, r_zj))) = (self.get(k, 0), self.get(0, j)) {
                let cand = k0 + z_j;
                if cand.abs() <= BOUND_MAX {
                    self.set(k, j, Some((cand, r_zj)));
                }
            }
            if let (Some((j0, r_j0)), Some((z_k, _))) = (self.get(j, 0), self.get(0, k)) {
                let cand = j0 + z_k;
                if cand.abs() <= BOUND_MAX {
                    self.set(j, k, Some((cand, r_j0)));
                }
            }
        }
        Some(k)
    }

    fn record_feedback(&self, i: usize, j: usize, c: i128, rel: Reliance, out: &mut ZoneDerived) {
        if i == j {
            return;
        }
        if i == 0 || j == 0 {
            let idx = if i == 0 { j } else { i };
            let node = self.nodes[idx];
            if let Some(f) = self.unary_facts_at(idx) {
                let r_hi = self.get(idx, 0).map_or(Reliance::NONE, |(_, r)| r);
                let r_lo = self.get(0, idx).map_or(Reliance::NONE, |(_, r)| r);
                out.unary.push((node, f, rel | r_hi | r_lo));
            }
            return;
        }
        let ni = self.nodes[i];
        let nj = self.nodes[j];
        if c < 0 {
            let lt = if self.signed { CmpOp::Slt } else { CmpOp::Ult };
            out.relations.push((lt, ni, nj, rel));
        }
        if let Some((rev, rev_rel)) = self.get(j, i)
            && rev == -c
        {
            let both = rel | rev_rel;
            if c == 0 {
                out.relations.push((CmpOp::Eq, ni, nj, both));
            } else if let Some(off) = i128_to_bv_mod(self.width, c)
                && !off.is_zero()
            {
                out.offsets.push((ni, nj, off, both));
            }
        }
    }

    fn unary_facts_at(&self, idx: usize) -> Option<Facts> {
        let w = self.width;
        let bits = w.bits();
        if !self.signed {
            let lo = self
                .get(0, idx)
                .and_then(|(neg_lo, _)| (-neg_lo).max(0).try_into().ok())
                .and_then(|v: u128| u128_to_bv_exact(w, v))
                .unwrap_or_else(|| BitVec::zero(w));
            let hi = self
                .get(idx, 0)
                .and_then(|(hi, _)| u128::try_from(hi).ok())
                .and_then(|v| u128_to_bv_exact(w, v))
                .unwrap_or_else(|| BitVec::ones(w));
            if lo.is_zero() && hi.is_ones() {
                return None;
            }
            let ur = super::URange::new(lo, hi)?;
            Facts::new(super::KnownBits::unknown(w), ur, super::SRange::full(w))
        } else {
            if bits > 124 {
                return None;
            }
            let min_s = -(1i128 << (bits - 1));
            let max_s = (1i128 << (bits - 1)) - 1;
            let lo_i = self
                .get(0, idx)
                .map_or(min_s, |(neg_lo, _)| (-neg_lo).max(min_s));
            let hi_i = self.get(idx, 0).map_or(max_s, |(hi, _)| hi.min(max_s));
            if lo_i <= min_s && hi_i >= max_s {
                return None;
            }
            let lo = i128_to_bv_mod(w, lo_i)?;
            let hi = i128_to_bv_mod(w, hi_i)?;
            let sr = super::SRange::new(lo, hi)?;
            Facts::new(super::KnownBits::unknown(w), super::URange::full(w), sr)
        }
    }

    fn add_edge(
        &mut self,
        u: usize,
        v: usize,
        c: i128,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        if c.abs() > BOUND_MAX {
            return ZoneStep::Unchanged;
        }
        if u == v {
            return if c < 0 {
                ZoneStep::Infeasible(rel)
            } else {
                ZoneStep::Unchanged
            };
        }
        if let Some((old, _)) = self.get(u, v)
            && old <= c
        {
            return ZoneStep::Unchanged;
        }
        if let Some((rev, rev_rel)) = self.get(v, u)
            && rev + c < 0
        {
            return ZoneStep::Infeasible(rel | rev_rel);
        }
        if *budget == 0 {
            return ZoneStep::Truncated;
        }
        *budget -= 1;

        self.set(u, v, Some((c, rel)));
        self.record_feedback(u, v, c, rel, out);

        let dim = self.dim();
        // Collect active predecessors of `u` and successors of `v` so relaxation only touches
        // reachable pairs.
        let mut preds: [(usize, i128, Reliance); MAX_ZONE_VARS] =
            [(0, 0, Reliance::NONE); MAX_ZONE_VARS];
        let mut np = 0usize;
        for i in 0..dim {
            if let Some((d_iu, r_iu)) = self.get(i, u) {
                preds[np] = (i, d_iu, r_iu);
                np += 1;
            }
        }
        let mut succs: [(usize, i128, Reliance); MAX_ZONE_VARS] =
            [(0, 0, Reliance::NONE); MAX_ZONE_VARS];
        let mut ns = 0usize;
        for j in 0..dim {
            if let Some((d_vj, r_vj)) = self.get(v, j) {
                succs[ns] = (j, d_vj, r_vj);
                ns += 1;
            }
        }

        for &(i, d_iu, r_iu) in &preds[..np] {
            for &(j, d_vj, r_vj) in &succs[..ns] {
                let cand = d_iu + c + d_vj;
                if cand.abs() > BOUND_MAX {
                    continue;
                }
                let new_rel = r_iu | rel | r_vj;
                if i == j {
                    if cand < 0 {
                        return ZoneStep::Infeasible(new_rel);
                    }
                    continue;
                }
                if self.get(i, j).is_some_and(|(old, _)| old <= cand) {
                    continue;
                }
                self.set(i, j, Some((cand, new_rel)));
                if let Some((rev, rev_rel)) = self.get(j, i)
                    && rev + cand < 0
                {
                    return ZoneStep::Infeasible(new_rel | rev_rel);
                }
                self.record_feedback(i, j, cand, new_rel, out);
            }
        }
        ZoneStep::Updated
    }

    fn merge_nodes(
        &mut self,
        lo: u32,
        hi: u32,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let Some(idx_hi) = self.var_idx(hi) else {
            return ZoneStep::Unchanged;
        };
        if let Some(idx_lo) = self.var_idx(lo) {
            if idx_lo == idx_hi {
                return ZoneStep::Unchanged;
            }
            let s1 = self.add_edge(idx_lo, idx_hi, 0, rel, budget, out);
            if matches!(s1, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return s1;
            }
            let s2 = self.add_edge(idx_hi, idx_lo, 0, rel, budget, out);
            if matches!(s2, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return s2;
            }
            // Remove `idx_hi` by swapping with the last row/col.
            self.remove_var(idx_hi);
            ZoneStep::Updated
        } else {
            self.nodes[idx_hi] = lo;
            let dim = self.dim();
            for j in 0..dim {
                if j == idx_hi {
                    continue;
                }
                if let Some((c, r)) = self.get(idx_hi, j) {
                    self.set(idx_hi, j, Some((c, r | rel)));
                }
                if let Some((c, r)) = self.get(j, idx_hi) {
                    self.set(j, idx_hi, Some((c, r | rel)));
                }
            }
            ZoneStep::Updated
        }
    }

    fn remove_var(&mut self, idx: usize) {
        let old_dim = self.dim();
        let last = old_dim - 1;
        if idx != last {
            self.nodes[idx] = self.nodes[last];
            for j in 0..old_dim {
                let v = self.get(last, j);
                self.set(idx, j, v);
            }
            for i in 0..old_dim {
                let v = self.get(i, last);
                self.set(i, idx, v);
            }
        }
        let new_dim = old_dim - 1;
        let mut next = vec![None; new_dim * new_dim];
        for i in 0..new_dim {
            let src = &self.entries[i * old_dim..i * old_dim + new_dim];
            next[i * new_dim..i * new_dim + new_dim].copy_from_slice(src);
        }
        self.nodes.pop();
        self.entries = next;
    }

    /// `val(u) - val(v) <= c` (if known).
    fn diff_bound(&self, u: u32, v: u32) -> Option<(i128, Reliance)> {
        if u == v {
            return Some((0, Reliance::NONE));
        }
        let iu = self.var_idx(u)?;
        let iv = self.var_idx(v)?;
        self.get(iu, iv)
    }

    /// `val(u) <= hi` (if known).
    fn upper(&self, u: u32) -> Option<(i128, Reliance)> {
        let iu = self.var_idx(u)?;
        self.get(iu, 0)
    }

    /// `val(u) >= lo` (returns `(lo, rel)` where `0 - val(u) <= -lo`).
    fn lower(&self, u: u32) -> Option<(i128, Reliance)> {
        let iu = self.var_idx(u)?;
        let (neg_lo, rel) = self.get(0, iu)?;
        Some((-neg_lo, rel))
    }
}

/// Collection of bounded difference-bound zones keyed by `(Width, signed)`.
#[derive(Clone, Debug, Default)]
pub(crate) struct ZoneTable {
    zones: Vec<Zone>,
}

impl ZoneTable {
    pub(crate) fn is_empty(&self) -> bool {
        self.zones.is_empty()
    }

    fn find_zone(&self, width: Width, signed: bool) -> Option<&Zone> {
        self.zones
            .iter()
            .find(|z| z.width == width && z.signed == signed)
    }

    fn get_or_create(&mut self, width: Width, signed: bool) -> Option<&mut Zone> {
        if let Some(pos) = self
            .zones
            .iter()
            .position(|z| z.width == width && z.signed == signed)
        {
            return Some(&mut self.zones[pos]);
        }
        if self.zones.len() >= MAX_ZONES {
            return None;
        }
        self.zones.push(Zone::new(width, signed));
        self.zones.last_mut()
    }

    #[allow(clippy::too_many_arguments)]
    fn add_var_edge(
        &mut self,
        width: Width,
        signed: bool,
        u: u32,
        v: u32,
        c: i128,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let Some(z) = self.get_or_create(width, signed) else {
            return ZoneStep::Unchanged;
        };
        let (Some(iu), Some(iv)) = (z.get_or_add(u), z.get_or_add(v)) else {
            return ZoneStep::Unchanged;
        };
        z.add_edge(iu, iv, c, rel, budget, out)
    }

    #[allow(clippy::too_many_arguments)]
    fn add_unary_upper(
        &mut self,
        width: Width,
        signed: bool,
        u: u32,
        hi: i128,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let Some(z) = self.get_or_create(width, signed) else {
            return ZoneStep::Unchanged;
        };
        let Some(iu) = z.get_or_add(u) else {
            return ZoneStep::Unchanged;
        };
        z.add_edge(iu, 0, hi, rel, budget, out)
    }

    #[allow(clippy::too_many_arguments)]
    fn add_unary_lower(
        &mut self,
        width: Width,
        signed: bool,
        u: u32,
        lo: i128,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let Some(z) = self.get_or_create(width, signed) else {
            return ZoneStep::Unchanged;
        };
        let Some(iu) = z.get_or_add(u) else {
            return ZoneStep::Unchanged;
        };
        z.add_edge(0, iu, -lo, rel, budget, out)
    }

    /// Rekeys `hi` onto `lo` across all zones when two equivalence classes merge.
    pub(crate) fn merge_nodes(
        &mut self,
        lo: u32,
        hi: u32,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let mut any = false;
        for z in &mut self.zones {
            match z.merge_nodes(lo, hi, rel, budget, out) {
                ZoneStep::Infeasible(r) => return ZoneStep::Infeasible(r),
                ZoneStep::Truncated => return ZoneStep::Truncated,
                ZoneStep::Updated => any = true,
                ZoneStep::Unchanged => {}
            }
        }
        if any {
            ZoneStep::Updated
        } else {
            ZoneStep::Unchanged
        }
    }

    /// Feeds unary `Facts` of a node into existing zones that mention it (or creates one if
    /// already tracked).
    pub(crate) fn record_unary_facts(
        &mut self,
        rep: u32,
        f: &Facts,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let w = f.width();
        let mut any = false;
        if let Some(z) = self
            .zones
            .iter_mut()
            .find(|z| z.width == w && !z.signed && z.var_idx(rep).is_some())
        {
            let idx = z.var_idx(rep).unwrap();
            if let Some(lo) = bv_to_u128_capped(&f.urange.lo()) {
                match z.add_edge(0, idx, -lo, rel, budget, out) {
                    ZoneStep::Infeasible(r) => return ZoneStep::Infeasible(r),
                    ZoneStep::Truncated => return ZoneStep::Truncated,
                    ZoneStep::Updated => any = true,
                    ZoneStep::Unchanged => {}
                }
            }
            if let Some(hi) = bv_to_u128_capped(&f.urange.hi()) {
                match z.add_edge(idx, 0, hi, rel, budget, out) {
                    ZoneStep::Infeasible(r) => return ZoneStep::Infeasible(r),
                    ZoneStep::Truncated => return ZoneStep::Truncated,
                    ZoneStep::Updated => any = true,
                    ZoneStep::Unchanged => {}
                }
            }
        }
        if let Some(z) = self
            .zones
            .iter_mut()
            .find(|z| z.width == w && z.signed && z.var_idx(rep).is_some())
        {
            let idx = z.var_idx(rep).unwrap();
            if let Some(lo) = bv_to_s128_capped(&f.srange.lo()) {
                match z.add_edge(0, idx, -lo, rel, budget, out) {
                    ZoneStep::Infeasible(r) => return ZoneStep::Infeasible(r),
                    ZoneStep::Truncated => return ZoneStep::Truncated,
                    ZoneStep::Updated => any = true,
                    ZoneStep::Unchanged => {}
                }
            }
            if let Some(hi) = bv_to_s128_capped(&f.srange.hi()) {
                match z.add_edge(idx, 0, hi, rel, budget, out) {
                    ZoneStep::Infeasible(r) => return ZoneStep::Infeasible(r),
                    ZoneStep::Truncated => return ZoneStep::Truncated,
                    ZoneStep::Updated => any = true,
                    ZoneStep::Unchanged => {}
                }
            }
        }
        if any {
            ZoneStep::Updated
        } else {
            ZoneStep::Unchanged
        }
    }

    /// Records a holding ordering comparison `op(a, b)` (`holds` already applied via `holding` or
    /// passed raw), along with exact wrap-safe modular theorems on constant-offset additions,
    /// LLVM range-check idioms `(x - y) <=u c`, and non-constant `nuw` additions.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_cmp(
        cx: &Context,
        env: &mut Env,
        op: CmpOp,
        a: u32,
        b: u32,
        holds: bool,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let (held, swap) = match (op, holds) {
            (CmpOp::Eq, true) | (CmpOp::Ne, false) => (CmpOp::Eq, false),
            (CmpOp::Eq, false) | (CmpOp::Ne, true) => return ZoneStep::Unchanged,
            (CmpOp::Ult, true) => (CmpOp::Ult, false),
            (CmpOp::Ult, false) => (CmpOp::Ule, true),
            (CmpOp::Ule, true) => (CmpOp::Ule, false),
            (CmpOp::Ule, false) => (CmpOp::Ult, true),
            (CmpOp::Slt, true) => (CmpOp::Slt, false),
            (CmpOp::Slt, false) => (CmpOp::Sle, true),
            (CmpOp::Sle, true) => (CmpOp::Sle, false),
            (CmpOp::Sle, false) => (CmpOp::Slt, true),
        };
        let (x, y) = if swap { (b, a) } else { (a, b) };
        let w = cx.width_of(x);

        let ((rx, rx_rel), (ry, ry_rel)) = (env.find(x), env.find(y));
        let all = rel | rx_rel | ry_rel;

        // Constant-operand comparisons become unary bounds in the zone.
        if let Some(cv) = cx.const_val(y) {
            let step = match held {
                CmpOp::Ule | CmpOp::Ult => {
                    if let Some(cu) = bv_to_u128_capped(&cv) {
                        let hi = if held == CmpOp::Ult { cu - 1 } else { cu };
                        env.zones
                            .add_unary_upper(w, false, rx, hi, all, budget, out)
                    } else {
                        ZoneStep::Unchanged
                    }
                }
                CmpOp::Sle | CmpOp::Slt => {
                    if let Some(cs) = bv_to_s128_capped(&cv) {
                        let hi = if held == CmpOp::Slt { cs - 1 } else { cs };
                        env.zones.add_unary_upper(w, true, rx, hi, all, budget, out)
                    } else {
                        ZoneStep::Unchanged
                    }
                }
                CmpOp::Eq => ZoneStep::Unchanged,
                CmpOp::Ne => ZoneStep::Unchanged,
            };
            if matches!(step, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return step;
            }
            // LLVM range-check idiom: `(u - v) <=u c` unconditionally implies `U(u) - U(v) <= U(c)`.
            if matches!(held, CmpOp::Ule | CmpOp::Ult)
                && let Some(cu) = bv_to_u128_capped(&cv)
                && let Some((u, v)) = as_sub(cx, x)
            {
                let bound = if held == CmpOp::Ult { cu - 1 } else { cu };
                if bound >= 0 {
                    let ((ru, ru_r), (rv, rv_r)) = (env.find(u), env.find(v));
                    let s = env.zones.add_var_edge(
                        w,
                        false,
                        ru,
                        rv,
                        bound,
                        all | ru_r | rv_r,
                        budget,
                        out,
                    );
                    if matches!(s, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                        return s;
                    }
                }
            }
            // Also seed wrap-safe offset edges for `x = base + k` when `x` is bounded against `c`.
            let s = Self::link_offset_node(cx, env, x, false, all, budget, out);
            if matches!(s, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return s;
            }
            let s = Self::link_offset_node(cx, env, x, true, all, budget, out);
            if matches!(s, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return s;
            }
            return ZoneStep::Updated;
        }
        if let Some(cv) = cx.const_val(x) {
            let step = match held {
                CmpOp::Ule | CmpOp::Ult => {
                    if let Some(cu) = bv_to_u128_capped(&cv) {
                        let lo = if held == CmpOp::Ult { cu + 1 } else { cu };
                        env.zones
                            .add_unary_lower(w, false, ry, lo, all, budget, out)
                    } else {
                        ZoneStep::Unchanged
                    }
                }
                CmpOp::Sle | CmpOp::Slt => {
                    if let Some(cs) = bv_to_s128_capped(&cv) {
                        let lo = if held == CmpOp::Slt { cs + 1 } else { cs };
                        env.zones.add_unary_lower(w, true, ry, lo, all, budget, out)
                    } else {
                        ZoneStep::Unchanged
                    }
                }
                CmpOp::Eq | CmpOp::Ne => ZoneStep::Unchanged,
            };
            if matches!(step, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return step;
            }
            let s = Self::link_offset_node(cx, env, y, false, all, budget, out);
            if matches!(s, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return s;
            }
            let s = Self::link_offset_node(cx, env, y, true, all, budget, out);
            if matches!(s, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return s;
            }
            return ZoneStep::Updated;
        }

        // Pairwise ordering between two non-constant expressions.
        let (signed, c) = match held {
            CmpOp::Ule => (false, 0i128),
            CmpOp::Ult => (false, -1i128),
            CmpOp::Sle => (true, 0i128),
            CmpOp::Slt => (true, -1i128),
            CmpOp::Eq | CmpOp::Ne => return ZoneStep::Unchanged,
        };
        let s = env
            .zones
            .add_var_edge(w, signed, rx, ry, c, all, budget, out);
        if matches!(s, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
            return s;
        }
        // Seed known unary facts on `rx` and `ry` if already in `env.assumed`.
        if let Some(&(fx, rfx)) = env.assumed.get(&rx) {
            let su = env.zones.record_unary_facts(rx, &fx, rfx, budget, out);
            if matches!(su, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return su;
            }
        }
        if let Some(&(fy, rfy)) = env.assumed.get(&ry) {
            let su = env.zones.record_unary_facts(ry, &fy, rfy, budget, out);
            if matches!(su, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return su;
            }
        }

        // Link constant-offset nodes (`x = base + k`, `y = base + k`) using the wrap-safe theorem.
        for node in [x, y] {
            let ls = Self::link_offset_node(cx, env, node, signed, all, budget, out);
            if matches!(ls, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return ls;
            }
        }

        // Non-constant `nuw` addition: `x <=u (x + z)` (or `z <=u (x + z)`) holds iff
        // `U(x) + U(z) < 2^W`, giving exact non-wrapping difference bounds on both addends.
        if !signed
            && held == CmpOp::Ule
            && cx.node(y).op == OpCode::Add
            && cx.const_val(cx.node(y).a).is_none()
            && cx.const_val(cx.node(y).b).is_none()
        {
            let yn = cx.node(y);
            let ((ra, ra_r), (rb, rb_r)) = (env.find(yn.a), env.find(yn.b));
            if rx == ra || rx == rb {
                let s1 = Self::link_nuw_add(env, w, ry, ra, rb, all | ra_r | rb_r, budget, out);
                if matches!(s1, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s1;
                }
            }
        }

        // Cross-domain sign bridge: if `rx` and `ry` have matching known sign bits,
        // `U(rx) - U(ry) == S(rx) - S(ry)`.
        Self::bridge_same_sign(env, w, rx, ry, signed, c, all, budget, out)
    }

    /// Links `s = base + k` (constant `k != 0`) into `UZone` or `SZone` using the exact modular
    /// wrap theorem: unconditional residue bounds + conditional no-wrap / guaranteed-wrap
    /// tightening.
    fn link_offset_node(
        cx: &Context,
        env: &mut Env,
        s: u32,
        signed: bool,
        trigger_rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let Some((base, k)) = as_add_const(cx, s) else {
            return ZoneStep::Unchanged;
        };
        if k.is_zero() {
            return ZoneStep::Unchanged;
        }
        let w = k.width();
        let ((rs, rs_r), (rb, rb_r)) = (env.find(s), env.find(base));
        if rs == rb {
            return ZoneStep::Unchanged;
        }
        let base_rel = trigger_rel | rs_r | rb_r;
        let pow2 = width_pow2(w);

        if !signed {
            // `U((x + k) mod 2^W) - U(x) ∈ { uk, uk - 2^W }`.
            let Some(uk) = bv_to_u128_capped(&k) else {
                // `k` is huge (e.g., `x - m` where `m = -k` is small at wide width `W > 124`).
                let neg_k = BitVec::un_unchecked(UnOp::Neg, &k);
                let Some(m) = bv_to_u128_capped(&neg_k) else {
                    return ZoneStep::Unchanged;
                };
                // Unconditional: `U(x) - U(x - m) <= m`.
                let s1 = env
                    .zones
                    .add_var_edge(w, false, rb, rs, m, base_rel, budget, out);
                if matches!(s1, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s1;
                }
                // Conditional no-borrow (`x - m <=u x` or `U(x) >= m`): `U(s) - U(x) <= -m`.
                if let Some(nw_rel) = no_sub_borrow_rel(env, w, base, s, &neg_k, m) {
                    return env.zones.add_var_edge(
                        w,
                        false,
                        rs,
                        rb,
                        -m,
                        base_rel | nw_rel,
                        budget,
                        out,
                    );
                }
                return ZoneStep::Updated;
            };
            // Unconditional: `U(s) - U(x) <= uk`.
            let s1 = env
                .zones
                .add_var_edge(w, false, rs, rb, uk, base_rel, budget, out);
            if matches!(s1, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                return s1;
            }
            // Unconditional wrap bound when `2^W` fits: `U(x) - U(s) <= 2^W - uk`.
            if let Some(p2) = pow2 {
                let s2 = env
                    .zones
                    .add_var_edge(w, false, rb, rs, p2 - uk, base_rel, budget, out);
                if matches!(s2, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s2;
                }
            }
            // Conditional no-wrap (`U(x) + uk < 2^W`, or `x <=u s`, or `U(s) >= uk`):
            // exact `U(x) - U(s) <= -uk`.
            if let Some(nw_rel) = no_uadd_wrap_rel(env, w, base, s, &k, uk) {
                let s3 =
                    env.zones
                        .add_var_edge(w, false, rb, rs, -uk, base_rel | nw_rel, budget, out);
                if matches!(s3, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s3;
                }
            } else if let Some(p2) = pow2
                && let Some(wr_rel) = guaranteed_uadd_wrap_rel(env, w, base, s, p2 - uk)
            {
                // Guaranteed wrap (`U(x) >= 2^W - uk` or `s <u x`): exact `U(s) - U(x) <= uk - 2^W`.
                let s4 = env.zones.add_var_edge(
                    w,
                    false,
                    rs,
                    rb,
                    uk - p2,
                    base_rel | wr_rel,
                    budget,
                    out,
                );
                if matches!(s4, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s4;
                }
            }
            ZoneStep::Updated
        } else {
            let Some(sk) = bv_to_s128_capped(&k) else {
                return ZoneStep::Unchanged;
            };
            if sk > 0 {
                let s1 = env
                    .zones
                    .add_var_edge(w, true, rs, rb, sk, base_rel, budget, out);
                if matches!(s1, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s1;
                }
                if let Some(p2) = pow2 {
                    let s2 =
                        env.zones
                            .add_var_edge(w, true, rb, rs, p2 - sk, base_rel, budget, out);
                    if matches!(s2, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                        return s2;
                    }
                }
                if let Some(nw_rel) = no_sadd_pos_overflow_rel(env, w, base, s, sk) {
                    let s3 = env.zones.add_var_edge(
                        w,
                        true,
                        rb,
                        rs,
                        -sk,
                        base_rel | nw_rel,
                        budget,
                        out,
                    );
                    if matches!(s3, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                        return s3;
                    }
                }
            } else {
                // `sk < 0` (including `sk = SMIN` and `W = 1`).
                let s1 = env
                    .zones
                    .add_var_edge(w, true, rb, rs, -sk, base_rel, budget, out);
                if matches!(s1, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s1;
                }
                if let Some(p2) = pow2 {
                    let s2 =
                        env.zones
                            .add_var_edge(w, true, rs, rb, p2 + sk, base_rel, budget, out);
                    if matches!(s2, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                        return s2;
                    }
                }
                if let Some(nw_rel) = no_sadd_neg_underflow_rel(env, w, base, s, sk) {
                    let s3 =
                        env.zones
                            .add_var_edge(w, true, rs, rb, sk, base_rel | nw_rel, budget, out);
                    if matches!(s3, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                        return s3;
                    }
                }
            }
            ZoneStep::Updated
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn link_nuw_add(
        env: &mut Env,
        w: Width,
        sum_rep: u32,
        ra: u32,
        rb: u32,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        // `U(sum) = U(a) + U(b)` without wrap: `U(a) - U(sum) <= -lo(b)` and `U(sum) - U(a) <= hi(b)`.
        for (x, other) in [(ra, rb), (rb, ra)] {
            let lo_other = env
                .zones
                .find_zone(w, false)
                .and_then(|z| z.lower(other))
                .or_else(|| {
                    env.assumed
                        .get(&other)
                        .and_then(|(f, r)| bv_to_u128_capped(&f.urange.lo()).map(|v| (v, *r)))
                });
            if let Some((lo, r_lo)) = lo_other {
                let s = env
                    .zones
                    .add_var_edge(w, false, x, sum_rep, -lo, rel | r_lo, budget, out);
                if matches!(s, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s;
                }
            }
            let hi_other = env
                .zones
                .find_zone(w, false)
                .and_then(|z| z.upper(other))
                .or_else(|| {
                    env.assumed
                        .get(&other)
                        .and_then(|(f, r)| bv_to_u128_capped(&f.urange.hi()).map(|v| (v, *r)))
                });
            if let Some((hi, r_hi)) = hi_other {
                let s = env
                    .zones
                    .add_var_edge(w, false, sum_rep, x, hi, rel | r_hi, budget, out);
                if matches!(s, ZoneStep::Infeasible(_) | ZoneStep::Truncated) {
                    return s;
                }
            }
        }
        ZoneStep::Updated
    }

    #[allow(clippy::too_many_arguments)]
    fn bridge_same_sign(
        env: &mut Env,
        w: Width,
        rx: u32,
        ry: u32,
        from_signed: bool,
        c: i128,
        rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let sign_of = |rep: u32| -> Option<(bool, Reliance)> {
            let (f, r) = env.assumed.get(&rep)?;
            let kb = f.known();
            if kb.known_zero().msb() {
                Some((false, *r))
            } else if kb.known_one().msb() {
                Some((true, *r))
            } else {
                None
            }
        };
        if let (Some((sx, rx_s)), Some((sy, ry_s))) = (sign_of(rx), sign_of(ry))
            && sx == sy
        {
            return env.zones.add_var_edge(
                w,
                !from_signed,
                rx,
                ry,
                c,
                rel | rx_s | ry_s,
                budget,
                out,
            );
        }
        ZoneStep::Unchanged
    }

    /// Re-checks wrap-safe offset links for existing nodes in the `(width, signed)` zone so
    /// unary bounds added *after* an offset comparison still tighten `s - base == k`.
    pub(crate) fn refresh_offset_links(
        cx: &Context,
        env: &mut Env,
        width: Width,
        trigger_rel: Reliance,
        budget: &mut u32,
        out: &mut ZoneDerived,
    ) -> ZoneStep {
        let mut any = false;
        for signed in [false, true] {
            let nodes: Vec<u32> = match env.zones.find_zone(width, signed) {
                Some(z) => z.nodes.iter().skip(1).copied().collect(),
                None => continue,
            };
            for node in nodes {
                match Self::link_offset_node(cx, env, node, signed, trigger_rel, budget, out) {
                    ZoneStep::Infeasible(r) => return ZoneStep::Infeasible(r),
                    ZoneStep::Truncated => return ZoneStep::Truncated,
                    ZoneStep::Updated => any = true,
                    ZoneStep::Unchanged => {}
                }
            }
        }
        if any {
            ZoneStep::Updated
        } else {
            ZoneStep::Unchanged
        }
    }

    /// Queries the zone table to decide `op(a, b)` (`Eq`, `Ne`, `Ult`, `Ule`, `Slt`, `Sle`),
    /// peeling constant offsets and applying wrap-safe modular root exclusion for `Eq`/`Ne` and
    /// no-wrap-guarded ordering for `<`/`<=`.
    pub(crate) fn decide_cmp(
        &self,
        cx: &Context,
        env: &Env,
        op: CmpOp,
        a: u32,
        b: u32,
    ) -> Option<(bool, Reliance)> {
        self.decide_cmp_inner(cx, env, op, a, b)
            .filter(|&(_, r)| !r.is_none())
    }

    fn decide_cmp_inner(
        &self,
        cx: &Context,
        env: &Env,
        op: CmpOp,
        a: u32,
        b: u32,
    ) -> Option<(bool, Reliance)> {
        if self.zones.is_empty() {
            return None;
        }
        let w = cx.width_of(a);
        let ((ra, ra_r), (rb, rb_r)) = (env.find(a), env.find(b));

        // 1. Direct query on canonical representatives `(ra, rb)` (handles constant operands too).
        if let Some(ans) = self.decide_direct(cx, w, op, ra, rb, ra_r | rb_r) {
            return Some(ans);
        }

        // 2. Peel constant offsets `a == a0 + ka` and `b == b0 + kb` (both syntactic and `offset_of`).
        let (a0, ka, ka_r) = peel_const_offset(cx, env, a, w);
        let (b0, kb, kb_r) = peel_const_offset(cx, env, b, w);
        if a0 == ra && b0 == rb && ka.is_zero() && kb.is_zero() {
            return None;
        }
        let ((ra0, ra0_r), (rb0, rb0_r)) = (env.find(a0), env.find(b0));
        let base_rel = ka_r | kb_r | ra0_r | rb0_r;

        // `a0 + ka == b0 + kb (mod 2^W)` — wrap-safe root exclusion (NO `nuw` needed!).
        if matches!(op, CmpOp::Eq | CmpOp::Ne) {
            let delta = BitVec::bin_unchecked(BinOp::Sub, &kb, &ka);
            if ra0 == rb0 {
                let eq = delta.is_zero();
                return Some((if op == CmpOp::Eq { eq } else { !eq }, base_rel));
            }
            if let Some(r_ex) = self.exclude_mod_diff(w, ra0, rb0, &delta) {
                let eq = false;
                return Some((if op == CmpOp::Eq { eq } else { !eq }, base_rel | r_ex));
            }
            return None;
        }

        // Ordering on offset-peeled operands: requires proven no-wrap on BOTH `a0 + ka` and `b0 + kb`.
        let signed = matches!(op, CmpOp::Slt | CmpOp::Sle);
        let z = self.find_zone(w, signed)?;
        if !signed {
            let (ka_i, nw_a) = prove_offset_nowrap_u(env, z, w, a, ra0, &ka)?;
            let (kb_i, nw_b) = prove_offset_nowrap_u(env, z, w, b, rb0, &kb)?;
            // `U(a0) + ka_i` vs `U(b0) + kb_i`  <=>  `U(a0) - U(b0)` vs `kb_i - ka_i`.
            let rhs = kb_i - ka_i;
            let rel_nw = base_rel | nw_a | nw_b;
            decide_diff_order(z, op, ra0, rb0, rhs, rel_nw)
        } else {
            let (ka_i, nw_a) = prove_offset_nowrap_s(env, z, w, a, ra0, &ka)?;
            let (kb_i, nw_b) = prove_offset_nowrap_s(env, z, w, b, rb0, &kb)?;
            let rhs = kb_i - ka_i;
            let rel_nw = base_rel | nw_a | nw_b;
            decide_diff_order(z, op, ra0, rb0, rhs, rel_nw)
        }
    }

    fn decide_direct(
        &self,
        cx: &Context,
        w: Width,
        op: CmpOp,
        ra: u32,
        rb: u32,
        base_rel: Reliance,
    ) -> Option<(bool, Reliance)> {
        // Constant RHS/LHS against a zone variable.
        if let Some(cv) = cx.const_val(rb) {
            match op {
                CmpOp::Ule | CmpOp::Ult => {
                    let z = self.find_zone(w, false)?;
                    let cu = bv_to_u128_capped(&cv)?;
                    if let Some((hi, r)) = z.upper(ra)
                        && (if op == CmpOp::Ult { hi < cu } else { hi <= cu })
                    {
                        return Some((true, base_rel | r));
                    }
                    if let Some((lo, r)) = z.lower(ra)
                        && (if op == CmpOp::Ult { lo >= cu } else { lo > cu })
                    {
                        return Some((false, base_rel | r));
                    }
                }
                CmpOp::Sle | CmpOp::Slt => {
                    let z = self.find_zone(w, true)?;
                    let cs = bv_to_s128_capped(&cv)?;
                    if let Some((hi, r)) = z.upper(ra)
                        && (if op == CmpOp::Slt { hi < cs } else { hi <= cs })
                    {
                        return Some((true, base_rel | r));
                    }
                    if let Some((lo, r)) = z.lower(ra)
                        && (if op == CmpOp::Slt { lo >= cs } else { lo > cs })
                    {
                        return Some((false, base_rel | r));
                    }
                }
                CmpOp::Eq | CmpOp::Ne => {
                    if let Some(z) = self.find_zone(w, false)
                        && let Some(cu) = bv_to_u128_capped(&cv)
                    {
                        if let Some((hi, r)) = z.upper(ra)
                            && hi < cu
                        {
                            return Some((op == CmpOp::Ne, base_rel | r));
                        }
                        if let Some((lo, r)) = z.lower(ra)
                            && lo > cu
                        {
                            return Some((op == CmpOp::Ne, base_rel | r));
                        }
                        if let (Some((lo, r1)), Some((hi, r2))) = (z.lower(ra), z.upper(ra))
                            && lo == hi
                            && lo == cu
                        {
                            return Some((op == CmpOp::Eq, base_rel | r1 | r2));
                        }
                    }
                    if let Some(z) = self.find_zone(w, true)
                        && let Some(cs) = bv_to_s128_capped(&cv)
                    {
                        if let Some((hi, r)) = z.upper(ra)
                            && hi < cs
                        {
                            return Some((op == CmpOp::Ne, base_rel | r));
                        }
                        if let Some((lo, r)) = z.lower(ra)
                            && lo > cs
                        {
                            return Some((op == CmpOp::Ne, base_rel | r));
                        }
                        if let (Some((lo, r1)), Some((hi, r2))) = (z.lower(ra), z.upper(ra))
                            && lo == hi
                            && lo == cs
                        {
                            return Some((op == CmpOp::Eq, base_rel | r1 | r2));
                        }
                    }
                }
            }
            return None;
        }
        if let Some(cv) = cx.const_val(ra) {
            let (swapped_op, negate) = match op {
                CmpOp::Eq => (CmpOp::Eq, false),
                CmpOp::Ne => (CmpOp::Ne, false),
                CmpOp::Ult => (CmpOp::Ule, true),
                CmpOp::Ule => (CmpOp::Ult, true),
                CmpOp::Slt => (CmpOp::Sle, true),
                CmpOp::Sle => (CmpOp::Slt, true),
            };
            let _ = cv;
            let (ans, rel) = self.decide_direct(cx, w, swapped_op, rb, ra, base_rel)?;
            return Some((if negate { !ans } else { ans }, rel));
        }

        // Pairwise non-constant query.
        match op {
            CmpOp::Ule | CmpOp::Ult => {
                let z = self.find_zone(w, false)?;
                decide_diff_order(z, op, ra, rb, 0, base_rel)
            }
            CmpOp::Sle | CmpOp::Slt => {
                let z = self.find_zone(w, true)?;
                decide_diff_order(z, op, ra, rb, 0, base_rel)
            }
            CmpOp::Eq | CmpOp::Ne => {
                for signed in [false, true] {
                    let Some(z) = self.find_zone(w, signed) else {
                        continue;
                    };
                    if let Some((hi, r)) = z.diff_bound(ra, rb)
                        && hi < 0
                    {
                        return Some((op == CmpOp::Ne, base_rel | r));
                    }
                    if let Some((lo, r)) = z.diff_bound(rb, ra)
                        && lo < 0
                    {
                        return Some((op == CmpOp::Ne, base_rel | r));
                    }
                    if let (Some((hi, r1)), Some((lo, r2))) =
                        (z.diff_bound(ra, rb), z.diff_bound(rb, ra))
                        && hi == 0
                        && lo == 0
                    {
                        return Some((op == CmpOp::Eq, base_rel | r1 | r2));
                    }
                }
                None
            }
        }
    }

    /// Returns `Some(rel)` if the zones prove `u - v != delta (mod 2^W)` unconditionally (even
    /// across wrap-around).
    fn exclude_mod_diff(&self, w: Width, u: u32, v: u32, delta: &BitVec) -> Option<Reliance> {
        let pow2 = width_pow2(w);
        if let Some(z) = self.find_zone(w, false)
            && let (Some((hi, r_hi)), Some((neg_lo, r_lo))) =
                (z.diff_bound(u, v), z.diff_bound(v, u))
        {
            // `-neg_lo <= U(u) - U(v) <= hi`.
            let lo = -neg_lo;
            if delta.is_zero() {
                if hi < 0 {
                    return Some(r_hi);
                }
                if lo > 0 {
                    return Some(r_lo);
                }
            } else if let Some(du) = bv_to_u128_capped(delta) {
                // Modular solutions for `U(u) - U(v) ≡ du (mod 2^W)` are `du` and `du - 2^W`.
                let excl_pos = du > hi || du < lo;
                let excl_wrap = match pow2 {
                    Some(p2) => {
                        let wroot = du - p2;
                        wroot < lo || wroot > hi
                    }
                    // For `W >= 125`, `2^W >= 2 * 2^124`. Whenever `du < BOUND_MAX` and
                    // `neg_lo <= BOUND_MAX`, `du - 2^W < -BOUND_MAX <= lo` holds strictly.
                    None => du < BOUND_MAX && neg_lo <= BOUND_MAX,
                };
                if excl_pos && excl_wrap {
                    return Some(r_hi | r_lo);
                }
            } else {
                // Small-negative `delta = -m` (`m = -delta` fits `u128`): solutions are `-m` and `2^W - m`.
                let neg_d = BitVec::un_unchecked(UnOp::Neg, delta);
                if let Some(m) = bv_to_u128_capped(&neg_d) {
                    let excl_neg = -m < lo || -m > hi;
                    let excl_wrap = match pow2 {
                        Some(p2) => {
                            let wroot = p2 - m;
                            wroot < lo || wroot > hi
                        }
                        None => m < BOUND_MAX && hi <= BOUND_MAX,
                    };
                    if excl_neg && excl_wrap {
                        return Some(r_hi | r_lo);
                    }
                }
            }
        }
        if let Some(z) = self.find_zone(w, true)
            && let (Some((hi, r_hi)), Some((neg_lo, r_lo))) =
                (z.diff_bound(u, v), z.diff_bound(v, u))
        {
            let lo = -neg_lo;
            if delta.is_zero() {
                if hi < 0 {
                    return Some(r_hi);
                }
                if lo > 0 {
                    return Some(r_lo);
                }
            } else if let Some(ds) = bv_to_s128_capped(delta) {
                // Solutions for `S(u) - S(v) ≡ ds (mod 2^W)` are `ds` and `ds ∓ 2^W`.
                let excl_main = ds > hi || ds < lo;
                let excl_wrap = match pow2 {
                    Some(p2) => {
                        let w1 = ds - p2;
                        let w2 = ds + p2;
                        (w1 < lo || w1 > hi) && (w2 < lo || w2 > hi)
                    }
                    None => ds.abs() < BOUND_MAX && hi <= BOUND_MAX && neg_lo <= BOUND_MAX,
                };
                if excl_main && excl_wrap {
                    return Some(r_hi | r_lo);
                }
            }
        }
        None
    }
}

fn decide_diff_order(
    z: &Zone,
    op: CmpOp,
    u: u32,
    v: u32,
    rhs: i128,
    base_rel: Reliance,
) -> Option<(bool, Reliance)> {
    let strict = matches!(op, CmpOp::Ult | CmpOp::Slt);
    // `val(u) - val(v) <= rhs` (or `< rhs`):
    if let Some((hi, r)) = z.diff_bound(u, v) {
        if strict {
            if hi < rhs {
                return Some((true, base_rel | r));
            }
        } else if hi <= rhs {
            return Some((true, base_rel | r));
        }
    }
    // Refutation: `val(v) - val(u) <= rev` => `val(u) - val(v) >= -rev`.
    if let Some((rev, r)) = z.diff_bound(v, u) {
        let lo = -rev;
        if strict {
            if lo >= rhs {
                return Some((false, base_rel | r));
            }
        } else if lo > rhs {
            return Some((false, base_rel | r));
        }
    }
    None
}

fn as_add_const(cx: &Context, id: u32) -> Option<(u32, BitVec)> {
    let n = cx.node(id);
    match n.op {
        OpCode::Add => {
            if let Some(c) = cx.const_val(n.b) {
                Some((n.a, c))
            } else {
                cx.const_val(n.a).map(|c| (n.b, c))
            }
        }
        OpCode::Sub => cx
            .const_val(n.b)
            .map(|c| (n.a, BitVec::un_unchecked(UnOp::Neg, &c))),
        _ => None,
    }
}

fn as_sub(cx: &Context, id: u32) -> Option<(u32, u32)> {
    let n = cx.node(id);
    match n.op {
        OpCode::Sub => Some((n.a, n.b)),
        OpCode::Add => {
            if cx.node(n.b).op == OpCode::Neg {
                Some((n.a, cx.node(n.b).a))
            } else if cx.node(n.a).op == OpCode::Neg {
                Some((n.b, cx.node(n.a).a))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Peels up to 4 constant-offset additions/subtractions and `Env::offset_of`, returning
/// `(base, offset, rel)` such that `node == base + offset (mod 2^W)`.
fn peel_const_offset(cx: &Context, env: &Env, node: u32, w: Width) -> (u32, BitVec, Reliance) {
    let mut cur = node;
    let mut off = BitVec::zero(w);
    let mut rel = Reliance::NONE;
    for _ in 0..4 {
        let (base, o, r) = env.offset_of(cur, w);
        if base != cur || !o.is_zero() {
            off = BitVec::bin_unchecked(BinOp::Add, &off, &o);
            rel |= r;
            cur = base;
            continue;
        }
        if let Some((inner, c)) = as_add_const(cx, cur) {
            off = BitVec::bin_unchecked(BinOp::Add, &off, &c);
            cur = inner;
            continue;
        }
        break;
    }
    (cur, off, rel)
}

fn width_pow2(w: Width) -> Option<i128> {
    (w.bits() <= 124).then(|| 1i128 << w.bits())
}

fn bv_to_u128_capped(v: &BitVec) -> Option<i128> {
    let limbs = v.limbs();
    if limbs.len() > 2 && limbs[2..].iter().any(|&x| x != 0) {
        return None;
    }
    let lo = limbs.first().copied().unwrap_or(0);
    let hi = limbs.get(1).copied().unwrap_or(0);
    let val = u128::from(lo) | (u128::from(hi) << 64);
    let signed = i128::try_from(val).ok()?;
    (signed <= BOUND_MAX).then_some(signed)
}

fn bv_to_s128_capped(v: &BitVec) -> Option<i128> {
    if !v.msb() {
        return bv_to_u128_capped(v);
    }
    let neg = BitVec::un_unchecked(UnOp::Neg, v);
    let mag = bv_to_u128_capped(&neg)?;
    Some(-mag)
}

fn u128_to_bv_exact(w: Width, v: u128) -> Option<BitVec> {
    let bits = w.bits();
    if bits < 128 && (v >> bits) != 0 {
        return None;
    }
    let limbs = [v as u64, (v >> 64) as u64, 0, 0, 0, 0, 0, 0];
    Some(BitVec::wrapping_from_limbs(w, &limbs))
}

fn i128_to_bv_mod(w: Width, v: i128) -> Option<BitVec> {
    if v >= 0 {
        let u = v as u128;
        let limbs = [u as u64, (u >> 64) as u64, 0, 0, 0, 0, 0, 0];
        Some(BitVec::wrapping_from_limbs(w, &limbs))
    } else {
        let mag = v.unsigned_abs();
        let limbs = [mag as u64, (mag >> 64) as u64, 0, 0, 0, 0, 0, 0];
        let pos = BitVec::wrapping_from_limbs(w, &limbs);
        Some(BitVec::un_unchecked(UnOp::Neg, &pos))
    }
}

/// Proves `U(base) + uk < 2^W` from `env.relation(base, s)` (`base <=u s`), `UZone`, or `Facts`.
fn no_uadd_wrap_rel(
    env: &Env,
    w: Width,
    base: u32,
    s: u32,
    k: &BitVec,
    uk: i128,
) -> Option<Reliance> {
    if let Some((m, r)) = env.relation(base, s)
        && worlds::decide(m, CmpOp::Ule) == Some(true)
    {
        return Some(r);
    }
    let (rb, rb_r) = env.find(base);
    let (rs, rs_r) = env.find(s);
    if let Some(z) = env.zones.find_zone(w, false) {
        if let Some(p2) = width_pow2(w)
            && let Some((hi, r)) = z.upper(rb)
            && hi <= p2 - 1 - uk
        {
            return Some(rb_r | r);
        }
        if let Some((lo_s, r)) = z.lower(rs)
            && lo_s >= uk
        {
            return Some(rs_r | r);
        }
    }
    if let Some((f, r)) = env.assumed.get(&rb) {
        let max_safe = BitVec::bin_unchecked(BinOp::Sub, &BitVec::ones(w), k);
        if BitVec::cmp_unchecked(CmpOp::Ule, &f.urange.hi(), &max_safe) {
            return Some(rb_r | *r);
        }
    }
    if let Some((f, r)) = env.assumed.get(&rs)
        && BitVec::cmp_unchecked(CmpOp::Ule, k, &f.urange.lo())
    {
        return Some(rs_r | *r);
    }
    None
}

/// Proves `U(base) >= threshold` (`2^W - uk`) or `s <u base`.
fn guaranteed_uadd_wrap_rel(
    env: &Env,
    w: Width,
    base: u32,
    s: u32,
    threshold: i128,
) -> Option<Reliance> {
    if let Some((m, r)) = env.relation(s, base)
        && worlds::decide(m, CmpOp::Ult) == Some(true)
    {
        return Some(r);
    }
    let (rb, rb_r) = env.find(base);
    if let Some(z) = env.zones.find_zone(w, false)
        && let Some((lo, r)) = z.lower(rb)
        && lo >= threshold
    {
        return Some(rb_r | r);
    }
    None
}

/// Proves `U(base) >= m` (no borrow on `s = base - m`).
fn no_sub_borrow_rel(
    env: &Env,
    w: Width,
    base: u32,
    s: u32,
    m_bv: &BitVec,
    m: i128,
) -> Option<Reliance> {
    if let Some((wm, r)) = env.relation(s, base)
        && worlds::decide(wm, CmpOp::Ule) == Some(true)
    {
        return Some(r);
    }
    let (rb, rb_r) = env.find(base);
    if let Some(z) = env.zones.find_zone(w, false)
        && let Some((lo, r)) = z.lower(rb)
        && lo >= m
    {
        return Some(rb_r | r);
    }
    if let Some((f, r)) = env.assumed.get(&rb)
        && BitVec::cmp_unchecked(CmpOp::Ule, m_bv, &f.urange.lo())
    {
        return Some(rb_r | *r);
    }
    None
}

fn no_sadd_pos_overflow_rel(env: &Env, w: Width, base: u32, s: u32, sk: i128) -> Option<Reliance> {
    if let Some((m, r)) = env.relation(base, s)
        && worlds::decide(m, CmpOp::Sle) == Some(true)
    {
        return Some(r);
    }
    let (rb, rb_r) = env.find(base);
    if let Some(p2) = width_pow2(w) {
        let smax = (p2 >> 1) - 1;
        if let Some(z) = env.zones.find_zone(w, true)
            && let Some((hi, r)) = z.upper(rb)
            && hi <= smax - sk
        {
            return Some(rb_r | r);
        }
    }
    if let Some((f, r)) = env.assumed.get(&rb)
        && let Some(sk_bv) = i128_to_bv_mod(w, sk)
    {
        let max_safe = BitVec::bin_unchecked(BinOp::Sub, &BitVec::smax(w), &sk_bv);
        if BitVec::cmp_unchecked(CmpOp::Sle, &f.srange.hi(), &max_safe) {
            return Some(rb_r | *r);
        }
    }
    None
}

fn no_sadd_neg_underflow_rel(env: &Env, w: Width, base: u32, s: u32, sk: i128) -> Option<Reliance> {
    if let Some((m, r)) = env.relation(s, base)
        && worlds::decide(m, CmpOp::Sle) == Some(true)
    {
        return Some(r);
    }
    let (rb, rb_r) = env.find(base);
    if let Some(p2) = width_pow2(w) {
        let smin = -(p2 >> 1);
        if let Some(z) = env.zones.find_zone(w, true)
            && let Some((lo, r)) = z.lower(rb)
            && lo >= smin - sk
        {
            return Some(rb_r | r);
        }
    }
    if let Some((f, r)) = env.assumed.get(&rb)
        && let Some(sk_bv) = i128_to_bv_mod(w, sk)
    {
        let min_safe = BitVec::bin_unchecked(BinOp::Sub, &BitVec::smin(w), &sk_bv);
        if BitVec::cmp_unchecked(CmpOp::Sle, &min_safe, &f.srange.lo()) {
            return Some(rb_r | *r);
        }
    }
    None
}

fn prove_offset_nowrap_u(
    env: &Env,
    z: &Zone,
    w: Width,
    orig: u32,
    base_rep: u32,
    k: &BitVec,
) -> Option<(i128, Reliance)> {
    if k.is_zero() {
        return Some((0, Reliance::NONE));
    }
    // Positive small offset `base + uk` with `U(base) + uk < 2^W`.
    if let Some(uk) = bv_to_u128_capped(k) {
        if let Some(r) = no_uadd_wrap_rel(env, w, base_rep, orig, k, uk) {
            return Some((uk, r));
        }
        if let Some(p2) = width_pow2(w)
            && let Some((hi, r)) = z.upper(base_rep)
            && hi <= p2 - 1 - uk
        {
            return Some((uk, r));
        }
    }
    // Small subtraction `base - m` with `U(base) >= m`.
    let neg_k = BitVec::un_unchecked(UnOp::Neg, k);
    if let Some(m) = bv_to_u128_capped(&neg_k) {
        if let Some(r) = no_sub_borrow_rel(env, w, base_rep, orig, &neg_k, m) {
            return Some((-m, r));
        }
        if let Some((lo, r)) = z.lower(base_rep)
            && lo >= m
        {
            return Some((-m, r));
        }
    }
    None
}

fn prove_offset_nowrap_s(
    env: &Env,
    z: &Zone,
    w: Width,
    orig: u32,
    base_rep: u32,
    k: &BitVec,
) -> Option<(i128, Reliance)> {
    if k.is_zero() {
        return Some((0, Reliance::NONE));
    }
    let sk = bv_to_s128_capped(k)?;
    if sk > 0 {
        if let Some(r) = no_sadd_pos_overflow_rel(env, w, base_rep, orig, sk) {
            return Some((sk, r));
        }
        if let Some(p2) = width_pow2(w) {
            let smax = (p2 >> 1) - 1;
            if let Some((hi, r)) = z.upper(base_rep)
                && hi <= smax - sk
            {
                return Some((sk, r));
            }
        }
    } else {
        if let Some(r) = no_sadd_neg_underflow_rel(env, w, base_rep, orig, sk) {
            return Some((sk, r));
        }
        if let Some(p2) = width_pow2(w) {
            let smin = -(p2 >> 1);
            if let Some((lo, r)) = z.lower(base_rep)
                && lo >= smin - sk
            {
                return Some((sk, r));
            }
        }
    }
    None
}
