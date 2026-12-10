//! Assumption-guided concrete sampling and boundary probing.
//!
//! Generates verified concrete symbol assignments ([`Model`]) that satisfy a caller's
//! [`Assumptions`] (either all constraints under [`Scope::Global`], or the connected component
//! reaching a set of roots under [`Scope::Reaching`]), projecting random, extremal, and
//! comparison-boundary values through known bits, ranges, strides, and equality classes before
//! checking every active constraint by exact evaluation.
//!
//! Sampling steers proof search, case decomposition, and value enumeration (for example, showing
//! in microseconds that an expression varies, or pre-seeding values before SAT). It never proves
//! completeness on its own; pair with [`crate::prove::complete_values`] (with feature `prove`) to
//! certify that a sampled value set is exhaustive.

use crate::engine::Deadline;
use crate::error::Error;
use crate::expr::{Context, Expr, OpCode, SymbolId};
use crate::facts::{Assumptions, Facts};
use crate::hash::IdMap;
use crate::{BitVec, SymbolKey, Width};

pub use crate::expr::Model;

/// Canonical edge values probed on compared symbols during boundary moves.
const EDGES: [u64; 12] = [
    0,
    1,
    2,
    7,
    8,
    0xf,
    0x10,
    0x11,
    0xff,
    0x100,
    1u64 << 63,
    u64::MAX,
];

/// Maximum DAG nodes walked when searching for comparison constants and compared symbols.
const COMPARE_WALK: usize = 8192;

/// Which constraints of [`Assumptions`] must hold on every point in a [`SampleSet`].
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum Scope {
    /// Every constraint in `assumptions` holds on every returned point.
    #[default]
    Global,
    /// Only the constraints transitively sharing at least one symbol with `roots` are checked.
    /// Faster for steering and variance screening; points are not guaranteed to satisfy
    /// symbol-disjoint assumptions.
    Reaching,
}

/// When to generate boundary and comparison-edge move candidates in addition to base points.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum Moves {
    /// Never generate boundary-move candidates; evaluate only the base points.
    Never,
    /// Generate boundary-move candidates only when fewer than two base points are feasible.
    #[default]
    OnSparse,
    /// Always generate boundary-move candidates alongside the base points.
    Always,
}

/// Configuration for [`collect`] and [`collect_until`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct Config {
    /// Number of base points (extremal all-0 / all-1 plus deterministic pseudorandom samples).
    /// Default `8`.
    pub base_points: usize,
    /// Policy for adding comparison-boundary and edge moves. Default [`Moves::OnSparse`].
    pub moves: Moves,
    /// Maximum number of compared symbols perturbed during boundary moves. Default `16`.
    pub moved_symbols: usize,
    /// Maximum total candidate points evaluated against the active constraints. Default `256`.
    pub max_candidates: usize,
    /// Whether all assumptions or only the reaching component must hold. Default [`Scope::Global`].
    pub scope: Scope,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            base_points: 8,
            moves: Moves::OnSparse,
            moved_symbols: 16,
            max_candidates: 256,
            scope: Scope::Global,
        }
    }
}

setters!(Config {
    with_base_points: base_points: usize,
    with_moves: moves: Moves,
    with_moved_symbols: moved_symbols: usize,
    with_max_candidates: max_candidates: usize,
    with_scope: scope: Scope,
});

/// Verified concrete assignments satisfying the active constraints of an [`Assumptions`] set.
#[derive(Clone, Debug)]
pub struct SampleSet {
    points: Vec<Model>,
    scope: Scope,
    fact_symbols: Vec<SymbolId>,
}

impl SampleSet {
    /// The verified feasible models collected.
    pub fn points(&self) -> &[Model] {
        &self.points
    }

    /// Number of feasible models collected.
    pub fn len(&self) -> usize {
        self.points.len()
    }

    /// Whether no feasible model was found.
    pub fn is_empty(&self) -> bool {
        self.points.is_empty()
    }

    /// The constraint scope these points were verified against.
    pub fn scope(&self) -> Scope {
        self.scope
    }

    /// Whether any active constraint shares a symbol with `e`.
    pub fn reaches(&self, cx: &Context, e: Expr) -> Result<bool, Error> {
        let id = cx.id(e)?;
        if self.fact_symbols.is_empty() {
            return Ok(false);
        }
        let mut seen: IdMap<u32, ()> = IdMap::default();
        let mut stack = vec![id];
        while let Some(n) = stack.pop() {
            if seen.contains_key(&n) {
                continue;
            }
            seen.insert(n, ());
            let node = cx.node(n);
            if node.op == OpCode::Sym
                && let Some(sid) = cx.symbol_id(cx.handle(n))?
                && self.fact_symbols.binary_search(&sid).is_ok()
            {
                return Ok(true);
            }
            for c in node.children() {
                if !seen.contains_key(&c) {
                    stack.push(c);
                }
            }
        }
        Ok(false)
    }

    /// Distinct values that `e` takes across the collected points, sorted ascending.
    ///
    /// Stops once strictly more than `max_distinct` distinct values are observed (so passing
    /// `max_distinct = 1` stops as soon as two distinct values prove variance).
    pub fn values(
        &self,
        cx: &mut Context,
        e: Expr,
        max_distinct: usize,
    ) -> Result<Vec<BitVec>, Error> {
        let id = cx.id(e)?;
        let mut out: Vec<BitVec> = Vec::new();
        for model in &self.points {
            let v = match cx.eval_ids(&[id], model.as_slice()) {
                Ok(vs) => vs[0],
                Err(Error::UnboundSymbol { .. }) => continue,
                Err(err) => return Err(err),
            };
            if !out.contains(&v) {
                out.push(v);
                if out.len() > max_distinct {
                    break;
                }
            }
        }
        out.sort();
        Ok(out)
    }

    /// Returns `true` if `e` takes at least two distinct values across the collected points.
    pub fn varies(&self, cx: &mut Context, e: Expr) -> Result<bool, Error> {
        Ok(self.values(cx, e, 1)?.len() > 1)
    }
}

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
fn mask_u64(w: u16) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

/// Generates a deterministic pseudorandom `BitVec` of width `w` for `(sym_idx, lane)`.
fn raw_sample_bv(w: Width, sym_idx: usize, lane: usize) -> BitVec {
    if lane == 0 {
        return BitVec::zero(w);
    }
    if lane == 1 {
        return BitVec::ones(w);
    }
    let bits = w.bits();
    let seed = (sym_idx as u64)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add((lane as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9));
    if bits <= 64 {
        return BitVec::wrapping_from_u64(w, splitmix64(seed));
    }
    let nlimbs = usize::from(bits).div_ceil(64);
    let mut limbs = [0u64; 8];
    for (i, limb) in limbs.iter_mut().take(nlimbs).enumerate() {
        *limb = splitmix64(seed.wrapping_add((i as u64).wrapping_mul(0x517c_c1b7_2722_0a95)));
    }
    let rem = bits % 64;
    if rem != 0 {
        limbs[nlimbs - 1] &= (1u64 << rem) - 1;
    }
    BitVec::from_limbs(w, &limbs[..nlimbs]).unwrap_or_else(|_| BitVec::zero(w))
}

/// Projects a raw candidate `BitVec` into `facts` (applying known bits and strided unsigned range).
fn project_to_facts(raw: BitVec, facts: &Facts) -> BitVec {
    if let Some(c) = facts.as_constant() {
        return c;
    }
    let w = facts.width();
    let bits = w.bits();
    let known = facts.known();
    if bits <= 64 {
        let m = mask_u64(bits);
        let lo = facts.urange().lo().to_u64().unwrap_or(0);
        let hi = facts.urange().hi().to_u64().unwrap_or(m);
        let stride = facts.urange().stride().max(1);
        let ones = known.known_one().to_u64().unwrap_or(0) & m;
        let zeros = known.known_zero().to_u64().unwrap_or(0) & m;
        let free = m & !(ones | zeros);

        let rv = raw.to_u64().unwrap_or(0) & m;
        let snapped = (ones | (rv & free)) & m;
        let bv_snapped = BitVec::wrapping_from_u64(w, snapped);
        if facts.contains(&bv_snapped) {
            return bv_snapped;
        }
        // Try mapping into the unsigned strided interval `[lo, hi]` by `stride`.
        if lo <= hi {
            let span = hi - lo;
            let steps = span / stride;
            let picked = if steps == 0 {
                lo
            } else {
                lo.wrapping_add((rv % (steps.saturating_add(1))) * stride)
            };
            let bv_picked = BitVec::wrapping_from_u64(w, picked);
            if facts.contains(&bv_picked) {
                return bv_picked;
            }
            let re_snapped = (ones | (picked & free)) & m;
            let bv_re = BitVec::wrapping_from_u64(w, re_snapped);
            if facts.contains(&bv_re) {
                return bv_re;
            }
        }
        // Fall back to known-feasible endpoints (`urange.lo`, `urange.hi`, `srange.lo`, `srange.hi`).
        for cand in [
            facts.urange().lo(),
            facts.urange().hi(),
            facts.srange().lo(),
            facts.srange().hi(),
        ] {
            if facts.contains(&cand) {
                return cand;
            }
        }
        return bv_snapped;
    }
    // Wide (`> 64`-bit): apply known bits (`(raw & !known_mask) | known_one`).
    let known_mask = known.known();
    let keep_mask =
        BitVec::apply_un(crate::UnOp::Not, &known_mask).unwrap_or_else(|_| BitVec::ones(w));
    let kept = BitVec::apply_bin(crate::BinOp::And, &raw, &keep_mask).unwrap_or(raw);
    let snapped = BitVec::apply_bin(crate::BinOp::Or, &kept, &known.known_one()).unwrap_or(kept);
    if facts.contains(&snapped) {
        return snapped;
    }
    for cand in [
        facts.urange().lo(),
        facts.urange().hi(),
        facts.srange().lo(),
        facts.srange().hi(),
    ] {
        if facts.contains(&cand) {
            return cand;
        }
    }
    snapped
}

/// Walks `roots` (up to [`COMPARE_WALK`] nodes) collecting symbols referenced inside comparisons
/// together with direct comparison literals `K` and their neighbours `K-1, K, K+1`.
fn collect_compared(cx: &Context, root_ids: &[u32], max_syms: usize) -> Vec<(u32, Vec<u64>)> {
    let mut out: Vec<(u32, Vec<u64>)> = Vec::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack: Vec<u32> = root_ids.to_vec();
    while let Some(id) = stack.pop() {
        if seen.contains_key(&id) || seen.len() >= COMPARE_WALK {
            continue;
        }
        seen.insert(id, ());
        let n = cx.node(id);
        if n.op.as_cmp().is_some() && cx.wid(n.a) <= 64 {
            let lit = cx
                .const_val(n.a)
                .and_then(|v| v.to_u64())
                .or_else(|| cx.const_val(n.b).and_then(|v| v.to_u64()));
            for side in [n.a, n.b] {
                if cx.node(side).op == OpCode::Const {
                    continue;
                }
                let direct_near: Vec<u64> = if cx.node(side).op == OpCode::Sym
                    && let Some(k) = lit
                {
                    vec![k.wrapping_sub(1), k, k.wrapping_add(1)]
                } else {
                    Vec::new()
                };
                // Collect symbols reachable from `side` (bounded small local walk).
                let mut sub_seen: IdMap<u32, ()> = IdMap::default();
                let mut sub_stack = vec![side];
                while let Some(sid) = sub_stack.pop() {
                    if sub_seen.contains_key(&sid) || sub_seen.len() >= 256 {
                        continue;
                    }
                    sub_seen.insert(sid, ());
                    let sn = cx.node(sid);
                    if sn.op == OpCode::Sym && sn.width <= 64 {
                        if let Some((_, ks)) = out.iter_mut().find(|(s, _)| *s == sid) {
                            for &v in &direct_near {
                                if !ks.contains(&v) && ks.len() < 24 {
                                    ks.push(v);
                                }
                            }
                        } else if out.len() < max_syms {
                            out.push((sid, direct_near.clone()));
                        }
                    } else {
                        for c in sn.children() {
                            if !sub_seen.contains_key(&c) {
                                sub_stack.push(c);
                            }
                        }
                    }
                }
            }
        }
        for c in n.children() {
            if !seen.contains_key(&c) {
                stack.push(c);
            }
        }
    }
    out.sort_unstable_by_key(|(s, _)| *s);
    out
}

/// Collects verified concrete assignments satisfying `assumptions` (respecting `cfg.scope`) over
/// the symbols of `roots` and the active constraints.
pub fn collect(
    cx: &mut Context,
    roots: &[Expr],
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<SampleSet, Error> {
    collect_until(cx, roots, assumptions, cfg, None)
}

/// Like [`collect`], polling `deadline` and stopping early if it expires.
pub fn collect_until(
    cx: &mut Context,
    roots: &[Expr],
    assumptions: Option<&Assumptions>,
    cfg: &Config,
    deadline: Option<Deadline<'_>>,
) -> Result<SampleSet, Error> {
    let expired = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
    let root_ids = cx.ids(roots)?;
    let current = assumptions.map(|a| a.refreshed(cx)).transpose()?;
    let assumptions = current.as_deref();
    if let Some(a) = assumptions
        && a.is_infeasible()
    {
        return Ok(SampleSet {
            points: Vec::new(),
            scope: cfg.scope,
            fact_symbols: Vec::new(),
        });
    }
    if expired() || cfg.max_candidates == 0 {
        return Ok(SampleSet {
            points: Vec::new(),
            scope: cfg.scope,
            fact_symbols: Vec::new(),
        });
    }

    // 1. Select active constraints according to `cfg.scope`.
    let mut active_constraints: Vec<(Expr, Facts)> = Vec::new();
    let mut all_syms = cx.symbols_in(roots)?;
    let mut fact_symbols: Vec<SymbolId> = Vec::new();
    if let Some(a) = assumptions {
        let all_cons: Vec<(Expr, Facts)> = a.constraints().map(|(_, e, f)| (e, f)).collect();
        match cfg.scope {
            Scope::Global => {
                for &(e, _) in &all_cons {
                    fact_symbols.extend(cx.symbols_in(&[e])?);
                }
                all_syms.extend_from_slice(&fact_symbols);
                active_constraints = all_cons;
            }
            Scope::Reaching => {
                let mut live = all_syms.clone();
                live.sort_unstable();
                live.dedup();
                let cons_syms: Vec<Vec<SymbolId>> = all_cons
                    .iter()
                    .map(|&(e, _)| cx.symbols_in(&[e]))
                    .collect::<Result<_, _>>()?;
                let mut taken = vec![false; all_cons.len()];
                let mut changed = true;
                while changed {
                    changed = false;
                    for (i, syms) in cons_syms.iter().enumerate() {
                        if taken[i] {
                            continue;
                        }
                        if syms.iter().any(|s| live.binary_search(s).is_ok()) {
                            taken[i] = true;
                            changed = true;
                            for &s in syms {
                                if live.binary_search(&s).is_err() {
                                    live.push(s);
                                    live.sort_unstable();
                                }
                            }
                        }
                    }
                }
                for (i, &(e, f)) in all_cons.iter().enumerate() {
                    if taken[i] {
                        active_constraints.push((e, f));
                        fact_symbols.extend_from_slice(&cons_syms[i]);
                    }
                }
                all_syms = live;
            }
        }
    }
    fact_symbols.sort_unstable();
    fact_symbols.dedup();
    all_syms.sort_unstable();
    all_syms.dedup();

    // 2. Build per-symbol metadata: `(node_id, key, width, facts, eq_rep_idx)`.
    struct SymInfo {
        key: SymbolKey,
        width: Width,
        facts: Facts,
        eq_rep: Option<usize>,
    }
    let mut syms: Vec<SymInfo> = Vec::with_capacity(all_syms.len());
    let mut node_to_idx: IdMap<u32, usize> = IdMap::default();
    let mut declarations = Vec::new();
    for sid in all_syms {
        let Some(key) = cx.symbol_key(sid).cloned() else {
            continue;
        };
        let Some(sym_expr) = cx.find_symbol(&key) else {
            continue;
        };
        let node_id = sym_expr.index();
        let width = cx.width_of(node_id);
        let mut facts = match assumptions {
            Some(a) => match cx.facts_under(sym_expr, a)? {
                Some((f, _)) => f,
                None => {
                    return Ok(SampleSet {
                        points: Vec::new(),
                        scope: cfg.scope,
                        fact_symbols,
                    });
                }
            },
            None => cx.facts(sym_expr)?,
        };
        let idx = syms.len();
        if let Some(bits) = cx.declared_at(node_id) {
            declarations.push((idx, bits));
            // Even a zero-budget query can seed candidates from the declaration.
            if facts == Facts::top(width) {
                facts = Facts::from_known(bits);
            }
        }
        node_to_idx.insert(node_id, idx);
        syms.push(SymInfo {
            key,
            width,
            facts,
            eq_rep: None,
        });
    }
    // Link symbol equality classes from `Assumptions` (`sym == rep_sym`).
    if let Some(a) = assumptions {
        for &(member, rep, _) in &a.store.classes {
            if let (Some(&mi), Some(&ri)) = (
                node_to_idx.get(&member.index()),
                node_to_idx.get(&rep.index()),
            ) && mi != ri
                && syms[mi].width == syms[ri].width
            {
                syms[mi].eq_rep = Some(ri);
            }
        }
    }

    let make_base = |lane: usize| -> Vec<BitVec> {
        let mut vals: Vec<BitVec> = syms
            .iter()
            .enumerate()
            .map(|(i, s)| project_to_facts(raw_sample_bv(s.width, i, lane), &s.facts))
            .collect();
        // Propagate equality classes (`member = rep`).
        for (i, s) in syms.iter().enumerate() {
            if let Some(ri) = s.eq_rep {
                let v = vals[ri];
                if s.facts.contains(&v) {
                    vals[i] = v;
                }
            }
        }
        vals
    };

    let to_model = |vals: &[BitVec]| -> Model {
        syms.iter()
            .zip(vals.iter())
            .map(|(s, &v)| (s.key.clone(), v))
            .collect()
    };

    let constraint_ids: Vec<u32> = active_constraints
        .iter()
        .map(|&(e, _)| cx.id(e))
        .collect::<Result<_, _>>()?;

    let verify = |cx: &mut Context, vals: &[BitVec]| -> Result<Option<Model>, Error> {
        // A capped facts query can give top even for a declared symbol. Check
        // every proposed witness, including assignments changed by boundary moves.
        if declarations
            .iter()
            .any(|&(i, bits)| !bits.contains(&vals[i]))
        {
            return Ok(None);
        }
        let model = to_model(vals);
        if constraint_ids.is_empty() {
            return Ok(Some(model));
        }
        let evaled = match cx.eval_ids(&constraint_ids, model.as_slice()) {
            Ok(vs) => vs,
            Err(Error::UnboundSymbol { .. }) => return Ok(None),
            Err(err) => return Err(err),
        };
        if evaled
            .iter()
            .zip(active_constraints.iter())
            .all(|(v, (_, f))| f.contains(v))
        {
            Ok(Some(model))
        } else {
            Ok(None)
        }
    };

    // 3. Evaluate base points first.
    let mut points: Vec<Model> = Vec::new();
    let mut evaluated = 0usize;
    let base_count = cfg.base_points.min(cfg.max_candidates);
    for lane in 0..base_count {
        if expired() {
            break;
        }
        let vals = make_base(lane);
        evaluated += 1;
        if let Some(m) = verify(cx, &vals)?
            && !points.contains(&m)
        {
            points.push(m);
        }
        if syms.is_empty() {
            // No symbols: every assignment is identical.
            break;
        }
    }

    // 4. Optional boundary & comparison-edge moves.
    let run_moves = !syms.is_empty()
        && !expired()
        && evaluated < cfg.max_candidates
        && match cfg.moves {
            Moves::Never => false,
            Moves::OnSparse => points.len() < 2,
            Moves::Always => true,
        };
    if run_moves && cfg.moved_symbols > 0 {
        let mut all_roots = root_ids;
        all_roots.extend_from_slice(&constraint_ids);
        let compared = collect_compared(cx, &all_roots, cfg.moved_symbols);
        let base_lanes = cfg.base_points.clamp(1, 2);
        'outer: for (sym_node, near) in compared {
            let Some(&si) = node_to_idx.get(&sym_node) else {
                continue;
            };
            let sw = syms[si].width;
            if sw.bits() > 64 {
                continue;
            }
            let mut move_vals: Vec<u64> = Vec::with_capacity(EDGES.len() + near.len() + 4);
            for bv in [
                syms[si].facts.urange().lo(),
                syms[si].facts.urange().hi(),
                syms[si].facts.srange().lo(),
                syms[si].facts.srange().hi(),
            ] {
                if let Some(u) = bv.to_u64()
                    && !move_vals.contains(&u)
                {
                    move_vals.push(u);
                }
            }
            let sign_bit = 1u64 << (sw.bits() - 1);
            let m = mask_u64(sw.bits());
            for &v in EDGES.iter().chain(near.iter()) {
                let u = if v == (1u64 << 63) { sign_bit } else { v & m };
                if !move_vals.contains(&u) {
                    move_vals.push(u);
                }
            }
            for lane in 0..base_lanes {
                let base_vals = make_base(lane);
                for &u in &move_vals {
                    if evaluated >= cfg.max_candidates || expired() {
                        break 'outer;
                    }
                    let mut cand = base_vals.clone();
                    let projected =
                        project_to_facts(BitVec::wrapping_from_u64(sw, u), &syms[si].facts);
                    cand[si] = projected;
                    // Keep equality-class partners synchronized with the moved symbol.
                    let target_rep = syms[si].eq_rep.unwrap_or(si);
                    for (j, s) in syms.iter().enumerate() {
                        if (j == target_rep || s.eq_rep == Some(target_rep))
                            && s.width == sw
                            && s.facts.contains(&projected)
                        {
                            cand[j] = projected;
                        }
                    }
                    evaluated += 1;
                    if let Some(m) = verify(cx, &cand)?
                        && !points.contains(&m)
                    {
                        points.push(m);
                    }
                }
            }
        }
    }

    Ok(SampleSet {
        points,
        scope: cfg.scope,
        fact_symbols,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ParseOptions;

    #[test]
    fn collects_verified_points_with_boundary_moves_and_scopes() {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W64);
        let a = cx.symbol("a", Width::W64).unwrap();
        let b = cx.symbol("b", Width::W64).unwrap();
        let low = cx.parse("a & 0xf", &opts).unwrap();
        let eq3 = cx.parse("(a & 0xf) == 3", &opts).unwrap();
        let ge100 = cx.parse("a >=u 0x100", &opts).unwrap();
        let b_lt = cx.parse("b <u 0x100", &opts).unwrap();

        let mut assum = Assumptions::new();
        assum.assume_true(&mut cx, eq3).unwrap();
        assum.assume_true(&mut cx, ge100).unwrap();

        let cfg = Config::default().with_scope(Scope::Reaching);
        let ss = collect(&mut cx, &[low, b_lt], Some(&assum), &cfg).unwrap();
        assert!(!ss.is_empty());
        assert_eq!(ss.scope(), Scope::Reaching);
        assert!(ss.reaches(&cx, a).unwrap());
        assert!(!ss.reaches(&cx, b).unwrap());
        assert_eq!(
            ss.values(&mut cx, low, 4).unwrap(),
            vec![BitVec::from_u64(Width::W64, 3).unwrap()]
        );
        assert_eq!(
            ss.values(&mut cx, ge100, 4).unwrap(),
            vec![BitVec::one(Width::W1)]
        );
        assert!(ss.varies(&mut cx, b_lt).unwrap());

        // Sparse boundary condition (`a == 0x12345673`) reached via boundary move!
        let exact = cx.parse("a == 0x12345673", &opts).unwrap();
        let mut a_exact = Assumptions::new();
        a_exact.assume_true(&mut cx, exact).unwrap();
        let ss2 = collect(
            &mut cx,
            &[a],
            Some(&a_exact),
            &Config::default().with_moves(Moves::OnSparse),
        )
        .unwrap();
        assert_eq!(
            ss2.values(&mut cx, a, 4).unwrap(),
            vec![BitVec::from_u64(Width::W64, 0x1234_5673).unwrap()]
        );
    }

    #[test]
    fn infeasible_assumptions_yield_empty_sample_set() {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W32);
        let x = cx.symbol("x", Width::W32).unwrap();
        let lt = cx.parse("x <u 5", &opts).unwrap();
        let gt = cx.parse("x >u 10", &opts).unwrap();
        let mut a = Assumptions::new();
        a.assume_true(&mut cx, lt).unwrap();
        a.assume_true(&mut cx, gt).unwrap();
        let ss = collect(&mut cx, &[x], Some(&a), &Config::default()).unwrap();
        assert!(ss.is_empty());
    }
}
