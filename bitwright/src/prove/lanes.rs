//! SIMD / packed-lane decomposition and single-lane generalization proving.
//!
//! For wide bit-vector equalities (`16..=512` bits) built out of `Concat`/`Extract`, SWAR
//! carry-barrier arithmetic, and demanded-mask-isolated lane shifts, this module projects the
//! goal onto each `L`-bit lane inside a single hash-consed canonical scratch [`Context`].
//! Structurally identical lanes deduplicate to a single `L`-bit proof obligation (e.g., a
//! 512-bit AVX-512 64×i8 SWAR proof collapses to one 8-bit proof). Any lane refutation is lifted
//! back to the full `W`-bit model and independently verified against the original predicate and
//! all constraints before returning [`Outcome::Refuted`].

use crate::error::Error;
use crate::expr::{Context, Expr, OpCode};
use crate::facts::known::{bv_and, bv_not, bv_or, bv_shl, bv_xor, low_mask};
use crate::facts::{KnownBits, add_carry_known};
use crate::hash::IdMap;
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, SymbolKey, Width};

use super::{Config, Env, Model, Outcome, Question, Unknown, split};

const CANDIDATE_WIDTHS: [u16; 5] = [8, 16, 32, 64, 128];
const MAX_CANDIDATE_WIDTHS: usize = 3;
const MAX_DETECT_NODES: usize = 4096;
const MAX_PROJ_NODES: usize = 4096;
const MAX_PROJ_DEPTH: u16 = 256;
const MAX_UNIQUE_TEMPLATES: usize = 8;

/// Attempts to decide `goal_node` under `cons` by decomposing wide equalities into `L`-bit lanes
/// and deduplicating isomorphic lane templates.
///
/// Returns `Ok(Some(Outcome::Proved(None) | Outcome::Refuted(_)))` when conclusively decided and
/// verified, or `Ok(None)` to fall back to the full-word prover. A deadline
/// stops the parent question as well as the current lane.
pub(crate) fn try_prove(
    cx: &mut Context,
    q: &Question,
    goal_node: u32,
    cons: &[u32],
    cfg: &Config,
    env: &Env<'_>,
) -> Result<Option<Outcome>, Error> {
    if cfg.certificate
        || env.in_lane_proof
        || cx.has_arrays(goal_node)
        || cons.iter().any(|&c| cx.has_arrays(c))
    {
        return Ok(None);
    }
    // Flatten top-level `And` conjuncts; require every conjunct to be a wide `Eq` of one width
    // `W >= 16` (or a single wide `Ne` where one provably unequal lane suffices).
    let gn = cx.node(goal_node);
    if gn.op == OpCode::Ne {
        let w = cx.wid(gn.a);
        if w >= 16 {
            return try_prove_ne(cx, gn.a, gn.b, w, cons, cfg, env);
        }
        return Ok(None);
    }
    let mut eqs: Vec<(u32, u32)> = Vec::new();
    let mut stack = vec![goal_node];
    let mut word_w: Option<u16> = None;
    while let Some(id) = stack.pop() {
        let n = cx.node(id);
        match n.op {
            OpCode::And => {
                if eqs.len() + stack.len() >= 16 {
                    return Ok(None);
                }
                stack.push(n.b);
                stack.push(n.a);
            }
            OpCode::Eq => {
                let w = cx.wid(n.a);
                if w < 16 {
                    return Ok(None);
                }
                if let Some(prev) = word_w {
                    if prev != w {
                        return Ok(None);
                    }
                } else {
                    word_w = Some(w);
                }
                eqs.push((n.a, n.b));
            }
            _ => return Ok(None),
        }
    }
    let Some(w) = word_w else {
        return Ok(None);
    };
    if eqs.is_empty() {
        return Ok(None);
    }

    let roots: Vec<u32> = eqs.iter().flat_map(|&(a, b)| [a, b]).collect();
    let candidates = detect_lane_widths(cx, &roots, w);
    if candidates.is_empty() {
        return Ok(None);
    }

    // Flatten `cons` conjuncts for optional lane-local constraint projection.
    let flat_cons = flatten_and(cx, cons, 32);

    for lane_w in candidates {
        if let Some(outcome) = try_lane_width(cx, q, &eqs, w, lane_w, &flat_cons, cfg, env)? {
            return Ok(Some(outcome));
        }
    }
    Ok(None)
}

fn try_prove_ne(
    cx: &mut Context,
    lhs: u32,
    rhs: u32,
    w: u16,
    cons: &[u32],
    cfg: &Config,
    env: &Env<'_>,
) -> Result<Option<Outcome>, Error> {
    let candidates = detect_lane_widths(cx, &[lhs, rhs], w);
    if candidates.is_empty() {
        return Ok(None);
    }
    let flat_cons = flatten_and(cx, cons, 32);
    for lane_w in candidates {
        let n_lanes = w / lane_w;
        let mut canon_cx = Context::new();
        let mut seen: Vec<(Expr, Vec<Expr>)> = Vec::new();
        for i in 0..n_lanes {
            let lo = i * lane_w;
            let mut proj = LaneProjector::new(cx, &mut canon_cx);
            let Some(pl) = proj.project_full(lhs, lo, lane_w)? else {
                continue;
            };
            let Some(pr) = proj.project_full(rhs, lo, lane_w)? else {
                continue;
            };
            let ne = proj.canon_cx.ne(pl, pr)?;
            let mut lcons = proj.declared_constraints()?;
            for &c in &flat_cons {
                if let Some(pc) = proj.project_bool(c, 0)? {
                    lcons.push(pc);
                }
            }
            lcons.sort_unstable_by_key(|e| e.index());
            lcons.dedup();
            let key = (ne, lcons);
            if seen.contains(&key) {
                continue;
            }
            if seen.len() >= MAX_UNIQUE_TEMPLATES {
                break;
            }
            seen.push(key);
        }
        if seen.is_empty() {
            continue;
        }
        let sub_cfg = sub_config(cfg, seen.len());
        let sub_env = Env {
            in_lane_proof: true,
            escalated: false,
            after: None,
            ..*env
        };
        for (goal_e, lcons) in seen {
            match prove_template(&mut canon_cx, goal_e, &lcons, &sub_cfg, &sub_env)? {
                Outcome::Proved(_) => return Ok(Some(Outcome::Proved(None))),
                stop @ Outcome::Unknown(Unknown::Deadline) => return Ok(Some(stop)),
                _ => {}
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn try_lane_width(
    cx: &mut Context,
    q: &Question,
    eqs: &[(u32, u32)],
    w: u16,
    lane_w: u16,
    flat_cons: &[u32],
    cfg: &Config,
    env: &Env<'_>,
) -> Result<Option<Outcome>, Error> {
    let n_lanes = w / lane_w;
    let mut canon_cx = Context::new();
    // Deduplicated templates: `(goal_expr, sorted_cons, representative_lane_slices)`.
    let mut templates: Vec<(Expr, Vec<Expr>, Vec<SymSlice>)> = Vec::new();

    for i in 0..n_lanes {
        let lo = i * lane_w;
        let mut proj = LaneProjector::new(cx, &mut canon_cx);
        let mut lane_goal: Option<Expr> = None;
        for &(lhs, rhs) in eqs {
            let Some(pl) = proj.project_full(lhs, lo, lane_w)? else {
                return Ok(None);
            };
            let Some(pr) = proj.project_full(rhs, lo, lane_w)? else {
                return Ok(None);
            };
            let eq = proj.canon_cx.eq(pl, pr)?;
            lane_goal = Some(match lane_goal {
                None => eq,
                Some(prev) => proj.canon_cx.and(prev, eq)?,
            });
        }
        let goal_e = lane_goal.expect("eqs non-empty");
        let mut lcons = proj.declared_constraints()?;
        for &c in flat_cons {
            if let Some(pc) = proj.project_bool(c, 0)? {
                lcons.push(pc);
            }
        }
        lcons.sort_unstable_by_key(|e| e.index());
        lcons.dedup();
        if templates
            .iter()
            .any(|(g, cs, _)| *g == goal_e && *cs == lcons)
        {
            continue;
        }
        if templates.len() >= MAX_UNIQUE_TEMPLATES {
            return Ok(None);
        }
        templates.push((goal_e, lcons, proj.slices));
    }

    if templates.is_empty() {
        return Ok(None);
    }

    let sub_cfg = sub_config(cfg, templates.len());
    let sub_env = Env {
        in_lane_proof: true,
        escalated: false,
        after: None,
        ..*env
    };

    for (goal_e, lcons, slices) in templates {
        match prove_template(&mut canon_cx, goal_e, &lcons, &sub_cfg, &sub_env)? {
            Outcome::Proved(_) => {}
            Outcome::Refuted(lane_ce) => {
                // Lift the `lane_w`-bit counterexample to a full `W`-bit model and independently
                // verify against the original question and all constraints.
                if let Some(full_model) = lift_counterexample(cx, q, &slices, &lane_ce)?
                    && let Some(verified) = q.try_refuted(cx, full_model)?
                {
                    return Ok(Some(verified));
                }
                return Ok(None);
            }
            stop @ Outcome::Unknown(Unknown::Deadline) => return Ok(Some(stop)),
            Outcome::Unknown(_) => return Ok(None),
        }
    }
    Ok(Some(Outcome::Proved(None)))
}

fn sub_config(cfg: &Config, unique_templates: usize) -> Config {
    let k = (unique_templates as u64).max(1);
    Config {
        simplify_budget: split::share(&cfg.simplify_budget, k),
        max_conflicts: if cfg.max_conflicts == 0 {
            0
        } else {
            (cfg.max_conflicts / k).max(512).min(cfg.max_conflicts)
        },
        max_propagations: if cfg.max_propagations == u64::MAX {
            u64::MAX
        } else {
            (cfg.max_propagations / k)
                .max(16_384)
                .min(cfg.max_propagations)
        },
        certificate: false,
        ..*cfg
    }
}

fn prove_template(
    canon_cx: &mut Context,
    goal_e: Expr,
    lcons: &[Expr],
    cfg: &Config,
    env: &Env<'_>,
) -> Result<Outcome, Error> {
    let predicate = if lcons.is_empty() {
        goal_e
    } else {
        let mut conj = lcons[0];
        for &c in &lcons[1..] {
            conj = canon_cx.and(conj, c)?;
        }
        let not_c = canon_cx.not(conj)?;
        canon_cx.or(not_c, goal_e)?
    };
    let mut sub_q = Question::build(canon_cx, predicate, None, &[], cfg, *env)?;
    sub_q.solve_in_slices(canon_cx, cfg.limits(), env.deadline)
}

fn lift_counterexample(
    cx: &mut Context,
    q: &Question,
    slices: &[SymSlice],
    lane_ce: &Model,
) -> Result<Option<Model>, Error> {
    let mut lane_map: IdMap<u32, BitVec> = IdMap::default();
    for (k, v) in lane_ce {
        let name = k.to_string();
        if let Some(s) = name.strip_prefix('v')
            && let Some((idx_str, w_str)) = s.split_once('_')
            && let (Ok(idx), Ok(w)) = (idx_str.parse::<u32>(), w_str.parse::<u16>())
            && v.width().bits() == w
        {
            lane_map.insert(idx, *v);
        }
    }
    // Start every original symbol at a valid value inside its declared `KnownBits`.
    let mut sym_vals: IdMap<u32, (SymbolKey, BitVec)> = IdMap::default();
    for sid in cx.symbols_in(&[q.root])? {
        if let (Some(key), Some(w)) = (cx.symbol_key(sid).cloned(), cx.symbol_width(sid))
            && let Some(expr) = cx.find_symbol(&key)
            && let Ok(nid) = cx.id(expr)
        {
            let init = cx
                .declared_at(nid)
                .map_or_else(|| BitVec::zero(w), |kb| kb.umin());
            sym_vals.insert(nid, (key, init));
        }
    }
    for sl in slices {
        let Some(&val) = lane_map.get(&sl.canon_idx) else {
            continue;
        };
        let Some((_, cur)) = sym_vals.get_mut(&sl.orig_node) else {
            continue;
        };
        let w = cur.width();
        let Ok(wide_val) = val.zext(w) else {
            return Ok(None);
        };
        let shift = u32::from(sl.lo);
        let mask = bv_shl(&low_mask(w, u32::from(sl.len)), shift);
        let placed = bv_shl(&wide_val, shift);
        *cur = bv_or(&bv_and(cur, &bv_not(&mask)), &placed);
    }
    let model: Model = sym_vals.into_values().collect();
    Ok(Some(model))
}

fn flatten_and(cx: &Context, roots: &[u32], cap: usize) -> Vec<u32> {
    let mut out = Vec::new();
    let mut stack: Vec<u32> = roots.iter().rev().copied().collect();
    while let Some(id) = stack.pop() {
        if out.len() >= cap {
            break;
        }
        let n = cx.node(id);
        if n.op == OpCode::And {
            stack.push(n.b);
            stack.push(n.a);
        } else {
            out.push(id);
        }
    }
    out
}

/// Discovers up to `MAX_CANDIDATE_WIDTHS` plausible lane widths `L ∈ {8, 16, 32, 64, 128}`
/// dividing `word_w` (with `word_w / L >= 2`) from `Concat`/`Extract` slices, periodic
/// constants, and proven carry barriers on `Add`/`Sub`.
fn detect_lane_widths(cx: &mut Context, roots: &[u32], word_w: u16) -> Vec<u16> {
    let valid: Vec<u16> = CANDIDATE_WIDTHS
        .into_iter()
        .filter(|&l| l < word_w && word_w.is_multiple_of(l))
        .collect();
    if valid.is_empty() {
        return Vec::new();
    }
    let mut scores = [0u32; 5];
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack: Vec<u32> = roots.to_vec();
    let mut visited = 0usize;
    while let Some(id) = stack.pop() {
        if seen.insert(id, ()).is_some() {
            continue;
        }
        visited += 1;
        if visited > MAX_DETECT_NODES {
            break;
        }
        let n = cx.node(id);
        match n.op {
            OpCode::Extract => {
                for (idx, &l) in CANDIDATE_WIDTHS.iter().enumerate() {
                    if valid.contains(&l)
                        && (n.width == l
                            || (n.width.is_multiple_of(l) && (n.b as u16).is_multiple_of(l)))
                    {
                        scores[idx] = scores[idx].saturating_add(if n.width == l { 4 } else { 1 });
                    }
                }
            }
            OpCode::Concat => {
                let lw = cx.wid(n.b);
                let hw = cx.wid(n.a);
                for (idx, &l) in CANDIDATE_WIDTHS.iter().enumerate() {
                    if valid.contains(&l) && (lw == l || hw == l) {
                        scores[idx] = scores[idx].saturating_add(4);
                    }
                }
            }
            OpCode::Const => {
                if n.width == word_w
                    && let Some(c) = cx.const_val(id)
                    && !c.is_zero()
                    && !c.is_ones()
                {
                    for (idx, &l) in CANDIDATE_WIDTHS.iter().enumerate() {
                        if valid.contains(&l) && is_periodic(&c, l) {
                            scores[idx] = scores[idx].saturating_add(6);
                        }
                    }
                }
            }
            OpCode::Add | OpCode::Sub if n.width == word_w => {
                let fa = cx.try_facts(cx.handle(n.a)).ok().flatten();
                let fb = cx.try_facts(cx.handle(n.b)).ok().flatten();
                if let (Some(fa), Some(fb)) = (fa, fb) {
                    let is_sub = n.op == OpCode::Sub;
                    let kb_b = if is_sub {
                        KnownBits::from_masks(fb.known().known_one(), fb.known().known_zero())
                    } else {
                        fb.known()
                    };
                    let (cz, co) = add_carry_known(&fa.known(), &kb_b, is_sub);
                    let known = bv_or(&cz, &co);
                    for (idx, &l) in CANDIDATE_WIDTHS.iter().enumerate() {
                        if !valid.contains(&l) {
                            continue;
                        }
                        let mut all_barriers = true;
                        let mut b = l;
                        while b < word_w {
                            if known.bit(b) != Some(true) {
                                all_barriers = false;
                                break;
                            }
                            b += l;
                        }
                        if all_barriers {
                            scores[idx] = scores[idx].saturating_add(8);
                        }
                    }
                }
            }
            _ => {}
        }
        for c in n.children() {
            stack.push(c);
        }
    }

    let mut ranked: Vec<(u16, u32)> = CANDIDATE_WIDTHS
        .into_iter()
        .enumerate()
        .filter_map(|(i, l)| (scores[i] > 0).then_some((l, scores[i])))
        .collect();
    // Prefer smallest lane width among strongly signaled widths so 64x8 collapses to 8-bit first.
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut out: Vec<u16> = ranked
        .into_iter()
        .take(MAX_CANDIDATE_WIDTHS)
        .map(|(l, _)| l)
        .collect();
    out.sort_unstable();
    out
}

fn is_periodic(c: &BitVec, period: u16) -> bool {
    let w = c.width().bits();
    if period == 0 || !w.is_multiple_of(period) || period >= w {
        return false;
    }
    let Ok(pw) = Width::new(period) else {
        return false;
    };
    let Ok(first) = c.extract(0, pw) else {
        return false;
    };
    let mut off = period;
    while off < w {
        if c.extract(off, pw).ok() != Some(first) {
            return false;
        }
        off += period;
    }
    true
}

#[derive(Clone, Debug)]
struct SymSlice {
    orig_node: u32,
    lo: u16,
    len: u16,
    canon_idx: u32,
    canon_expr: Expr,
    declared: Option<KnownBits>,
}

struct LaneProjector<'a> {
    cx: &'a mut Context,
    canon_cx: &'a mut Context,
    memo: IdMap<(u32, u16, u16, BitVec), Expr>,
    slices: Vec<SymSlice>,
    steps: usize,
}

impl<'a> LaneProjector<'a> {
    fn new(cx: &'a mut Context, canon_cx: &'a mut Context) -> Self {
        Self {
            cx,
            canon_cx,
            memo: IdMap::default(),
            slices: Vec::new(),
            steps: 0,
        }
    }

    fn project_full(&mut self, node: u32, lo: u16, len: u16) -> Result<Option<Expr>, Error> {
        let w = Width::new(len)?;
        self.project(node, lo, len, BitVec::ones(w), 0)
    }

    fn declared_constraints(&mut self) -> Result<Vec<Expr>, Error> {
        let mut out = Vec::new();
        for sl in &self.slices {
            let Some(kb) = sl.declared else {
                continue;
            };
            let known_mask = kb.known();
            if known_mask.is_zero() {
                continue;
            }
            let km = self.canon_cx.constant(&known_mask)?;
            let ko = self.canon_cx.constant(&kb.known_one())?;
            let masked = self.canon_cx.and(sl.canon_expr, km)?;
            let eq = self.canon_cx.eq(masked, ko)?;
            out.push(eq);
        }
        Ok(out)
    }

    /// The projection of the condition `node`, `depth` projections down (see
    /// [`project`](Self::project)).
    fn project_bool(&mut self, node: u32, depth: u16) -> Result<Option<Expr>, Error> {
        if self.cx.wid(node) != 1 {
            return Ok(None);
        }
        self.project(node, 0, 1, BitVec::one(Width::W1), depth)
    }

    fn project(
        &mut self,
        node: u32,
        lo: u16,
        len: u16,
        dem: BitVec,
        depth: u16,
    ) -> Result<Option<Expr>, Error> {
        if depth >= MAX_PROJ_DEPTH || self.steps >= MAX_PROJ_NODES {
            return Ok(None);
        }
        let nw = self.cx.wid(node);
        if len == 0 || lo + len > nw {
            return Ok(None);
        }
        let w_len = Width::new(len)?;
        if dem.is_zero() {
            return Ok(Some(self.canon_cx.zero(w_len)?));
        }
        let key = (node, lo, len, dem);
        if let Some(&hit) = self.memo.get(&key) {
            return Ok(Some(hit));
        }
        self.steps += 1;

        let nd = self.cx.node(node);
        let res = match nd.op {
            OpCode::Const => {
                let Some(c) = self.cx.const_val(node) else {
                    return Ok(None);
                };
                self.canon_cx.constant(&c.extract(lo, w_len)?)?
            }
            OpCode::Sym => {
                // Reuse exact slice or reject overlapping slices of the same symbol.
                if let Some(existing) = self
                    .slices
                    .iter()
                    .find(|s| s.orig_node == node && s.lo == lo && s.len == len)
                {
                    existing.canon_expr
                } else if self
                    .slices
                    .iter()
                    .any(|s| s.orig_node == node && s.lo < lo + len && lo < s.lo + s.len)
                {
                    return Ok(None);
                } else {
                    let canon_idx = self.slices.len() as u32;
                    let name = format!("v{canon_idx}_{len}");
                    let canon_expr = self.canon_cx.symbol(name.as_str(), w_len)?;
                    let declared = self.cx.declared_at(node).and_then(|kb| {
                        let z = kb.known_zero().extract(lo, w_len).ok()?;
                        let o = kb.known_one().extract(lo, w_len).ok()?;
                        Some(KnownBits::from_masks(z, o))
                    });
                    self.slices.push(SymSlice {
                        orig_node: node,
                        lo,
                        len,
                        canon_idx,
                        canon_expr,
                        declared,
                    });
                    canon_expr
                }
            }
            OpCode::Not => {
                let Some(pa) = self.project(nd.a, lo, len, dem, depth + 1)? else {
                    return Ok(None);
                };
                self.canon_cx.not(pa)?
            }
            OpCode::Xor => {
                let Some(pa) = self.project(nd.a, lo, len, dem, depth + 1)? else {
                    return Ok(None);
                };
                let Some(pb) = self.project(nd.b, lo, len, dem, depth + 1)? else {
                    return Ok(None);
                };
                self.canon_cx.xor(pa, pb)?
            }
            OpCode::And => {
                if let Some(c) = self.cx.const_val(nd.b) {
                    let cm = c.extract(lo, w_len)?;
                    let ndem = bv_and(&dem, &cm);
                    if ndem.is_zero() {
                        self.canon_cx.zero(w_len)?
                    } else {
                        let Some(pa) = self.project(nd.a, lo, len, ndem, depth + 1)? else {
                            return Ok(None);
                        };
                        let kc = self.canon_cx.constant(&cm)?;
                        self.canon_cx.and(pa, kc)?
                    }
                } else if let Some(c) = self.cx.const_val(nd.a) {
                    let cm = c.extract(lo, w_len)?;
                    let ndem = bv_and(&dem, &cm);
                    if ndem.is_zero() {
                        self.canon_cx.zero(w_len)?
                    } else {
                        let Some(pb) = self.project(nd.b, lo, len, ndem, depth + 1)? else {
                            return Ok(None);
                        };
                        let kc = self.canon_cx.constant(&cm)?;
                        self.canon_cx.and(kc, pb)?
                    }
                } else {
                    let Some(pa) = self.project(nd.a, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    let Some(pb) = self.project(nd.b, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    self.canon_cx.and(pa, pb)?
                }
            }
            OpCode::Or => {
                if let Some(c) = self.cx.const_val(nd.b) {
                    let cm = c.extract(lo, w_len)?;
                    let ndem = bv_and(&dem, &bv_not(&cm));
                    if ndem.is_zero() {
                        self.canon_cx.constant(&cm)?
                    } else {
                        let Some(pa) = self.project(nd.a, lo, len, ndem, depth + 1)? else {
                            return Ok(None);
                        };
                        let kc = self.canon_cx.constant(&cm)?;
                        self.canon_cx.or(pa, kc)?
                    }
                } else if let Some(c) = self.cx.const_val(nd.a) {
                    let cm = c.extract(lo, w_len)?;
                    let ndem = bv_and(&dem, &bv_not(&cm));
                    if ndem.is_zero() {
                        self.canon_cx.constant(&cm)?
                    } else {
                        let Some(pb) = self.project(nd.b, lo, len, ndem, depth + 1)? else {
                            return Ok(None);
                        };
                        let kc = self.canon_cx.constant(&cm)?;
                        self.canon_cx.or(kc, pb)?
                    }
                } else {
                    let Some(pa) = self.project(nd.a, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    let Some(pb) = self.project(nd.b, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    self.canon_cx.or(pa, pb)?
                }
            }
            OpCode::Extract => {
                let elo = nd.b as u16;
                let Some(pa) = self.project(nd.a, elo + lo, len, dem, depth + 1)? else {
                    return Ok(None);
                };
                pa
            }
            OpCode::Concat => {
                let lw = self.cx.wid(nd.b);
                if lo + len <= lw {
                    let Some(p) = self.project(nd.b, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    p
                } else if lo >= lw {
                    let Some(p) = self.project(nd.a, lo - lw, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    p
                } else {
                    let lo_len = lw - lo;
                    let hi_len = len - lo_len;
                    let d_lo = dem.extract(0, Width::new(lo_len)?)?;
                    let d_hi = dem.extract(lo_len, Width::new(hi_len)?)?;
                    let Some(plo) = self.project(nd.b, lo, lo_len, d_lo, depth + 1)? else {
                        return Ok(None);
                    };
                    let Some(phi) = self.project(nd.a, 0, hi_len, d_hi, depth + 1)? else {
                        return Ok(None);
                    };
                    self.canon_cx.concat(phi, plo)?
                }
            }
            OpCode::Zext => {
                let sw = self.cx.wid(nd.a);
                if lo >= sw {
                    self.canon_cx.zero(w_len)?
                } else if lo + len <= sw {
                    let Some(p) = self.project(nd.a, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    p
                } else {
                    let part = sw - lo;
                    let d_lo = dem.extract(0, Width::new(part)?)?;
                    let Some(plo) = self.project(nd.a, lo, part, d_lo, depth + 1)? else {
                        return Ok(None);
                    };
                    self.canon_cx.zext(plo, w_len)?
                }
            }
            OpCode::Sext => {
                let sw = self.cx.wid(nd.a);
                if lo + len <= sw {
                    let Some(p) = self.project(nd.a, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    p
                } else if lo >= sw - 1 {
                    let Some(sb) =
                        self.project(nd.a, sw - 1, 1, BitVec::one(Width::W1), depth + 1)?
                    else {
                        return Ok(None);
                    };
                    if len == 1 {
                        sb
                    } else {
                        self.canon_cx.sext(sb, w_len)?
                    }
                } else {
                    let part = sw - lo;
                    let Some(plo) =
                        self.project(nd.a, lo, part, BitVec::ones(Width::new(part)?), depth + 1)?
                    else {
                        return Ok(None);
                    };
                    self.canon_cx.sext(plo, w_len)?
                }
            }
            OpCode::Shl => {
                let Some(k_u64) = self.cx.const_val(nd.b).and_then(|v| v.to_u64()) else {
                    return Ok(None);
                };
                if k_u64 == 0 {
                    let Some(pa) = self.project(nd.a, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    pa
                } else if k_u64 >= u64::from(nw) || u64::from(lo + len) <= k_u64 {
                    self.canon_cx.zero(w_len)?
                } else {
                    let k = k_u64 as u16;
                    if k < len && dem.extract(0, Width::new(k)?)?.is_zero() {
                        // Low `k` bits of output are not demanded (e.g. `(x << k) & lane_mask`):
                        // stay strictly inside `[lo, lo + len - k)`!
                        let rem = len - k;
                        let d_hi = dem.extract(k, Width::new(rem)?)?;
                        let Some(pa) = self.project(nd.a, lo, rem, d_hi, depth + 1)? else {
                            return Ok(None);
                        };
                        let zeros = self.canon_cx.zero(Width::new(k)?)?;
                        self.canon_cx.concat(pa, zeros)?
                    } else if lo >= k {
                        let Some(pa) = self.project(nd.a, lo - k, len, dem, depth + 1)? else {
                            return Ok(None);
                        };
                        pa
                    } else {
                        // `lo < k < lo + len`: low `(k - lo)` bits are `0`, upper bits come from `a[0..]`.
                        let z_len = k - lo;
                        let hi_len = len - z_len;
                        let d_hi = dem.extract(z_len, Width::new(hi_len)?)?;
                        let Some(pa) = self.project(nd.a, 0, hi_len, d_hi, depth + 1)? else {
                            return Ok(None);
                        };
                        let zeros = self.canon_cx.zero(Width::new(z_len)?)?;
                        self.canon_cx.concat(pa, zeros)?
                    }
                }
            }
            OpCode::LShr => {
                let Some(k_u64) = self.cx.const_val(nd.b).and_then(|v| v.to_u64()) else {
                    return Ok(None);
                };
                if k_u64 == 0 {
                    let Some(pa) = self.project(nd.a, lo, len, dem, depth + 1)? else {
                        return Ok(None);
                    };
                    pa
                } else if k_u64 >= u64::from(nw) || u64::from(lo) + k_u64 >= u64::from(nw) {
                    self.canon_cx.zero(w_len)?
                } else {
                    let k = k_u64 as u16;
                    if k < len && dem.extract(len - k, Width::new(k)?)?.is_zero() {
                        // High `k` bits of output are not demanded (e.g. `(x >>u k) & 0x7f7f...`):
                        // stay strictly inside `[lo + k, lo + len)`!
                        let rem = len - k;
                        let d_lo = dem.extract(0, Width::new(rem)?)?;
                        let Some(pa) = self.project(nd.a, lo + k, rem, d_lo, depth + 1)? else {
                            return Ok(None);
                        };
                        let zeros = self.canon_cx.zero(Width::new(k)?)?;
                        self.canon_cx.concat(zeros, pa)?
                    } else if lo + len + k <= nw {
                        let Some(pa) = self.project(nd.a, lo + k, len, dem, depth + 1)? else {
                            return Ok(None);
                        };
                        pa
                    } else {
                        let lo_len = nw - (lo + k);
                        let z_len = len - lo_len;
                        let d_lo = dem.extract(0, Width::new(lo_len)?)?;
                        let Some(pa) = self.project(nd.a, lo + k, lo_len, d_lo, depth + 1)? else {
                            return Ok(None);
                        };
                        let zeros = self.canon_cx.zero(Width::new(z_len)?)?;
                        self.canon_cx.concat(zeros, pa)?
                    }
                }
            }
            OpCode::Add => {
                let carry_in = if lo == 0 {
                    false
                } else {
                    let fa = self.cx.try_facts(self.cx.handle(nd.a)).ok().flatten();
                    let fb = self.cx.try_facts(self.cx.handle(nd.b)).ok().flatten();
                    let (Some(fa), Some(fb)) = (fa, fb) else {
                        return Ok(None);
                    };
                    let (cz, co) = add_carry_known(&fa.known(), &fb.known(), false);
                    if cz.bit(lo) == Some(true) {
                        false
                    } else if co.bit(lo) == Some(true) {
                        true
                    } else {
                        return Ok(None);
                    }
                };
                let all = BitVec::ones(w_len);
                let Some(pa) = self.project(nd.a, lo, len, all, depth + 1)? else {
                    return Ok(None);
                };
                let Some(pb) = self.project(nd.b, lo, len, all, depth + 1)? else {
                    return Ok(None);
                };
                let sum = self.canon_cx.add(pa, pb)?;
                if carry_in {
                    let one = self.canon_cx.constant(&BitVec::one(w_len))?;
                    self.canon_cx.add(sum, one)?
                } else {
                    sum
                }
            }
            OpCode::Sub => {
                let borrow_in = if lo == 0 {
                    false
                } else {
                    let fa = self.cx.try_facts(self.cx.handle(nd.a)).ok().flatten();
                    let fb = self.cx.try_facts(self.cx.handle(nd.b)).ok().flatten();
                    let (Some(fa), Some(fb)) = (fa, fb) else {
                        return Ok(None);
                    };
                    let kb_not_b =
                        KnownBits::from_masks(fb.known().known_one(), fb.known().known_zero());
                    let (cz, co) = add_carry_known(&fa.known(), &kb_not_b, true);
                    if co.bit(lo) == Some(true) {
                        false
                    } else if cz.bit(lo) == Some(true) {
                        true
                    } else {
                        return Ok(None);
                    }
                };
                let all = BitVec::ones(w_len);
                let Some(pa) = self.project(nd.a, lo, len, all, depth + 1)? else {
                    return Ok(None);
                };
                let Some(pb) = self.project(nd.b, lo, len, all, depth + 1)? else {
                    return Ok(None);
                };
                let diff = self.canon_cx.sub(pa, pb)?;
                if borrow_in {
                    let one = self.canon_cx.constant(&BitVec::one(w_len))?;
                    self.canon_cx.sub(diff, one)?
                } else {
                    diff
                }
            }
            OpCode::Neg => {
                let borrow_in = if lo == 0 {
                    false
                } else {
                    let Some(fa) = self.cx.try_facts(self.cx.handle(nd.a)).ok().flatten() else {
                        return Ok(None);
                    };
                    let low = low_mask(fa.width(), u32::from(lo));
                    if bv_and(&fa.known().known_zero(), &low) == low {
                        false
                    } else if !bv_and(&fa.known().known_one(), &low).is_zero() {
                        true
                    } else {
                        return Ok(None);
                    }
                };
                let all = BitVec::ones(w_len);
                let Some(pa) = self.project(nd.a, lo, len, all, depth + 1)? else {
                    return Ok(None);
                };
                if borrow_in {
                    self.canon_cx.not(pa)?
                } else {
                    self.canon_cx.neg(pa)?
                }
            }
            OpCode::Mul if lo == 0 => {
                let all = BitVec::ones(w_len);
                let Some(pa) = self.project(nd.a, 0, len, all, depth + 1)? else {
                    return Ok(None);
                };
                let Some(pb) = self.project(nd.b, 0, len, all, depth + 1)? else {
                    return Ok(None);
                };
                self.canon_cx.mul(pa, pb)?
            }
            OpCode::Select => {
                // (A condition is one level down too: the select chains of a wide division,
                // each read through the next condition, recursed past any stack.)
                let Some(pc) = self.project_bool(nd.a, depth + 1)? else {
                    return Ok(None);
                };
                let Some(pt) = self.project(nd.b, lo, len, dem, depth + 1)? else {
                    return Ok(None);
                };
                let Some(pe) = self.project(nd.c, lo, len, dem, depth + 1)? else {
                    return Ok(None);
                };
                self.canon_cx.select(pc, pt, pe)?
            }
            OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle
                if lo == 0 && len == 1 =>
            {
                let cw = self.cx.wid(nd.a);
                let w_cmp = Width::new(cw)?;
                let all = BitVec::ones(w_cmp);
                let Some(pa) = self.project(nd.a, 0, cw, all, depth + 1)? else {
                    return Ok(None);
                };
                let Some(pb) = self.project(nd.b, 0, cw, all, depth + 1)? else {
                    return Ok(None);
                };
                let op = nd.op.as_cmp().expect("cmp opcode");
                match op {
                    CmpOp::Eq => self.canon_cx.eq(pa, pb)?,
                    CmpOp::Ne => self.canon_cx.ne(pa, pb)?,
                    CmpOp::Ult => self.canon_cx.ult(pa, pb)?,
                    CmpOp::Ule => self.canon_cx.ule(pa, pb)?,
                    CmpOp::Slt => self.canon_cx.slt(pa, pb)?,
                    CmpOp::Sle => self.canon_cx.sle(pa, pb)?,
                }
            }
            OpCode::Bswap
                if lo.is_multiple_of(8) && len.is_multiple_of(8) && nw.is_multiple_of(8) =>
            {
                let src_lo = nw - lo - len;
                let src_dem = if len == 8 { dem } else { BitVec::ones(w_len) };
                let Some(pa) = self.project(nd.a, src_lo, len, src_dem, depth + 1)? else {
                    return Ok(None);
                };
                if len == 8 {
                    pa
                } else {
                    self.canon_cx.un(UnOp::Bswap, pa)?
                }
            }
            _ => return Ok(None),
        };
        let _ = (BinOp::Add, bv_xor);
        self.memo.insert(key, res);
        Ok(Some(res))
    }
}

#[cfg(test)]
mod tests {
    use super::super::Limits;
    use super::*;
    use crate::ParseOptions;
    use crate::engine::{Clock, Deadline};
    use std::cell::Cell;

    /// Passes at the reading `at`.
    struct Readings(Cell<u64>);
    impl Clock for Readings {
        fn now_ticks(&self) -> u64 {
            self.0.set(self.0.get() + 1);
            self.0.get()
        }
    }

    /// Takes the search about 13,000 conflicts.
    const PRODUCTS: &str = "(x:5 + y:5) * z:5 == x * z + y * z";

    fn plain() -> Config {
        Config::default()
            .with_simplify(false)
            .with_samples(0)
            .with_algebra_work(0)
            .with_enumeration_work(0)
            .with_sweeping(false)
            .with_escalation(false)
    }

    #[test]
    fn slices_change_neither_the_answer_nor_the_work() {
        for limits in [Limits::conflicts(1_000_000), Limits::conflicts(5_000)] {
            let ask = |slices: bool| {
                let mut cx = Context::new();
                let p = cx.parse(PRODUCTS, &ParseOptions::default()).unwrap();
                let mut q = Question::valid_under(&mut cx, p, None, &plain()).unwrap();
                let clock = Readings(Cell::new(0));
                let never = Deadline::new(&clock, u64::MAX);
                let out = match slices {
                    true => q.solve_in_slices(&mut cx, limits, Some(never)),
                    false => q.solve_until(&mut cx, limits, None),
                };
                let s = q.stats();
                assert_eq!(clock.0.get() > 1, slices);
                let work = (s.conflicts, s.propagations, s.decisions);
                (format!("{:?}", out.unwrap()), work)
            };
            assert_eq!(ask(true), ask(false));
            assert!(ask(true).1.0 >= 5_000);
        }
    }

    #[test]
    fn the_proof_of_a_lane_stops_at_the_deadline() {
        let prove = |at| {
            let mut cx = Context::new();
            let p = cx.parse(PRODUCTS, &ParseOptions::default()).unwrap();
            let clock = Readings(Cell::new(0));
            let env = Env {
                deadline: Some(Deadline::new(&clock, at)),
                ..Env::process()
            };
            prove_template(&mut cx, p, &[], &plain(), &env).unwrap()
        };
        assert!(matches!(prove(u64::MAX), Outcome::Proved(_)));
        assert!(matches!(prove(3), Outcome::Unknown(Unknown::Deadline)));
    }
}
