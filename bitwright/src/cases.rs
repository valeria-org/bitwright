//! Case trees: a value as the cases of the 1-bit conditions it contains.
//!
//! Branch-free code computes a value that depends on a condition with arithmetic (a flag times a
//! difference, a mask, a `select`), and obfuscation hides the condition inside the arithmetic.
//! Such a value is no constant, and asking whether it is one has no useful answer: it is one
//! value where the condition holds and another where it does not, and the condition is often a
//! needle (`x == 0x4f470000`) that no sample of the inputs meets. [`decompose`] finds those
//! conditions in the simplified value and answers with its cases: a condition replaced by
//! `true` and by `false`, each side simplified and split again, until the leaves are constants
//! or nothing more splits. A two-way branch, a guarded constant ("`k` unless `c`") and a chain
//! of equalities against case labels all come out as trees with constant leaves.
//!
//! The tree is exact. A leaf equals the value wherever the conditions on its path hold (each
//! condition is replaced there by the value it has), and the paths partition the inputs, so
//! [`Case::to_expr`] is equal to the value at every input. A path no input satisfies may
//! remain: its leaf is never taken.
//!
//! ```
//! use bitwright::cases::{self, Case};
//! use bitwright::engine::Engine;
//! use bitwright::{Context, ParseOptions, Width};
//!
//! let mut cx = Context::new();
//! let o = ParseOptions::width(Width::W64);
//! // 56 + base where x is not the label, 432 + base where it is, spelled as arithmetic.
//! let e = cx.parse("zext<64>(trunc<32>(x) == 0x4f470000) * 376 + 0xffffcffe00000c10", &o)?;
//! let d = cases::decompose(&mut cx, &Engine::standard(), e, None, &cases::Config::default())?;
//! let Case::Split { guard, .. } = &d.cases else { panic!("a split") };
//! assert_eq!(cx.display(*guard).to_string(), "trunc<32>(x) == 0x4f470000");
//! let values: Vec<u64> = d.cases.values(&cx).unwrap().iter().map(|v| v.to_u64().unwrap()).collect();
//! assert_eq!(values, [0xffffcffe00000c10, 0xffffcffe00000d88]);
//! # Ok::<(), bitwright::Error>(())
//! ```

use crate::engine::{Allowance, Budget, Deadline, Engine, Run};
use crate::expr::OpCode;
use crate::facts::Facts;
use crate::ops::{BinOp, CmpOp};
use crate::{Assumptions, BitVec, Bounded, Context, Error, Expr, Width};

/// The conditions of the `select`s nearest a value tried at a split, whatever their size.
const SELECTORS: usize = 4;

/// The most nodes walked from a value for those `select`s.
const SELECTOR_WALK: usize = 4096;

/// Hard upper bound on small-domain cut cardinality in [`Config::max_domain_values`].
const HARD_MAX_DOMAIN_VALUES: u32 = 64;
/// How far [`decompose`] splits, and what it may spend.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Config {
    /// The most conditions on one path. 4 by default.
    pub max_depth: u8,
    /// The most leaves of the tree. 16 by default.
    pub max_leaves: usize,
    /// The most nodes of a condition split on, and never more than half of the value it
    /// splits: a split moves the work of deciding a value into deciding its condition, which
    /// pays only for a small one. 64 by default. The conditions of the few `select`s nearest
    /// the value are tried too, whatever their size: a check no search decides (a hash, or a
    /// subset sum, compared with a constant) that selects between two values is the condition
    /// those values are the cases of.
    pub max_guard_nodes: u32,
    /// Small conditions tried at each split, smallest first after the nearest selector. 32 by default.
    pub candidates: usize,
    /// Everything one call may spend, the first simplification included. The splitter's DAG
    /// walks share `pass_work` with the engine; a substitution reserves the size of its root.
    /// [`Budget::fuel`]`(1 << 18)` by default.
    pub budget: Budget,
    /// The most one simplification of a side may spend. [`Budget::fuel`]`(1 << 13)` by
    /// default.
    pub per_side: Budget,
    /// Maximum distinct values of a multi-bit small-domain subexpression (e.g., `umulhi(mix, 10)`
    /// or `x & 0xf`) tried for multi-value case decomposition (`0` disables; hard cap `64`;
    /// default `16`). Emits balanced, run-grouped nested [`Case::Split`] trees.
    pub max_domain_values: u32,
    /// Maximum multi-bit small-domain cut candidates tried per node (deepest first). Default `4`.
    pub max_domain_cuts: usize,
    /// Whether splitting on a 1-bit guard also adds `guard == true/false` to branch assumptions
    /// when simplifying each arm (enabling relational and fact propagation inside arms). Default
    /// `true`.
    pub assume_branch_guards: bool,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            max_depth: 4,
            max_leaves: 16,
            max_guard_nodes: 64,
            candidates: 32,
            budget: Budget::fuel(1 << 18),
            per_side: Budget::fuel(1 << 13),
            max_domain_values: 16,
            max_domain_cuts: 4,
            assume_branch_guards: true,
        }
    }
}

setters!(Config {
    with_max_depth: max_depth: u8,
    with_max_leaves: max_leaves: usize,
    with_max_guard_nodes: max_guard_nodes: u32,
    with_candidates: candidates: usize,
    with_budget: budget: Budget,
    with_per_side: per_side: Budget,
    with_max_domain_values: max_domain_values: u32,
    with_max_domain_cuts: max_domain_cuts: usize,
    with_assume_branch_guards: assume_branch_guards: bool,
});

/// A value by cases (see the [module](self)).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Case {
    /// The value wherever the conditions on the path to here hold.
    Leaf(Expr),
    /// `then` where the 1-bit `guard` holds, `els` where it does not.
    Split {
        /// The condition.
        guard: Expr,
        /// The cases where it holds.
        then: Box<Case>,
        /// The cases where it does not.
        els: Box<Case>,
    },
}

impl Case {
    /// Each leaf with the conditions on its path (a condition and whether it holds there), in
    /// order: the `then` side before the `els` side.
    pub fn leaves(&self) -> Vec<(Vec<(Expr, bool)>, Expr)> {
        let mut out = Vec::new();
        let mut stack: Vec<(&Case, Vec<(Expr, bool)>)> = vec![(self, Vec::new())];
        while let Some((case, path)) = stack.pop() {
            match case {
                Case::Leaf(e) => out.push((path, *e)),
                Case::Split { guard, then, els } => {
                    let mut p = path.clone();
                    p.push((*guard, false));
                    stack.push((els, p));
                    let mut p = path;
                    p.push((*guard, true));
                    stack.push((then, p));
                }
            }
        }
        out
    }

    /// The distinct values of the leaves, ascending, when every leaf is a constant.
    pub fn values(&self, cx: &Context) -> Option<Vec<BitVec>> {
        let mut out = Vec::new();
        for (_, leaf) in self.leaves() {
            out.push(cx.as_const(leaf).ok()??);
        }
        out.sort();
        out.dedup();
        Some(out)
    }

    /// The value, when every leaf is the same constant.
    pub fn constant(&self, cx: &Context) -> Option<BitVec> {
        match self.values(cx)?.as_slice() {
            [v] => Some(*v),
            _ => None,
        }
    }

    /// The conditions on the longest path.
    pub fn depth(&self) -> usize {
        match self {
            Case::Leaf(_) => 0,
            Case::Split { then, els, .. } => 1 + then.depth().max(els.depth()),
        }
    }

    /// The tree as one expression: a `select` per split.
    pub fn to_expr(&self, cx: &mut Context) -> Result<Expr, Error> {
        match self {
            Case::Leaf(e) => Ok(*e),
            Case::Split { guard, then, els } => {
                let t = then.to_expr(cx)?;
                let f = els.to_expr(cx)?;
                cx.select(*guard, t, f)
            }
        }
    }

    /// Like [`to_expr`](Self::to_expr), but when every leaf is a constant and every split tests
    /// the same small-domain expression `d` (`2..=64` bits) whose mapping fits `b + a * (cast(d) & m)`,
    /// emits that compact arithmetic form whenever it is strictly smaller than the `select` tree.
    pub fn to_compact_expr(&self, cx: &mut Context) -> Result<Expr, Error> {
        let plain = self.to_expr(cx)?;
        if let Some(compact) = try_compact_bits_linear(self, cx, plain)? {
            return Ok(compact);
        }
        Ok(plain)
    }
}

/// Checks whether a constant-leaf `Case` over a single small-domain expression `d` collapses to
/// `b + a * (cast(d) & m)` with strictly fewer DAG nodes than `plain`.
fn try_compact_bits_linear(
    case: &Case,
    cx: &mut Context,
    plain: Expr,
) -> Result<Option<Expr>, Error> {
    let out_w = cx.width(plain)?;
    if !(2..=64).contains(&out_w.bits()) {
        return Ok(None);
    }
    let leaves = case.leaves();
    if leaves.len() < 2 {
        return Ok(None);
    }
    for (_, leaf) in &leaves {
        if cx.as_const(*leaf)?.is_none() {
            return Ok(None);
        }
    }
    // Find a single candidate expression `d` tested by every guard in the tree.
    let mut subject: Option<Expr> = None;
    let mut stack = vec![case];
    while let Some(c) = stack.pop() {
        if let Case::Split { guard, then, els } = c {
            let Some(g_subj) = guard_subject(cx, *guard) else {
                return Ok(None);
            };
            match subject {
                None => subject = Some(g_subj),
                Some(prev) if prev == g_subj => {}
                Some(_) => return Ok(None),
            }
            stack.push(then);
            stack.push(els);
        }
    }
    let Some(d) = subject else {
        return Ok(None);
    };
    let d_w = cx.width(d)?;
    if !(2..=64).contains(&d_w.bits()) {
        return Ok(None);
    }
    let Some(domain) = cx.enumerate_values_under(d, None, HARD_MAX_DOMAIN_VALUES)? else {
        return Ok(None);
    };
    if domain.len() < 2 {
        return Ok(None);
    }
    let mut pairs: Vec<(u64, u64)> = Vec::with_capacity(domain.len());
    for bv in &domain {
        let Some(dv) = bv.to_u64() else {
            return Ok(None);
        };
        let Some(cv) = eval_case_at_subject(cx, case, d, dv) else {
            return Ok(None);
        };
        pairs.push((dv, cv));
    }
    let Some((m, a, b)) = fit_bits_linear(&pairs, out_w.bits()) else {
        return Ok(None);
    };
    let compact = build_bits_linear(cx, out_w, d, m, a, b)?;
    let plain_sz = cx.dag_size(&[plain], 1024)?;
    let compact_sz = cx.dag_size(&[compact], 1024)?;
    match (compact_sz, plain_sz) {
        (Bounded::Exact(cs), Bounded::Exact(ps)) if cs < ps => Ok(Some(compact)),
        (Bounded::Exact(_), Bounded::AtLeast(_)) => Ok(Some(compact)),
        _ => Ok(None),
    }
}

/// Extracts the single expression `d` tested by a guard built from `d == k`, `d <=u k`,
/// `k <=u d`, `d <u k`, `(d - lo) <=u span`, and `And`/`Or`/`Not` combinations thereof.
fn guard_subject(cx: &Context, guard: Expr) -> Option<Expr> {
    let mut subject: Option<u32> = None;
    let mut stack = vec![guard.index()];
    let mut steps = 0usize;
    while let Some(id) = stack.pop() {
        steps += 1;
        if steps > 64 {
            return None;
        }
        let n = cx.node(id);
        match n.op {
            OpCode::Not => stack.push(n.a),
            OpCode::And | OpCode::Or => {
                stack.push(n.a);
                stack.push(n.b);
            }
            OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule => {
                let side = if cx.node(n.a).op == OpCode::Const {
                    n.b
                } else if cx.node(n.b).op == OpCode::Const {
                    n.a
                } else {
                    return None;
                };
                // Peel `(d - lo)` or `(d + (-lo))`.
                let sn = cx.node(side);
                let core = match sn.op {
                    OpCode::Add | OpCode::Sub => {
                        if cx.node(sn.b).op == OpCode::Const {
                            sn.a
                        } else if sn.op == OpCode::Add && cx.node(sn.a).op == OpCode::Const {
                            sn.b
                        } else {
                            side
                        }
                    }
                    _ => side,
                };
                match subject {
                    None => subject = Some(core),
                    Some(prev) if prev == core => {}
                    Some(_) => return None,
                }
            }
            _ => return None,
        }
    }
    subject.map(|id| cx.handle(id))
}

fn eval_guard_at_subject(cx: &Context, id: u32, subj: u32, val: u64) -> Option<u64> {
    if id == subj {
        return Some(val);
    }
    let n = cx.node(id);
    let m = if n.width >= 64 {
        u64::MAX
    } else {
        (1u64 << n.width) - 1
    };
    match n.op {
        OpCode::Const => cx.const_val(id)?.to_u64(),
        OpCode::Not => Some((!eval_guard_at_subject(cx, n.a, subj, val)?) & m),
        OpCode::And => {
            let a = eval_guard_at_subject(cx, n.a, subj, val)?;
            let b = eval_guard_at_subject(cx, n.b, subj, val)?;
            Some((a & b) & m)
        }
        OpCode::Or => {
            let a = eval_guard_at_subject(cx, n.a, subj, val)?;
            let b = eval_guard_at_subject(cx, n.b, subj, val)?;
            Some((a | b) & m)
        }
        OpCode::Add => {
            let a = eval_guard_at_subject(cx, n.a, subj, val)?;
            let b = eval_guard_at_subject(cx, n.b, subj, val)?;
            Some(a.wrapping_add(b) & m)
        }
        OpCode::Sub => {
            let a = eval_guard_at_subject(cx, n.a, subj, val)?;
            let b = eval_guard_at_subject(cx, n.b, subj, val)?;
            Some(a.wrapping_sub(b) & m)
        }
        OpCode::Eq => Some(u64::from(
            eval_guard_at_subject(cx, n.a, subj, val)?
                == eval_guard_at_subject(cx, n.b, subj, val)?,
        )),
        OpCode::Ne => Some(u64::from(
            eval_guard_at_subject(cx, n.a, subj, val)?
                != eval_guard_at_subject(cx, n.b, subj, val)?,
        )),
        OpCode::Ult => Some(u64::from(
            eval_guard_at_subject(cx, n.a, subj, val)? < eval_guard_at_subject(cx, n.b, subj, val)?,
        )),
        OpCode::Ule => Some(u64::from(
            eval_guard_at_subject(cx, n.a, subj, val)?
                <= eval_guard_at_subject(cx, n.b, subj, val)?,
        )),
        _ => None,
    }
}

fn eval_case_at_subject(cx: &Context, mut case: &Case, subj: Expr, val: u64) -> Option<u64> {
    let subj_id = subj.index();
    loop {
        match case {
            Case::Leaf(e) => return cx.as_const(*e).ok()??.to_u64(),
            Case::Split { guard, then, els } => {
                let g = eval_guard_at_subject(cx, guard.index(), subj_id, val)?;
                case = if g & 1 != 0 { then } else { els };
            }
        }
    }
}

/// Fits `c == b + a * (v & m) (mod 2^bits)` over all `(v, c)` in `cases`.
fn fit_bits_linear(cases: &[(u64, u64)], bits: u16) -> Option<(u64, u64, u64)> {
    let mask = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let wrap = |v: u64| v & mask;
    let at = |v: u64| cases.iter().find(|&&(w, _)| w == v).map(|&(_, c)| c);
    let b = wrap(at(0)?);
    let used = cases.iter().fold(0u64, |acc, &(v, _)| acc | v);
    let (mut m, mut a) = (0u64, None::<u64>);
    for i in 0..(64 - used.leading_zeros()) {
        if (used >> i) & 1 == 0 {
            continue;
        }
        let step = wrap(at(1u64 << i)?.wrapping_sub(b));
        if step == 0 {
            continue;
        }
        match a {
            None if step.trailing_zeros() >= i => a = Some(step >> i),
            Some(k) if wrap(k << i) == step => {}
            _ => return None,
        }
        m |= 1u64 << i;
    }
    let a = a?;
    cases
        .iter()
        .all(|&(v, c)| wrap(b.wrapping_add(a.wrapping_mul(v & m))) == wrap(c))
        .then_some((if m == used { u64::MAX } else { m }, a, b))
}

fn build_bits_linear(
    cx: &mut Context,
    out_w: Width,
    d: Expr,
    m: u64,
    a: u64,
    b: u64,
) -> Result<Expr, Error> {
    let from = cx.width(d)?.bits();
    let to = out_w.bits();
    let mut v = match from.cmp(&to) {
        core::cmp::Ordering::Less => cx.zext(d, out_w)?,
        core::cmp::Ordering::Greater => cx.trunc(d, out_w)?,
        core::cmp::Ordering::Equal => d,
    };
    if m != u64::MAX {
        let km = cx.constant(&BitVec::wrapping_from_u64(out_w, m))?;
        v = cx.bin(BinOp::And, v, km)?;
    }
    if a != 1 {
        let ka = cx.constant(&BitVec::wrapping_from_u64(out_w, a))?;
        v = cx.bin(BinOp::Mul, v, ka)?;
    }
    if b != 0 {
        let kb = cx.constant(&BitVec::wrapping_from_u64(out_w, b))?;
        v = cx.bin(BinOp::Add, v, kb)?;
    }
    Ok(v)
}

/// What [`decompose`] found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decomposition {
    /// The value as the engine left it before any split.
    pub simplified: Expr,
    /// Its cases: a single [`Case::Leaf`] of `simplified` when nothing split.
    pub cases: Case,
    /// What the call spent.
    pub spent: Budget,
}

/// The cases of `e` (see the [module](self)), simplified by `engine` within `cfg`'s budget.
/// With `assumptions`, every leaf holds where they do and its path's conditions hold.
///
/// A split is kept when a side folds to a constant, or when both sides are at most half the
/// size of what they split. The nearest selector is tried first. A condition that makes both
/// sides constants wins immediately; equal constants collapse to one leaf.
pub fn decompose(
    cx: &mut Context,
    engine: &Engine,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Decomposition, Error> {
    let mut s = Splitter::new(engine, assumptions, cfg, None);
    let simplified = s.simplify(cx, e, cfg.budget)?;
    s.finish(cx, simplified)
}

/// [`decompose`] of a value the caller has already simplified with `engine` (a prover's goal,
/// within its own budget): the splits alone, without simplifying it again first.
pub fn decompose_simplified(
    cx: &mut Context,
    engine: &Engine,
    simplified: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Decomposition, Error> {
    decompose_simplified_until(cx, engine, simplified, assumptions, cfg, None)
}

pub(crate) fn decompose_simplified_until(
    cx: &mut Context,
    engine: &Engine,
    simplified: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
    deadline: Option<Deadline<'_>>,
) -> Result<Decomposition, Error> {
    Splitter::new(engine, assumptions, cfg, deadline).finish(cx, simplified)
}

struct Splitter<'a> {
    engine: &'a Engine,
    assumptions: Option<&'a Assumptions>,
    cfg: &'a Config,
    allowance: Allowance,
    deadline: Option<Deadline<'a>>,
    leaves: usize,
}

/// A candidate split: the condition, its two sides, and how many of them are constants.
struct Cut {
    guard: Expr,
    then: Expr,
    els: Expr,
    constants: u8,
}

impl<'a> Splitter<'a> {
    fn new(
        engine: &'a Engine,
        assumptions: Option<&'a Assumptions>,
        cfg: &'a Config,
        deadline: Option<Deadline<'a>>,
    ) -> Self {
        Splitter {
            engine,
            assumptions,
            cfg,
            deadline,
            allowance: Allowance::new(cfg.budget),
            leaves: 1,
        }
    }

    fn finish(mut self, cx: &mut Context, simplified: Expr) -> Result<Decomposition, Error> {
        let base_assumptions = self.assumptions.cloned();
        let cases = self.split(cx, simplified, 0, base_assumptions.as_ref())?;
        Ok(Decomposition {
            simplified,
            cases,
            spent: self.allowance.spent(),
        })
    }
}

impl Splitter<'_> {
    fn simplify(&mut self, cx: &mut Context, e: Expr, per_call: Budget) -> Result<Expr, Error> {
        self.simplify_under(cx, e, self.assumptions, per_call)
    }

    fn simplify_under(
        &mut self,
        cx: &mut Context,
        e: Expr,
        assumptions: Option<&Assumptions>,
        per_call: Budget,
    ) -> Result<Expr, Error> {
        let run = Run::default()
            .with_per_call(per_call)
            .with_allowance(&mut self.allowance);
        let run = match self.deadline {
            Some(d) => run.with_deadline(d),
            None => run,
        };
        let run = match assumptions {
            Some(a) => run.with_assumptions(a),
            None => run,
        };
        Ok(self.engine.run(cx, &[e], run)?.roots[0].expr)
    }

    fn spent_out(&self) -> bool {
        let r = self.allowance.remaining();
        r.node_visits == 0
            || r.pass_work == 0
            || self.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at)
    }

    /// Charge by DAG size even on a size-cache hit so the split decision doesn't depend
    /// on which sizes other questions have cached.
    fn charge_walk(&mut self, nodes: u32) {
        debug_assert!(u64::from(nodes) <= self.allowance.remaining().pass_work);
        self.allowance
            .spend(&Budget::ZERO.with_pass_work(u64::from(nodes)));
    }

    fn size_within(&mut self, cx: &mut Context, e: Expr, cap: u32) -> Result<Option<u32>, Error> {
        let remaining = self.allowance.remaining().pass_work;
        // A deepest path alone has height + 1 distinct nodes. Don't walk its first `cap`
        // nodes over and over for a chain of guards that are all too tall.
        if remaining == 0 || cx.height(e)? >= cap {
            return Ok(None);
        }
        // dag_size visits at most cap + 1 nodes, including its oversize witness.
        let cap = cap.min(u32::try_from(remaining - 1).unwrap_or(u32::MAX));
        match cx.dag_size(&[e], cap)? {
            Bounded::Exact(n) => {
                self.charge_walk(n);
                Ok(Some(n))
            }
            Bounded::AtLeast(n) => {
                self.charge_walk(n);
                Ok(None)
            }
        }
    }

    fn split(
        &mut self,
        cx: &mut Context,
        node: Expr,
        depth: u8,
        active: Option<&Assumptions>,
    ) -> Result<Case, Error> {
        if cx.as_const(node)?.is_some()
            || depth >= self.cfg.max_depth
            || self.leaves >= self.cfg.max_leaves
            || self.spent_out()
        {
            return Ok(Case::Leaf(node));
        }
        let best_bool = self.best_cut(cx, node, active)?;
        if let Some(cut) = &best_bool
            && cut.constants == 2
        {
            if cut.then == cut.els {
                return Ok(Case::Leaf(cut.then));
            }
            self.leaves += 1;
            return Ok(Case::Split {
                guard: cut.guard,
                then: Box::new(Case::Leaf(cut.then)),
                els: Box::new(Case::Leaf(cut.els)),
            });
        }
        if self.cfg.max_domain_values >= 2
            && self.cfg.max_domain_cuts > 0
            && !self.spent_out()
            && let Some(case) = self.best_domain_cut(cx, node, active, best_bool.as_ref())?
        {
            return Ok(case);
        }
        let Some(cut) = best_bool else {
            return Ok(Case::Leaf(node));
        };
        if cut.then == cut.els {
            return Ok(Case::Leaf(cut.then));
        }
        self.leaves += 1;
        let (then_a, els_a) = if self.cfg.assume_branch_guards {
            let mut ta = active.cloned().unwrap_or_default();
            ta.assume_true(cx, cut.guard)?;
            let mut ea = active.cloned().unwrap_or_default();
            ea.assume_false(cx, cut.guard)?;
            (Some(ta), Some(ea))
        } else {
            (None, None)
        };
        let then_ref = then_a.as_ref().or(active);
        let els_ref = els_a.as_ref().or(active);
        let then = self.split(cx, cut.then, depth + 1, then_ref)?;
        let els = self.split(cx, cut.els, depth + 1, els_ref)?;
        Ok(Case::Split {
            guard: cut.guard,
            then: Box::new(then),
            els: Box::new(els),
        })
    }

    /// The 1-bit subterms of `node` small enough to split it on, smallest first.
    fn guards(&mut self, cx: &mut Context, node: Expr) -> Result<(u32, Vec<Expr>), Error> {
        let Some(size) = self.size_within(cx, node, u32::MAX)? else {
            return Ok((0, Vec::new()));
        };
        let cap = self.cfg.max_guard_nodes.min(size / 2);
        let mut out: Vec<(u32, Expr)> = Vec::new();
        if cap == 0 {
            return Ok((size, Vec::new()));
        }
        if self.cfg.candidates != 0 && u64::from(size) <= self.allowance.remaining().pass_work {
            self.charge_walk(size);
            let root = cx.id(node)?;
            for i in cx.post_order_ids(&[root]) {
                if i == root || cx.wid(i) != 1 || cx.const_val(i).is_some() {
                    continue;
                }
                let g = cx.handle(i);
                if let Some(n) = self.size_within(cx, g, cap)? {
                    out.push((n, g));
                }
            }
        }
        // Stable: among equal sizes, the order of the post-order walk (deterministic).
        out.sort_by_key(|&(n, _)| n);
        out.truncate(self.cfg.candidates);
        let mut guards: Vec<Expr> = out.into_iter().map(|(_, g)| g).collect();
        let root = cx.id(node)?;
        if cx.meta[root as usize].ops & (1 << crate::expr::OpCode::Select as u8) == 0 {
            return Ok((size, guards));
        }
        // Try the nearest selector before its individual comparison bits: fixing a
        // bit need not fix the selector. Search through values, not into conditions.
        let mut queue = std::collections::VecDeque::from([root]);
        let mut seen: crate::hash::IdMap<u32, ()> = crate::hash::IdMap::default();
        let mut selectors = 0;
        let mut first = None;
        let walk_limit = self
            .allowance
            .remaining()
            .pass_work
            .min(SELECTOR_WALK as u64) as usize;
        while let Some(i) = queue.pop_front() {
            if selectors == SELECTORS || seen.len() >= walk_limit {
                break;
            }
            if seen.insert(i, ()).is_some() {
                continue;
            }
            let n = cx.node(i);
            if n.op == crate::expr::OpCode::Select {
                let g = cx.handle(n.a);
                if cx.const_val(n.a).is_none() {
                    first.get_or_insert(g);
                    if !guards.contains(&g) {
                        guards.push(g);
                        selectors += 1;
                    }
                }
                queue.extend([n.b, n.c]);
            } else {
                queue.extend(n.children());
            }
        }
        self.charge_walk(seen.len() as u32);
        if let Some(i) = first.and_then(|g| guards.iter().position(|&x| x == g)) {
            guards[..=i].rotate_right(1);
        }
        Ok((size, guards))
    }

    /// `node` with `guard` replaced by `value`, simplified (propagating `guard == value` into
    /// branch assumptions when `cfg.assume_branch_guards` is enabled).
    fn side(
        &mut self,
        cx: &mut Context,
        node: Expr,
        size: u32,
        guard: Expr,
        value: bool,
        active: Option<&Assumptions>,
    ) -> Result<Option<(Expr, bool)>, Error> {
        if self.spent_out() || u64::from(size) > self.allowance.remaining().pass_work {
            return Ok(None);
        }
        let branch_a = if self.cfg.assume_branch_guards {
            let mut a = active.cloned().unwrap_or_default();
            if value {
                a.assume_true(cx, guard)?;
            } else {
                a.assume_false(cx, guard)?;
            }
            if a.is_infeasible() {
                return Ok(Some((node, true)));
            }
            Some(a)
        } else {
            None
        };
        self.charge_walk(size);
        let k = cx.bool(value)?;
        let s = cx.substitute(&[node], &[(guard, k)])?[0];
        let eff = branch_a.as_ref().or(active);
        let out = self.simplify_under(cx, s, eff, self.cfg.per_side)?;
        Ok(Some((out, false)))
    }

    fn best_cut(
        &mut self,
        cx: &mut Context,
        node: Expr,
        active: Option<&Assumptions>,
    ) -> Result<Option<Cut>, Error> {
        let (size, guards) = self.guards(cx, node)?;
        let mut best: Option<Cut> = None;
        for guard in guards {
            let Some((then, then_dead)) = self.side(cx, node, size, guard, true, active)? else {
                break;
            };
            let Some((els, els_dead)) = self.side(cx, node, size, guard, false, active)? else {
                break;
            };
            let (then, els) = match (then_dead, els_dead) {
                (true, false) => (els, els),
                (false, true) => (then, then),
                (true, true) => continue,
                (false, false) => (then, els),
            };
            if then == els {
                // Both branches simplified to the exact same term: if it shrank (or is constant),
                // collapse the whole split to `Case::Leaf(then)`; otherwise skip this no-op guard.
                if then == node {
                    continue;
                }
                let is_const = cx.as_const(then)?.is_some();
                if is_const
                    || self
                        .size_within(cx, then, size.saturating_sub(1))?
                        .is_some()
                {
                    return Ok(Some(Cut {
                        guard,
                        then,
                        els,
                        constants: if is_const { 2 } else { 1 },
                    }));
                }
                continue;
            }
            let constants =
                u8::from(cx.as_const(then)?.is_some()) + u8::from(cx.as_const(els)?.is_some());
            if constants == 0
                && (self.size_within(cx, then, size / 2)?.is_none()
                    || self.size_within(cx, els, size / 2)?.is_none())
            {
                continue;
            }
            let cut = Cut {
                guard,
                then,
                els,
                constants,
            };
            if constants == 2 {
                return Ok(Some(cut));
            }
            if best.as_ref().is_none_or(|b| constants > b.constants) {
                best = Some(cut);
            }
        }
        Ok(best)
    }

    /// Finds deepest multi-bit subexpressions (`2..=64` bits) with small exact `Facts` domain
    /// (`2 <= |V| <= max_domain_values`) in `node` or shared-symbol `active` assumptions, evaluates
    /// each feasible value, and returns a balanced, run-grouped nested [`Case::Split`] tree when
    /// every feasible branch simplifies to a constant.
    fn best_domain_cut(
        &mut self,
        cx: &mut Context,
        node: Expr,
        active: Option<&Assumptions>,
        bool_cut: Option<&Cut>,
    ) -> Result<Option<Case>, Error> {
        let max_vals = self.cfg.max_domain_values.min(HARD_MAX_DOMAIN_VALUES);
        // Domain cuts use scalar samples to check variation.
        if max_vals < 2 || self.spent_out() || cx.has_arrays(node.index()) {
            return Ok(None);
        }
        let walk_cap = self
            .allowance
            .remaining()
            .pass_work
            .min(SELECTOR_WALK as u64) as usize;
        if walk_cap < 4 {
            return Ok(None);
        }
        if let Some(a) = active {
            // Reaching constraints can refer to an array even when the
            // candidate itself is scalar. Their values cannot be sampled
            // without a concrete interpretation of that array.
            if a.len() > walk_cap {
                return Ok(None);
            }
            for (_, c, _) in a.constraints() {
                if cx.has_arrays(cx.id(c)?) {
                    return Ok(None);
                }
            }
        }
        let root = cx.id(node)?;
        let mut seen: crate::hash::IdMap<u32, ()> = crate::hash::IdMap::default();
        let mut stack = vec![root];
        let mut cand_ids: Vec<u32> = Vec::new();
        while let Some(id) = stack.pop() {
            if seen.len() >= walk_cap {
                break;
            }
            if seen.insert(id, ()).is_some() {
                continue;
            }
            let n = cx.node(id);
            if id != root && (2..=64).contains(&n.width) && n.op != OpCode::Const {
                cand_ids.push(id);
            }
            for c in n.children() {
                if !seen.contains_key(&c) {
                    stack.push(c);
                }
            }
        }
        // Also collect small-domain subexpressions from `active` constraints sharing a symbol with
        // `node` (e.g., a PRNG draw mentioned in assumptions even if `node` spells it differently).
        if let Some(a) = active
            && !a.is_empty()
            && seen.len() < walk_cap
        {
            let node_syms = cx.symbols_in(&[node])?;
            if !node_syms.is_empty() {
                for (_, ce, _) in a.constraints() {
                    if seen.len() >= walk_cap {
                        break;
                    }
                    let c_syms = cx.symbols_in(&[ce])?;
                    if !c_syms.iter().any(|s| node_syms.contains(s)) {
                        continue;
                    }
                    let mut cstack = vec![ce.index()];
                    while let Some(id) = cstack.pop() {
                        if seen.len() >= walk_cap {
                            break;
                        }
                        if seen.insert(id, ()).is_some() {
                            continue;
                        }
                        let n = cx.node(id);
                        if (2..=64).contains(&n.width) && n.op != OpCode::Const {
                            cand_ids.push(id);
                        }
                        for c in n.children() {
                            if !seen.contains_key(&c) {
                                cstack.push(c);
                            }
                        }
                    }
                }
            }
        }
        self.charge_walk(seen.len() as u32);

        // Enumerate small domains for candidate nodes; prefer deepest from root (smallest height,
        // closest to leaves), then smallest domain size, then lowest node id.
        let mut cuts: Vec<(u32, usize, u32, Expr, Vec<BitVec>)> = Vec::new();
        // A guard that already exposes a constant arm is cheaper than enumerating the
        // values of a deeper expression containing that same selection.
        let max_height = bool_cut
            .filter(|cut| cut.constants > 0)
            .map(|cut| cx.height(cut.guard))
            .transpose()?;
        for id in cand_ids {
            if self.spent_out() {
                break;
            }
            let e = cx.handle(id);
            let h = cx.height(e)?;
            if max_height.is_some_and(|limit| h >= limit) {
                continue;
            }
            let budget = self
                .allowance
                .remaining()
                .pass_work
                .min(u64::from(u32::MAX)) as u32;
            let mut remaining = budget;
            let values = cx.enumerate_values_under_budget(e, active, max_vals, &mut remaining)?;
            self.charge_walk(budget - remaining);
            let Some(vals) = values else {
                continue;
            };
            if vals.len() >= 2 {
                cuts.push((h, vals.len(), id, e, vals));
            }
        }
        if cuts.is_empty() {
            return Ok(None);
        }
        cuts.sort_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.1.cmp(&b.1))
                .then_with(|| a.2.cmp(&b.2))
        });
        cuts.truncate(self.cfg.max_domain_cuts);

        let Some(node_size) = self.size_within(cx, node, u32::MAX)? else {
            return Ok(None);
        };
        let sample_cfg = crate::sample::Config::default()
            .with_scope(crate::sample::Scope::Reaching)
            .with_moves(crate::sample::Moves::OnSparse)
            .with_base_points(4)
            .with_max_candidates(32);

        for (_, _, _, cut_expr, vals) in cuts {
            if self.spent_out() {
                break;
            }
            let mut feasible_rows: Vec<(BitVec, Expr)> = Vec::new();
            let mut all_const = true;
            for v in &vals {
                if self.spent_out() || u64::from(node_size) > self.allowance.remaining().pass_work {
                    all_const = false;
                    break;
                }
                let mut under = active.cloned().unwrap_or_default();
                under.assume(cx, cut_expr, Facts::constant(v))?;
                if under.is_infeasible() {
                    continue;
                }
                self.charge_walk(node_size);
                let kv = cx.constant(v)?;
                let sub = cx.substitute(&[node], &[(cut_expr, kv)])?[0];
                if cx.as_const(sub)?.is_none() {
                    // Fast variance screen: if two concrete assignments under `under` produce
                    // distinct values for `sub`, this branch cannot be a constant.
                    let ss = crate::sample::collect_until(
                        cx,
                        &[sub],
                        Some(&under),
                        &sample_cfg,
                        self.deadline,
                    )?;
                    if ss.varies(cx, sub)? {
                        all_const = false;
                        break;
                    }
                }
                let simp = self.simplify_under(cx, sub, Some(&under), self.cfg.per_side)?;
                if cx.as_const(simp)?.is_none() {
                    all_const = false;
                    break;
                }
                feasible_rows.push((*v, simp));
            }
            if !all_const || feasible_rows.is_empty() {
                continue;
            }
            // Collapse adjacent values sharing the same constant into contiguous `(lo, hi, leaf)` runs.
            let mut runs: Vec<(BitVec, BitVec, Expr)> = Vec::new();
            for (v, leaf) in &feasible_rows {
                if let Some(last) = runs.last_mut()
                    && last.2 == *leaf
                {
                    last.1 = *v;
                } else {
                    runs.push((*v, *v, *leaf));
                }
            }
            if runs.len() == 1 {
                return Ok(Some(Case::Leaf(runs[0].2)));
            }
            // Check distinct constant count against remaining leaf allowance.
            let mut distinct_leaves: Vec<Expr> = Vec::new();
            for &(_, _, leaf) in &runs {
                if !distinct_leaves.contains(&leaf) {
                    distinct_leaves.push(leaf);
                }
            }
            let needed_leaves = if distinct_leaves.len() == 2 {
                2
            } else {
                runs.len()
            };
            if self.leaves + needed_leaves - 1 > self.cfg.max_leaves {
                continue;
            }
            self.leaves += needed_leaves - 1;
            let tree = if distinct_leaves.len() == 2 {
                // Two distinct constants (possibly interleaved runs): single `Case::Split` with a
                // compact run-grouped OR guard over the smaller set of runs!
                let (c0, c1) = (distinct_leaves[0], distinct_leaves[1]);
                let r0: Vec<usize> = runs
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| r.2 == c0)
                    .map(|(i, _)| i)
                    .collect();
                let r1: Vec<usize> = runs
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| r.2 == c1)
                    .map(|(i, _)| i)
                    .collect();
                let (guard_runs, then_leaf, els_leaf) = if r0.len() <= r1.len() {
                    (r0, c0, c1)
                } else {
                    (r1, c1, c0)
                };
                let guard = build_runs_guard(cx, cut_expr, &runs, &guard_runs)?;
                Case::Split {
                    guard,
                    then: Box::new(Case::Leaf(then_leaf)),
                    els: Box::new(Case::Leaf(els_leaf)),
                }
            } else {
                build_balanced_run_tree(cx, cut_expr, &runs)?
            };
            return Ok(Some(tree));
        }
        Ok(None)
    }
}

/// Builds a compact 1-bit guard testing whether `d` lies in any of the runs at `indices` within
/// the complete sorted partition `runs`.
fn build_runs_guard(
    cx: &mut Context,
    d: Expr,
    runs: &[(BitVec, BitVec, Expr)],
    indices: &[usize],
) -> Result<Expr, Error> {
    let mut out: Option<Expr> = None;
    for &idx in indices {
        let (lo, hi, _) = runs[idx];
        let g = if lo == hi {
            let k = cx.constant(&lo)?;
            cx.cmp(CmpOp::Eq, d, k)?
        } else if idx == 0 {
            let k = cx.constant(&hi)?;
            cx.cmp(CmpOp::Ule, d, k)?
        } else if idx + 1 == runs.len() {
            let k = cx.constant(&lo)?;
            cx.cmp(CmpOp::Ule, k, d)?
        } else {
            let klo = cx.constant(&lo)?;
            let span = BitVec::apply_bin(BinOp::Sub, &hi, &lo)?;
            let kspan = cx.constant(&span)?;
            let delta = cx.bin(BinOp::Sub, d, klo)?;
            cx.cmp(CmpOp::Ule, delta, kspan)?
        };
        out = Some(match out {
            None => g,
            Some(prev) => cx.bin(BinOp::Or, prev, g)?,
        });
    }
    Ok(out.expect("non-empty run indices"))
}

/// Emits a balanced nested `Case::Split` binary tree over sorted contiguous runs `(lo, hi, leaf)`.
fn build_balanced_run_tree(
    cx: &mut Context,
    d: Expr,
    runs: &[(BitVec, BitVec, Expr)],
) -> Result<Case, Error> {
    debug_assert!(!runs.is_empty());
    if runs.len() == 1 {
        return Ok(Case::Leaf(runs[0].2));
    }
    let mid = runs.len() / 2;
    let guard = if mid == 1 && runs[0].0 == runs[0].1 {
        let k = cx.constant(&runs[0].0)?;
        cx.cmp(CmpOp::Eq, d, k)?
    } else {
        let k = cx.constant(&runs[mid - 1].1)?;
        cx.cmp(CmpOp::Ule, d, k)?
    };
    let then = build_balanced_run_tree(cx, d, &runs[..mid])?;
    let els = build_balanced_run_tree(cx, d, &runs[mid..])?;
    Ok(Case::Split {
        guard,
        then: Box::new(then),
        els: Box::new(els),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FnEnv, ParseOptions, SymbolKey, Width};

    fn parse(cx: &mut Context, s: &str) -> Expr {
        cx.parse(s, &ParseOptions::width(Width::W64)).unwrap()
    }

    /// The tree equals the value at random points and at the points that meet its guards.
    fn exact(cx: &mut Context, e: Expr, case: &Case, points: &[u64]) {
        let t = case.to_expr(cx).unwrap();
        for &p in points {
            let env = FnEnv(|_: &SymbolKey, w: Width| Some(BitVec::wrapping_from_u64(w, p)));
            assert_eq!(
                cx.eval(&[e], &env).unwrap(),
                cx.eval(&[t], &env).unwrap(),
                "at {p:#x}"
            );
        }
    }

    #[test]
    fn a_needle_branch_in_arithmetic_is_two_constants() {
        let mut cx = Context::new();
        // `select(c, 432, 56) + base`, spelled with a flag times the difference.
        let e = parse(
            &mut cx,
            "zext<64>(trunc<32>(x) == 0x4f470000) * 376 + 0xffffcffe00000c10",
        );
        let d = decompose(&mut cx, &Engine::standard(), e, None, &Config::default()).unwrap();
        assert_eq!(d.cases.depth(), 1);
        let values = d.cases.values(&cx).unwrap();
        assert_eq!(values.len(), 2);
        exact(
            &mut cx,
            e,
            &d.cases,
            &[0, 1, 0x4f470000, 0xdead_0000_4f47_0000, u64::MAX],
        );
    }

    #[test]
    fn identical_constants_on_both_sides_need_no_guard() {
        let mut cx = Context::new();
        let e = parse(&mut cx, "select(x == 3, y, 5) - select(x == 3, y - 2, 3)");
        let d = decompose_simplified(&mut cx, &Engine::standard(), e, None, &Config::default())
            .unwrap();
        assert_eq!(d.cases, Case::Leaf(cx.constant_u64(Width::W64, 2).unwrap()));
        exact(&mut cx, e, &d.cases, &[0, 3, 4, u64::MAX]);
    }
    #[test]
    fn a_chain_of_labels_is_a_tree_of_constants() {
        let mut cx = Context::new();
        let e = parse(
            &mut cx,
            "select(trunc<8>(k) == 3, 0x1000, select(trunc<8>(k) == 9, 0x2000, select(trunc<8>(k) == 17, 0x3000, 0x4000))) + 8",
        );
        let d = decompose(&mut cx, &Engine::standard(), e, None, &Config::default()).unwrap();
        let values = d.cases.values(&cx).unwrap();
        assert_eq!(values.len(), 4);
        exact(&mut cx, e, &d.cases, &[0, 3, 9, 17, 0x103, 0x111, u64::MAX]);
    }

    #[test]
    fn a_value_with_no_condition_is_one_leaf() {
        let mut cx = Context::new();
        let e = parse(&mut cx, "x * 3 + y");
        let d = decompose(&mut cx, &Engine::standard(), e, None, &Config::default()).unwrap();
        assert_eq!(d.cases, Case::Leaf(d.simplified));
        assert_eq!(d.cases.values(&cx), None);
    }

    #[test]
    fn a_guarded_constant_keeps_its_open_side() {
        let mut cx = Context::new();
        // 7 unless x == 5, where it is y.
        let e = parse(&mut cx, "select(x == 5, y, 7)");
        let d = decompose(&mut cx, &Engine::standard(), e, None, &Config::default()).unwrap();
        let leaves = d.cases.leaves();
        assert_eq!(leaves.len(), 2);
        let constants: Vec<bool> = leaves
            .iter()
            .map(|(_, l)| cx.as_const(*l).unwrap().is_some())
            .collect();
        assert_eq!(constants, [false, true]);
        exact(&mut cx, e, &d.cases, &[0, 5, 7, u64::MAX]);
    }

    /// A 32-bit FNV-1a hash of `x:32`'s bytes taken `rounds` times over.
    fn fnv(rounds: usize) -> String {
        let mut h = "0x811c9dc5:32".to_string();
        for r in 0..rounds {
            let lo = 8 * (r % 4);
            h = format!("(({h}) ^ zext<32>(extract<{lo}, 8>(x:32))) * 0x1000193");
        }
        h
    }

    #[test]
    fn guard_discovery_stops_at_its_walk_budget() {
        let mut cx = Context::new();
        let e = parse(&mut cx, &format!("select({} == 1, 0x20:64, 0x10)", fnv(16)));
        let engine = Engine::standard();
        let cfg = Config::default().with_budget(Budget::UNLIMITED.with_pass_work(8));
        // A guard that immediately yields two constants, but finding it costs more than
        // eight visits. A previously cached exact size must not change the decision.
        for cached in [false, true] {
            if cached {
                assert!(matches!(cx.dag_size(&[e], u32::MAX), Ok(Bounded::Exact(n)) if n > 8));
            }
            let d = decompose_simplified(&mut cx, &engine, e, None, &cfg).unwrap();
            assert_eq!(d.cases, Case::Leaf(e));
            assert_eq!(d.spent, Budget::ZERO.with_pass_work(8));
        }
    }

    #[test]
    fn a_large_check_that_selects_is_split_on() {
        let mut cx = Context::new();
        // A hash compared with a constant chooses between two values: the check is far
        // larger than a guard split on for its size, but it is the select's condition.
        let e = parse(
            &mut cx,
            &format!("select({} == 0x1d3c5b7a, 0x20:64, 0x10)", fnv(16)),
        );
        let d = decompose(&mut cx, &Engine::standard(), e, None, &Config::default()).unwrap();
        assert_eq!(d.cases.depth(), 1);
        let mut values: Vec<u64> = (d.cases.values(&cx).unwrap().iter())
            .map(|v| v.to_u64().unwrap())
            .collect();
        values.sort_unstable();
        assert_eq!(values, [0x10, 0x20]);
        exact(&mut cx, e, &d.cases, &[0, 1, 0x1d3c_5b7a, u64::MAX]);
    }

    #[test]
    fn small_domain_cut_decomposes_umulhi_draw_and_prunes_infeasible_branches() {
        let mut cx = Context::new();
        // `d = umulhi(mix, 10)` has exact facts domain `0..=9`; combine with cancelling noise `y ^ y`
        // and non-trivial arithmetic `(d * d + 3) & 0xff`.
        let e = parse(
            &mut cx,
            "((umulhi(mix, 10) * umulhi(mix, 10) + 3) & 0xff) + ((y | z) - (y & z) - (y ^ z))",
        );
        let d = decompose(&mut cx, &Engine::standard(), e, None, &Config::default()).unwrap();
        let vals: Vec<u64> = d
            .cases
            .values(&cx)
            .expect("all leaves must be constants")
            .iter()
            .map(|v| v.to_u64().unwrap())
            .collect();
        let expected: Vec<u64> = (0u64..10).map(|i| (i * i + 3) & 0xff).collect();
        assert_eq!(vals, expected);
        assert!(d.cases.depth() <= 4, "balanced tree must have depth <= 4");
        exact(
            &mut cx,
            e,
            &d.cases,
            &[0, 1, 0x1999_9999_9999_999a, 0x8000_0000_0000_0000, u64::MAX],
        );

        // With assumption `umulhi(mix, 10) <u 4`, infeasible branches `4..=9` are pruned!
        let mut a = Assumptions::new();
        let guard = parse(&mut cx, "umulhi(mix, 10) <u 4");
        a.assume_true(&mut cx, guard).unwrap();
        let d2 = decompose(
            &mut cx,
            &Engine::standard(),
            e,
            Some(&a),
            &Config::default(),
        )
        .unwrap();
        let vals2: Vec<u64> = d2
            .cases
            .values(&cx)
            .expect("pruned leaves must be constants")
            .iter()
            .map(|v| v.to_u64().unwrap())
            .collect();
        assert_eq!(vals2, vec![3, 4, 7, 12]);
    }

    #[test]
    fn to_compact_expr_collapses_linear_small_domain_table() {
        let mut cx = Context::new();
        // `d = x & 5` takes `{0, 1, 4, 5}`; map `d -> 0x100 + 7 * d` via a multi-branch select tree
        // and verify `to_compact_expr` recovers the smaller linear expression `0x100 + 7 * d`.
        let d = parse(&mut cx, "x & 5");
        let e = parse(
            &mut cx,
            "select((x & 5) == 0, 0x100:64, select((x & 5) == 1, 0x107, select((x & 5) == 4, 0x11c, 0x123)))",
        );
        let dec = decompose(&mut cx, &Engine::standard(), e, None, &Config::default()).unwrap();
        let plain = dec.cases.to_expr(&mut cx).unwrap();
        let compact = dec.cases.to_compact_expr(&mut cx).unwrap();
        let ps = match cx.dag_size(&[plain], 1024).unwrap() {
            Bounded::Exact(n) => n,
            Bounded::AtLeast(n) => n,
        };
        let cs = match cx.dag_size(&[compact], 1024).unwrap() {
            Bounded::Exact(n) => n,
            Bounded::AtLeast(n) => n,
        };
        assert!(cs < ps, "expected compact ({cs}) < plain ({ps})");
        let _ = d;
        for v in 0u64..16 {
            let env = FnEnv(|_: &SymbolKey, w: Width| Some(BitVec::wrapping_from_u64(w, v)));
            assert_eq!(
                cx.eval(&[e], &env).unwrap(),
                cx.eval(&[compact], &env).unwrap(),
                "mismatch at {v}"
            );
        }
    }
}
