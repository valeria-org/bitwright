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
use crate::{Assumptions, BitVec, Bounded, Context, Error, Expr};

/// The conditions of the `select`s nearest a value tried at a split, whatever their size.
const SELECTORS: usize = 4;

/// The most nodes walked from a value for those `select`s.
const SELECTOR_WALK: usize = 4096;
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
    /// The conditions tried at each split, smallest first. 32 by default.
    pub candidates: usize,
    /// Everything one call may spend, the first simplification included.
    /// [`Budget::fuel`]`(1 << 18)` by default.
    pub budget: Budget,
    /// The most one simplification of a side may spend. [`Budget::fuel`]`(1 << 13)` by
    /// default.
    pub per_side: Budget,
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
/// size of what they split; of the conditions tried (the smallest first), one that makes both
/// sides constants is taken at once, and otherwise the smallest with the most constant sides.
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
        let cases = self.split(cx, simplified, 0)?;
        Ok(Decomposition {
            simplified,
            cases,
            spent: self.allowance.spent(),
        })
    }
}

impl Splitter<'_> {
    fn simplify(&mut self, cx: &mut Context, e: Expr, per_call: Budget) -> Result<Expr, Error> {
        let run = Run::default()
            .with_per_call(per_call)
            .with_allowance(&mut self.allowance);
        let run = match self.deadline {
            Some(d) => run.with_deadline(d),
            None => run,
        };
        let run = match self.assumptions {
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

    fn split(&mut self, cx: &mut Context, node: Expr, depth: u8) -> Result<Case, Error> {
        if cx.as_const(node)?.is_some()
            || depth >= self.cfg.max_depth
            || self.leaves >= self.cfg.max_leaves
            || self.spent_out()
        {
            return Ok(Case::Leaf(node));
        }
        let Some(cut) = self.best_cut(cx, node)? else {
            return Ok(Case::Leaf(node));
        };
        self.leaves += 1;
        let then = self.split(cx, cut.then, depth + 1)?;
        let els = self.split(cx, cut.els, depth + 1)?;
        Ok(Case::Split {
            guard: cut.guard,
            then: Box::new(then),
            els: Box::new(els),
        })
    }

    /// The 1-bit subterms of `node` small enough to split it on, smallest first.
    fn guards(&self, cx: &mut Context, node: Expr) -> Result<(u32, Vec<Expr>), Error> {
        let size = match cx.dag_size(&[node], 1 << 20)? {
            Bounded::Exact(n) | Bounded::AtLeast(n) => n,
        };
        let cap = self.cfg.max_guard_nodes.min(size / 2);
        let mut out: Vec<(u32, Expr)> = Vec::new();
        if cap == 0 {
            return Ok((size, Vec::new()));
        }
        for g in cx.post_order(&[node])? {
            if g == node || cx.width(g)?.bits() != 1 || cx.as_const(g)?.is_some() {
                continue;
            }
            if let Bounded::Exact(n) = cx.dag_size(&[g], cap)?
                && n <= cap
            {
                out.push((n, g));
            }
        }
        // Stable: among equal sizes, the order of the post-order walk (deterministic).
        out.sort_by_key(|&(n, _)| n);
        out.truncate(self.cfg.candidates);
        let mut guards: Vec<Expr> = out.into_iter().map(|(_, g)| g).collect();
        // Then the conditions of the selects nearest the value, breadth first through the
        // values it reads (not into a select's condition).
        let mut queue = std::collections::VecDeque::from([cx.id(node)?]);
        let mut seen: crate::hash::IdMap<u32, ()> = crate::hash::IdMap::default();
        let mut selectors = 0;
        while let Some(i) = queue.pop_front() {
            if selectors == SELECTORS || seen.len() >= SELECTOR_WALK {
                break;
            }
            if seen.insert(i, ()).is_some() {
                continue;
            }
            let n = cx.node(i);
            if n.op == crate::expr::OpCode::Select {
                let g = cx.handle(n.a);
                if cx.const_val(n.a).is_none() && !guards.contains(&g) {
                    guards.push(g);
                    selectors += 1;
                }
                queue.extend([n.b, n.c]);
            } else {
                queue.extend(n.children());
            }
        }
        Ok((size, guards))
    }

    /// `node` with `guard` replaced by `value`, simplified.
    fn side(
        &mut self,
        cx: &mut Context,
        node: Expr,
        guard: Expr,
        value: bool,
    ) -> Result<Expr, Error> {
        let k = cx.bool(value)?;
        let s = cx.substitute(&[node], &[(guard, k)])?[0];
        self.simplify(cx, s, self.cfg.per_side)
    }

    fn best_cut(&mut self, cx: &mut Context, node: Expr) -> Result<Option<Cut>, Error> {
        let (size, guards) = self.guards(cx, node)?;
        let mut best: Option<Cut> = None;
        for guard in guards {
            if self.spent_out() {
                break;
            }
            let then = self.side(cx, node, guard, true)?;
            let els = self.side(cx, node, guard, false)?;
            if then == els {
                continue;
            }
            let constants =
                u8::from(cx.as_const(then)?.is_some()) + u8::from(cx.as_const(els)?.is_some());
            if constants == 0 {
                let small = |cx: &mut Context, e: Expr| -> Result<bool, Error> {
                    Ok(matches!(cx.dag_size(&[e], size / 2)?, Bounded::Exact(n) if n <= size / 2))
                };
                if !small(cx, then)? || !small(cx, els)? {
                    continue;
                }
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
}
