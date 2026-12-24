//! The prover's stages that read a question by its terms and by its cases.
//!
//! **Terms first.** The engine simplifies a predicate as one root, and the passes that would
//! fold a word-level value on its own (the linear-MBA signature of a sum, the demanded bits of
//! a mask) see it under a comparison whose rewrites run first. [`simplify_terms`] simplifies
//! the values the predicate compares before the predicate: a 461-node address that folds to
//! `select(x != 0x4f470000, 56, 432) + base` alone in 5 ms left a 17,022-gate circuit when it
//! was simplified as `address == k`.
//!
//! **By cases** ([`Config::case_splits`]). A question the search leaves open, or whose circuit
//! is too large, is split on the small 1-bit conditions of its simplified goal
//! ([`crate::cases`]), and each case is a question of its own: the goal under a path of
//! conditions. A case whose goal folds to `true` holds; one that folds to `false` refutes the
//! question wherever its path can hold, which a search of the path's few conditions finds
//! (a needle `x == 0x4f470000` that no sample meets); the others are searched alone. The cases
//! partition the inputs, so the question holds when every case does.

use super::{Config, Model};
use crate::engine::{Engine, Run};
use crate::error::Error;
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::{BinOp, Expr, UnOp};

/// The most terms [`simplify_terms`] collects from one predicate.
const MAX_TERMS: usize = 64;

/// Divide every simplification counter so child calls share the parent's allowance.
pub(super) fn share(b: &crate::engine::Budget, n: u64) -> crate::engine::Budget {
    let h = |v: u64| v / n;
    crate::engine::Budget {
        node_visits: h(b.node_visits),
        candidates: h(b.candidates),
        match_steps: h(b.match_steps),
        rewrites: h(b.rewrites),
        new_nodes: h(b.new_nodes),
        fact_work: h(b.fact_work),
        pass_work: h(b.pass_work),
        mba_calls: h(b.mba_calls),
        mba_steps: h(b.mba_steps),
        eqsat_nodes: h(b.eqsat_nodes),
        eqsat_work: h(b.eqsat_work),
    }
}

pub(super) fn half(b: &crate::engine::Budget) -> crate::engine::Budget {
    share(b, 2)
}

/// The most nodes of the Boolean spine [`simplify_terms`] walks.
const MAX_SPINE: usize = 4096;

/// For a deep word comparison the operand pass can remove the circuit before SAT.
/// Small predicates and zero tests of a shifted extension are cheaper predicate-first.
pub(super) fn prefer_terms(cx: &Context, goal: u32) -> bool {
    let meta = &cx.meta[goal as usize];
    let n = cx.node(goal);
    if meta.height < 32 || meta.tree < 1024 {
        return false;
    }
    match n.op {
        OpCode::Not => true,
        OpCode::Eq | OpCode::Ne if cx.wid(n.a) > 1 => {
            ![(n.a, n.b), (n.b, n.a)].into_iter().any(|(k, t)| {
                cx.const_val(k).is_some_and(|v| v.is_zero())
                    && cx.node(t).op == OpCode::Shl
                    && cx.node(cx.node(t).a).op == OpCode::Zext
            })
        }
        _ => false,
    }
}

/// Both predicates still test membership in a set of literals: each is
/// `!(word != a & word != b & ...)`, on one word and at least two distinct
/// literals. A changed word is expected; there is no need to reopen the
/// original's word merely because it serves several comparisons.
pub(super) fn retains_word_membership(cx: &Context, original: u32, residual: u32) -> bool {
    fn scan(
        cx: &Context,
        i: u32,
        left: &mut usize,
        first: &mut Option<(u32, u32)>,
        distinct: &mut bool,
    ) -> bool {
        // Charge every occurrence, even a repeated reference to a shared And.
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let n = cx.node(i);
        if n.op == OpCode::And {
            return scan(cx, n.a, left, first, distinct) && scan(cx, n.b, left, first, distinct);
        }
        if n.op != OpCode::Ne || cx.wid(n.a) == 1 {
            return false;
        }
        let (word, literal) = match (cx.is_const(n.a), cx.is_const(n.b)) {
            (false, true) => (n.a, n.b),
            (true, false) => (n.b, n.a),
            _ => return false,
        };
        let (w, k) = *first.get_or_insert((word, literal));
        *distinct |= k != literal;
        w == word
    }

    [residual, original].into_iter().all(|i| {
        let n = cx.node(i);
        if n.op != OpCode::Not || cx.node(n.a).op != OpCode::And {
            return false;
        }
        let mut left = 2 * MAX_TERMS - 1;
        let mut first = None;
        let mut distinct = false;
        scan(cx, n.a, &mut left, &mut first, &mut distinct) && distinct
    })
}

/// Whether the residual is less than half the original DAG. Bound both walks:
/// a residual larger than `cap` does not qualify.
pub(super) fn more_than_halved(
    cx: &mut Context,
    original: u32,
    residual: u32,
    cap: u32,
) -> Result<bool, Error> {
    let crate::Bounded::Exact(size) = cx.dag_size(&[cx.handle(residual)], cap)? else {
        return Ok(false);
    };
    Ok(matches!(
        cx.dag_size(&[cx.handle(original)], 2 * size)?,
        crate::Bounded::AtLeast(_)
    ))
}

/// The trial has changed an equality test into a much smaller ordering test.
pub(super) fn reduced_ordering(
    cx: &mut Context,
    original: u32,
    residual: u32,
) -> Result<bool, Error> {
    Ok(matches!(cx.node(original).op, OpCode::Eq | OpCode::Ne)
        && matches!(
            cx.node(residual).op,
            OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle
        )
        && more_than_halved(cx, original, residual, 256)?)
}

/// Fold a comparison of a selected word using its two arms, without walking the
/// selector or substituting into the DAG. A mask and a complement on literal arms
/// need only two constant evaluations; an arm identical to the comparison operand
/// leaves at most one guarded comparison.
pub(super) fn selected_comparison(cx: &mut Context, goal: u32) -> Result<Option<u32>, Error> {
    let cmp = cx.node(goal);
    let eq = match cmp.op {
        OpCode::Eq => true,
        OpCode::Ne => false,
        _ => return Ok(None),
    };
    let leaf = |i| matches!(cx.node(i).op, OpCode::Sym | OpCode::Const);
    let (word, other) = match (leaf(cmp.a), leaf(cmp.b)) {
        (false, true) => (cmp.a, cmp.b),
        (true, false) => (cmp.b, cmp.a),
        _ => return Ok(None),
    };
    let mut n = cx.node(word);
    // select(g, x, y) == x iff g || y == x, and similarly for the other arm/polarity.
    if n.op == OpCode::Select && (n.b == other || n.c == other) {
        let matched = n.b == other;
        let arm = if matched { n.c } else { n.b };
        let guard = if matched == eq {
            n.a
        } else {
            cx.c_un(UnOp::Not, n.a)?
        };
        let comparison = cx.c_cmp(
            if eq {
                crate::CmpOp::Eq
            } else {
                crate::CmpOp::Ne
            },
            arm,
            other,
        )?;
        return Ok(Some(cx.c_bin(
            if eq { BinOp::Or } else { BinOp::And },
            guard,
            comparison,
        )?));
    }
    let Some(target) = cx.const_val(other) else {
        return Ok(None);
    };
    let mask = if n.op == OpCode::And {
        let (src, mask) = if let Some(mask) = cx.const_val(n.b) {
            (n.a, mask)
        } else if let Some(mask) = cx.const_val(n.a) {
            (n.b, mask)
        } else {
            return Ok(None);
        };
        n = cx.node(src);
        Some(mask)
    } else {
        None
    };
    let invert = n.op == OpCode::Not;
    if invert {
        n = cx.node(n.a);
    }
    if n.op != OpCode::Select {
        return Ok(None);
    }
    let (Some(t), Some(f)) = (cx.const_val(n.b), cx.const_val(n.c)) else {
        return Ok(None);
    };
    let test = |mut value| {
        if invert {
            value = crate::BitVec::un_unchecked(UnOp::Not, &value);
        }
        if let Some(mask) = &mask {
            value = crate::BitVec::bin_unchecked(BinOp::And, &value, mask);
        }
        (value == target) == eq
    };
    Ok(Some(match (test(t), test(f)) {
        (true, false) => n.a,
        (false, true) => cx.c_un(UnOp::Not, n.a)?,
        (value, _) => cx.mk_const_u64(1, u64::from(value))?,
    }))
}

pub(super) fn compares_leaves(cx: &Context, goal: u32) -> bool {
    let n = cx.node(goal);
    n.op.as_cmp().is_some()
        && [n.a, n.b]
            .into_iter()
            .all(|i| matches!(cx.node(i).op, OpCode::Sym | OpCode::Const))
}

/// Whether to try the operand first, and the largest *unfinished* predicate
/// to continue from (zero: preserve the original predicate on a budget stop).
pub(super) fn word_trial_cap(
    cx: &mut Context,
    goal: u32,
    cfg: &Config,
) -> Result<Option<u32>, Error> {
    let n = cx.node(goal);
    if !matches!(n.op, OpCode::Eq | OpCode::Ne) {
        return Ok(None);
    }
    let leaf = |i| matches!(cx.node(i).op, OpCode::Sym | OpCode::Const);
    let word = match (leaf(n.a), leaf(n.b)) {
        (true, false) => cx.node(n.b),
        (false, true) => cx.node(n.a),
        _ => return Ok(None),
    };
    // A comparison can discard an extension or decide it from the high bits.
    // It needn't traverse the potentially expensive narrow word to do either.
    if matches!(word.op, OpCode::Zext | OpCode::Sext) {
        return Ok(None);
    }
    // Rewalking a large original is expensive. With several trial-sized
    // allowances of headroom, continue the full predicate pass on an equivalent
    // root if it lost at least half its DAG. Bound the size query itself.
    if cfg.simplify_budget.node_visits >= 65536 {
        let size = match cx.dag_size(&[cx.handle(goal)], 4096)? {
            crate::Bounded::Exact(size) | crate::Bounded::AtLeast(size) => size,
        };
        if size > 1024 {
            return Ok(Some(size / 2));
        }
    }
    // At ordinary sizes keep interior masked slices predicate-first: the
    // predicate exposes their demanded bits. Low prefixes of truncations are words.
    if word.op != OpCode::And {
        return Ok(Some(0));
    }
    let (src, mask) = if let Some(mask) = cx.const_val(word.b) {
        (cx.node(word.a), mask)
    } else if let Some(mask) = cx.const_val(word.a) {
        (cx.node(word.b), mask)
    } else {
        return Ok(Some(0));
    };
    let take_word = mask.to_u64().is_some_and(|bits| {
        // Several disjoint fields do not project to a single narrower comparison.
        let starts = bits & !(bits << 1);
        starts.count_ones() > 1
            || src.op == OpCode::Extract && src.b == 0 && bits & bits.wrapping_add(1) == 0
    });
    Ok(take_word.then_some(0))
}

/// Case discovery and all leaf simplifications share at most one small word pass.
/// A large primary allowance is not a reason to spend another large one after SAT.
fn case_budget(cfg: &Config) -> crate::engine::Budget {
    cfg.case_budget
        .min(&cfg.simplify_budget)
        .min(&crate::engine::Budget::fuel(1 << 13))
}

pub(super) fn residual_case_budget(
    cx: &Context,
    goal: u32,
    cfg: &Config,
    remaining: crate::engine::Budget,
) -> crate::engine::Budget {
    let cap = case_budget(cfg);
    let mut scan = cap;
    let credit = if has_input_choices(cx, goal, &mut scan) {
        cap
    } else {
        cap.min(&remaining)
    };
    // Charge the choice probe even when it finds nothing.
    let spent = cap.pass_work - scan.pass_work;
    credit.with_pass_work(credit.pass_work.saturating_sub(spent))
}

/// Word cases can simplify independently of SAT if distinct input comparisons select
/// their values. Look only in subtrees containing a select, within a fixed discovery cap.
fn has_input_choices(cx: &Context, goal: u32, budget: &mut crate::engine::Budget) -> bool {
    const SELECT: u128 = 1 << OpCode::Select as u8;
    if !matches!(cx.node(goal).op, OpCode::Eq | OpCode::Ne)
        || cx.meta[goal as usize].ops & SELECT == 0
    {
        return false;
    }
    let mut seen = IdMap::default();
    let mut stack = vec![goal];
    let mut first = None;
    while let Some(i) = stack.pop() {
        if seen.len() >= 512 || budget.pass_work == 0 {
            break;
        }
        if seen.insert(i, ()).is_some() {
            continue;
        }
        budget.pass_work -= 1;
        let n = cx.node(i);
        if n.op == OpCode::Select {
            let guard = cx.node(n.a);
            if matches!(guard.op, OpCode::Eq | OpCode::Ne)
                && matches!(
                    (cx.node(guard.a).op, cx.node(guard.b).op),
                    (OpCode::Sym, OpCode::Const) | (OpCode::Const, OpCode::Sym)
                )
            {
                if first.is_some_and(|g| g != n.a) {
                    return true;
                }
                first = Some(n.a);
            }
        }
        stack.extend(
            n.children()
                .filter(|&c| cx.meta[c as usize].ops & SELECT != 0),
        );
    }
    false
}

/// Under equal inputs, identical computations have equal results. Compare the two
/// DAGs in lockstep using the *retained* premises' equality classes. A mismatch or
/// exhausted allowance leaves the original comparison for the engine and SAT.
/// Returns false if a required comparison cannot hold in this scope.
pub(super) fn prune_congruent(
    cx: &Context,
    scope: &crate::Assumptions,
    units: &mut Vec<u32>,
    allowance: &mut crate::engine::Allowance,
) -> bool {
    if scope.store.env.root.is_empty()
        || scope.store.declaration_revision != cx.declaration_revision
    {
        return true;
    }
    // A miss must leave credit for normalizing the original residual. Share this
    // cap across comparisons rather than granting it anew to each pair of words.
    let limit = (allowance.remaining().pass_work / 8).min(512);
    let mut work = 0;
    let mut pairs = Vec::new();
    let mut seen = IdMap::default();
    let mut feasible = true;
    units.retain(|&unit| {
        if !feasible || work == limit {
            return true;
        }
        let mut cmp = cx.node(unit);
        let negated = cmp.op == OpCode::Not;
        if negated {
            cmp = cx.node(cmp.a);
        }
        let on_equal = match cmp.op {
            OpCode::Eq | OpCode::Ule | OpCode::Sle => true,
            OpCode::Ne | OpCode::Ult | OpCode::Slt => false,
            _ => return true,
        };
        seen.clear();
        pairs.clear();
        pairs.push((cmp.a, cmp.b));
        while let Some((a, b)) = pairs.pop() {
            if work == limit {
                return true;
            }
            work += 1;
            let a = scope.store.env.find(a).0;
            let b = scope.store.env.find(b).0;
            if a == b || seen.insert((a, b), ()).is_some() {
                continue;
            }
            let (l, r) = (cx.node(a), cx.node(b));
            let arity = l.op.arity();
            // Non-child fields encode constants, symbol identity, extract offsets,
            // floating formats, extension IDs, etc. Congruence needs all of them.
            if l.op != r.op
                || l.width != r.width
                || l.aux != r.aux
                || arity == 0
                || (arity == 1 && l.b != r.b)
                || (arity < 3 && l.c != r.c)
            {
                return true;
            }
            pairs.extend(l.children().zip(r.children()).filter(|(a, b)| a != b));
        }
        feasible = on_equal != negated;
        false
    });
    allowance.spend(&crate::engine::Budget {
        pass_work: work,
        ..crate::engine::Budget::ZERO
    });
    feasible
}

/// `goal` with the word-level operands of the comparisons on its Boolean spine (its `!`, `&`,
/// `|`, `^` and 1-bit selects) simplified as one call of `engine` under `run`. Exact where
/// `run`'s assumptions hold, as every simplification of the question is.
pub(super) fn simplify_terms(
    cx: &mut Context,
    engine: &Engine,
    goal: u32,
    run: Run<'_>,
    primary: bool,
) -> Result<u32, Error> {
    let n = cx.node(goal);
    if matches!(n.op, OpCode::Eq | OpCode::Ne) && cx.wid(n.a) > 1 {
        let leaf = |i| matches!(cx.node(i).op, OpCode::Sym | OpCode::Const);
        let (left, right) = (leaf(n.a), leaf(n.b));
        if left && right {
            return Ok(goal);
        }
        if left || right {
            let word = if left { n.b } else { n.a };
            let simplified = engine.run(cx, &[cx.handle(word)], run)?.roots[0].expr;
            let id = cx.id(simplified)?;
            return if id == word {
                Ok(goal)
            } else if left {
                cx.rebuild(goal, [n.a, id, n.c])
            } else {
                cx.rebuild(goal, [id, n.b, n.c])
            };
        }
    }
    let mut terms: Vec<u32> = Vec::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![goal];
    while let Some(i) = stack.pop() {
        if seen.len() >= MAX_SPINE || seen.insert(i, ()).is_some() {
            continue;
        }
        let n = cx.node(i);
        // A Boolean relation or several independent words needs the predicate's
        // joint guard facts. Don't spend its primary allowance on them separately.
        if primary
            && (n.op == OpCode::Xor && n.width == 1
                || matches!(n.op, OpCode::Eq | OpCode::Ne) && cx.wid(n.a) == 1)
        {
            return Ok(goal);
        }
        match n.op {
            OpCode::Not if cx.wid(i) == 1 => stack.push(n.a),
            OpCode::And | OpCode::Or | OpCode::Xor if cx.wid(i) == 1 => {
                stack.extend([n.a, n.b]);
            }
            OpCode::Select if cx.wid(i) == 1 => stack.extend([n.a, n.b, n.c]),
            OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle => {
                if cx.wid(n.a) == 1 {
                    stack.extend([n.a, n.b]);
                    continue;
                }
                for side in [n.a, n.b] {
                    if terms.len() < MAX_TERMS
                        && cx.const_val(side).is_none()
                        && cx.node(side).op != OpCode::Sym
                        && !terms.contains(&side)
                    {
                        if primary && !terms.is_empty() {
                            return Ok(goal);
                        }
                        terms.push(side);
                    }
                }
            }
            _ => {}
        }
    }
    if terms.is_empty() {
        return Ok(goal);
    }
    let roots: Vec<_> = terms.iter().map(|&t| cx.handle(t)).collect();
    let out = engine.run(cx, &roots, run)?;
    let mut repl: IdMap<u32, u32> = IdMap::default();
    for (&t, r) in terms.iter().zip(&out.roots) {
        let s = cx.id(r.expr)?;
        if s != t {
            repl.insert(t, s);
        }
    }
    if repl.is_empty() {
        return Ok(goal);
    }
    Ok(cx.substitute_ids(&[goal], &repl)?[0])
}

/// What the case stage needs, kept from building a question until its search runs out or its
/// circuit is too large ([`Config::case_splits`]).
pub(super) struct CaseStage {
    pub(super) engine: Engine,
    /// The goal as simplification left it.
    pub(super) goal: u32,
    /// Before word simplification, which may have distributed a shared field into its uses.
    pub(super) source: u32,
    /// The constraints the goal is asked under.
    pub(super) cons: Vec<u32>,
    /// The prefix supplied by the caller. Later constraints were lifted out of the
    /// predicate and must be part of any guard returned for that predicate.
    pub(super) external_constraints: usize,
    pub(super) cfg: Config,
}

/// What the cases decided.
pub(super) enum Verdict {
    Deadline,
    /// Every case holds.
    Proved,
    /// A case fails at this assignment (to be checked on the question as asked).
    Refuted(Model),
    /// Not every case was decided: the condition under which the undecided ones fail (the
    /// negated goal, where nothing split), and whether each of those fails wherever its path
    /// holds (see [`super::Unknown::Guarded`]).
    Open(Option<(Expr, bool)>),
}

/// The work of the case stage ([`Stats::cases`](super::Stats::cases)).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct CaseSplits {
    /// Whether the stage ran.
    pub ran: bool,
    /// The cases of the goal (1 when nothing split).
    pub cases: u32,
    /// Cases whose goal holds: folded to `true`, or proved by their own search.
    pub held: u32,
    /// Cases whose path no input meets.
    pub empty: u32,
    /// Cases left undecided.
    pub open: u32,
}

/// Prove two cofactors of one shared word selector, each over a free field. An
/// identity for every value of the fresh word holds at the original projection;
/// neither nonconstant residuals nor abstract counterexamples escape this proof.
fn field_cofactors(
    cx: &mut Context,
    engine: &Engine,
    roots: [u32; 2],
    remaining: crate::engine::Budget,
    deadline: Option<crate::engine::Deadline<'_>>,
) -> Result<bool, Error> {
    use crate::engine::{Allowance, Budget};
    use std::collections::VecDeque;

    const CAP: u32 = 256;
    const OPS: u128 = (1 << OpCode::Extract as u8) | (1 << OpCode::Select as u8);
    let mut credit = Allowance::new(remaining);
    for (idx, root) in roots.into_iter().enumerate() {
        if idx != 0 && root == roots[0]
            || cx.meta[root as usize].ops & OPS != OPS
            || cx.meta[root as usize].height >= CAP
        {
            continue;
        }
        // Bound sizing itself, then reserve the walks below: finding the guard,
        // substituting it, sizing and scanning each cofactor and replacing its field.
        if credit.remaining().pass_work < u64::from(CAP + 1) || credit.remaining().node_visits == 0
        {
            return Ok(false);
        }
        let size = cx.dag_size(&[cx.handle(root)], CAP)?;
        let n = match size {
            crate::Bounded::Exact(n) | crate::Bounded::AtLeast(n) => n,
        };
        credit.spend(&Budget::ZERO.with_pass_work(u64::from(n)));
        if !matches!(size, crate::Bounded::Exact(_)) {
            continue;
        }
        let walks = u64::from(5 * n + 12 * (CAP + 1));
        if walks > credit.remaining().pass_work {
            return Ok(false);
        }
        credit.spend(&Budget::ZERO.with_pass_work(walks));
        let mut queue = VecDeque::from([root]);
        let mut seen = IdMap::default();
        let mut first = None;
        let mut repeated = false;
        while let Some(i) = queue.pop_front() {
            if seen.insert(i, ()).is_some() {
                continue;
            }
            let n = cx.node(i);
            if n.op == OpCode::Select {
                if n.width > 1 {
                    if first == Some(n.a) {
                        repeated = true;
                        break;
                    }
                    first.get_or_insert(n.a);
                }
                queue.extend([n.b, n.c]);
            } else {
                queue.extend(n.children());
            }
        }
        let Some(guard) = first.filter(|_| repeated) else {
            continue;
        };

        let before = cx.len();
        let (arms, refused) = cx.as_engine_limited(credit.remaining().new_nodes, |cx| {
            let mut arms = [cx.handle(root); 2];
            for (arm, value) in arms.iter_mut().zip([true, false]) {
                let k = cx.bool(value)?;
                let side = cx.substitute(&[*arm], &[(cx.handle(guard), k)])?[0];
                if !matches!(cx.dag_size(&[side], CAP)?, crate::Bounded::Exact(_)) {
                    return Ok(None);
                }
                // Among reused computed fields take the most-read one, deterministically.
                let mut uses = IdMap::<u32, u32>::default();
                let mut best = (1, 0);
                for i in cx.post_order_ids(&[cx.id(side)?]) {
                    for c in cx.node(i).children() {
                        let field = cx.node(c);
                        if field.op == OpCode::Extract && field.width > 1 {
                            let count = uses.entry(c).or_default();
                            *count += 1;
                            best = best.max((*count, c));
                        }
                    }
                }
                if best.0 < 2 {
                    return Ok(None);
                }
                let field = best.1;
                let free = cx.fresh_symbol(cx.width_of(field))?;
                *arm = cx.substitute(&[side], &[(cx.handle(field), free)])?[0];
            }
            Ok::<_, Error>(Some(arms))
        });
        credit.spend(&Budget::ZERO.with_new_nodes((cx.len() - before) as u64));
        if refused {
            return Ok(false);
        }
        let Some(arms) = arms? else { continue };
        // Only one arm pair gets engine time. Unused credit rolls to the second arm.
        for (i, arm) in arms.into_iter().enumerate() {
            if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                return Ok(false);
            }
            let cap = if i == 0 {
                half(&credit.remaining())
            } else {
                credit.remaining()
            };
            let mut run = Run::default()
                .with_per_call(cap)
                .with_allowance(&mut credit);
            if let Some(d) = deadline {
                run = run.with_deadline(d);
            }
            let result = engine.run(cx, &[arm], run)?.roots[0].expr;
            if !cx.as_const(result)?.is_some_and(|v| !v.is_zero()) {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    Ok(false)
}

#[cfg(test)]
#[test]
fn a_projected_field_must_hold_on_both_cofactors() {
    let mut cx = Context::new();
    let engine = super::Simplifiers::new();
    let engine = engine.engine(true, false);
    for (correction, holds) in [("t & y", true), ("t | y", false)] {
        // (t+y) - 2*(t&y) and (t|y) - (t&y) both equal t^y.
        let src = format!(
            "let t = extract<3,8>(x:64 * z); \
             let a = select(p:1, t + y:8, t | y); \
             let b = select(p, (t & y) * 2, {correction}); a - b == (t ^ y)"
        );
        let root = cx
            .parse(&src, &crate::ParseOptions::width(crate::Width::W64))
            .unwrap();
        let roots = [cx.id(root).unwrap(); 2];
        let zero = crate::engine::Budget::ZERO;
        let fuel = crate::engine::Budget::fuel(8192);
        assert!(!field_cofactors(&mut cx, engine, roots, zero, None).unwrap());
        assert_eq!(
            field_cofactors(&mut cx, engine, roots, fuel, None).unwrap(),
            holds
        );
    }
}

impl CaseStage {
    /// The cases decided within `limits`, shared among the cases searched. `large` where the
    /// question's circuit passed its cap: a case whose conditions are half its goal or more
    /// would pass it again, and stays open unsearched.
    pub(super) fn run(
        self,
        cx: &mut Context,
        limits: super::Limits,
        stats: &mut CaseSplits,
        large: bool,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Verdict, Error> {
        let stopped = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        if stopped() {
            return Ok(Verdict::Deadline);
        }
        let guarded = |cx: &mut Context, mut g: Expr, exact| -> Result<Verdict, Error> {
            for &unit in &self.cons[self.external_constraints..] {
                g = cx.bin(BinOp::And, g, cx.handle(unit))?;
            }
            Ok(Verdict::Open(Some((g, exact))))
        };
        stats.ran = true;
        let budget = case_budget(&self.cfg);
        let saturated = limits.propagations == 0 || limits.conflicts == 0;
        // Front-end setup is not a SAT propagation. Even an explicitly deeper tree
        // cannot launch a fresh front end for dozens of paths after SAT runs out.
        let depth = if saturated {
            self.cfg.case_splits.min(3)
        } else {
            self.cfg.case_splits
        };
        let mut per_side = share(&budget, 16);
        if saturated && cx.meta[self.goal as usize].ops & (1 << OpCode::Select as u8) != 0 {
            // After choosing an explicit selector, its arm may need several word passes
            // even on a small DAG. Share pass work over eight sides instead of sixteen;
            // neither the tree's total credit nor any other side counter increases.
            per_side.pass_work = budget.pass_work / 8;
        }
        let mut ccfg = crate::cases::Config::default()
            .with_max_depth(depth)
            .with_max_leaves(1 << depth.min(6))
            .with_per_side(crate::cases::Config::default().per_side.min(&per_side))
            .with_budget(budget);
        // Without SAT credit, speculative guards only pay off if word simplification
        // settles a side. Keep explicit selectors; ration the other candidates.
        if saturated {
            ccfg.candidates = (budget.node_visits / 1024).min(ccfg.candidates as u64) as usize;
        }
        let goal = cx.handle(self.goal);
        let mut cons_assumptions = crate::Assumptions::new();
        for &c in &self.cons {
            cons_assumptions.assume_true(cx, cx.handle(c))?;
            if cons_assumptions.is_infeasible() {
                stats.held = 1;
                return Ok(Verdict::Proved);
            }
        }
        let d = crate::cases::decompose_simplified_until(
            cx,
            &self.engine,
            goal,
            (!self.cons.is_empty()).then_some(&cons_assumptions),
            &ccfg,
            deadline,
        )?;
        if stopped() {
            return Ok(Verdict::Deadline);
        }
        let mut leaves = d.cases.leaves();
        stats.cases = leaves.len() as u32;
        if let [(_, leaf)] = leaves[..] {
            match cx.as_const(leaf)? {
                Some(v) if !v.is_zero() => {
                    stats.held = 1;
                    return Ok(Verdict::Proved);
                }
                None => {
                    if saturated
                        && field_cofactors(
                            cx,
                            &self.engine,
                            [self.goal, self.source],
                            budget.saturating_sub(&d.spent),
                            deadline,
                        )?
                    {
                        stats.cases = 2;
                        stats.held = 2;
                        return Ok(Verdict::Proved);
                    }
                    if stopped() {
                        return Ok(Verdict::Deadline);
                    }
                    stats.open = 1;
                    let fails = cx.un(UnOp::Not, leaf)?;
                    return guarded(cx, fails, true);
                }
                // Both sides may have folded to false. A model still has to meet all
                // the constraints; ask for it below rather than refuting unconditionally.
                Some(_) => {}
            }
        }
        // The cases that fail outright first: their paths are all there is to search.
        leaves.sort_by_key(|(_, l)| match cx.as_const(*l) {
            Ok(Some(v)) if v.is_zero() => 0,
            Ok(Some(_)) => 2,
            _ => 1,
        });
        let searched = leaves
            .iter()
            .filter(|(_, l)| !matches!(cx.as_const(*l), Ok(Some(v)) if !v.is_zero()))
            .count()
            .max(1) as u64;
        let samples = if saturated {
            self.cfg.samples.min(256)
        } else {
            self.cfg.samples
        };
        // Each case's search gets an equal share of the limits, through the solver's front
        // end: word-level repair solves a path's `t == x` for `x`, and its equation solving
        // and quick search take the path's few conditions first.
        let sub = Config {
            case_splits: 0,
            escalation: false,
            certificate: false,
            max_conflicts: limits.conflicts / searched,
            max_propagations: limits.propagations / searched,
            simplify_budget: share(&budget.saturating_sub(&d.spent), searched),
            samples: 64 * (samples / 64 / searched as u32),
            // Even without SAT credit, constructing a small circuit can fold a
            // leaf to a constant. Share its gate limit rather than forbidding it.
            max_nodes: if saturated {
                self.cfg.max_nodes.min(1 << 14)
            } else {
                self.cfg.max_nodes
            } / searched as usize,
            // Enumeration and opaque reading belonged to the parent. Do not start a tree
            // of these inside each leaf, or sweep before a search with no SAT work left.
            exhaustive_inputs: 0,
            enumeration_work: 0,
            opaque_checks: false,
            sweeping: false,
            ..self.cfg
        };
        // A single-use solver has no reason to allow a quick circuit larger than its
        // parent, or to give both SAT attempts the full share independently.
        let mut quick = crate::solve::Config::quick_default();
        quick.max_nodes = quick.max_nodes.min(sub.max_nodes / 2);
        quick.max_conflicts = quick.max_conflicts.min(sub.max_conflicts / 2);
        quick.max_propagations = sub.max_propagations / 2;
        quick.samples = (sub.samples / 128) * 64;
        let quick = (quick.max_conflicts != 0 && quick.max_propagations != 0).then_some(quick);
        let scfg = crate::solve::Config::default()
            .with_prove(Config {
                max_nodes: sub.max_nodes - quick.map_or(0, |q| q.max_nodes),
                max_conflicts: sub.max_conflicts - quick.map_or(0, |q| q.max_conflicts),
                max_propagations: sub.max_propagations - quick.map_or(0, |q| q.max_propagations),
                samples: sub.samples - quick.map_or(0, |q| q.samples),
                ..sub
            })
            // No second check will reuse a circuit or answer. Search the equations
            // after substitution instead of retaining a circuit of the original path.
            .with_incremental(false)
            .with_cache_entries(0)
            // One SAT allowance per leaf, not per independent assertion slice or core
            // minimization check. Hensel's independent lifting budget is not a leaf share.
            .with_slice(false)
            .with_hensel(false)
            .with_minimize_cores(false)
            .with_quick(quick);
        // The undecided cases, each the conjunction of its path and (unless it is `false`)
        // its negated goal, and whether every one is `false`.
        let mut unless: Option<Expr> = None;
        let mut exact = true;
        // Solver setup (especially equation substitution and model repair) walks its
        // assertions outside the prover's simplification budget. Admit only small
        // complete problems: together at most 512 input DAG nodes after saturation,
        // allowing one admitted node per four remaining visits. Discovery can spend
        // all pass_work without exhausting visits or the small circuit allowance.
        let mut leaf_cap = if saturated {
            (512 / searched).min(sub.simplify_budget.node_visits / 4) as u32
        } else {
            u32::MAX
        };
        if large {
            // A problem half the size of the original would hit its gate cap again.
            // A larger original cannot tighten an already smaller leaf cap.
            let stop = leaf_cap.saturating_add(1).saturating_mul(2);
            if let crate::Bounded::Exact(n) = cx.dag_size(&[goal], stop)? {
                leaf_cap = leaf_cap.min((n / 2).saturating_sub(1));
            }
        }
        // Lowering a word program needs one visit per node, not the four reserved
        // for solver setup. Only spend the unused sampling share of a rejected leaf;
        // neither its SAT allowance nor the 512-node total increases.
        let sample_cap = (512 / searched).min(sub.simplify_budget.node_visits) as usize;
        let mut sample_cons = Vec::new();
        for (path, leaf) in leaves {
            if stopped() {
                return Ok(Verdict::Deadline);
            }
            let value = cx.as_const(leaf)?;
            if value.is_some_and(|v| !v.is_zero()) {
                stats.held += 1;
                continue;
            }
            // The case fails where its path, the constraints and (unless it is `false`) the
            // negated goal hold together.
            let mut fails: Vec<Expr> = Vec::with_capacity(path.len() + 1);
            for (guard, holds) in path {
                fails.push(if holds {
                    guard
                } else {
                    cx.un(UnOp::Not, guard)?
                });
            }
            let on_path = fails.len();
            if value.is_none() {
                fails.push(cx.un(UnOp::Not, leaf)?);
            }
            let predicates = fails.len();
            let fits = if leaf_cap == u32::MAX {
                true
            } else if predicates.saturating_add(self.cons.len()) > leaf_cap as usize {
                false
            } else {
                fails.extend(self.cons.iter().map(|&c| cx.handle(c)));
                let fits = matches!(cx.dag_size(&fails, leaf_cap)?, crate::Bounded::Exact(_));
                fails.truncate(predicates);
                fits
            };
            let status = if fits {
                let mut solver = crate::solve::Solver::new(scfg.clone());
                for &f in &fails[..on_path] {
                    solver.assert(cx, f)?;
                }
                for &c in &self.cons {
                    solver.assert(cx, cx.handle(c))?;
                }
                for &f in &fails[on_path..] {
                    solver.assert(cx, f)?;
                }
                match solver.check_within(cx, &[], deadline)? {
                    crate::solve::Status::Sat => {
                        let model = solver.model().cloned().unwrap_or_default();
                        return Ok(Verdict::Refuted(model));
                    }
                    s => Some(s),
                }
            } else {
                if saturated
                    && !large
                    && on_path != 0
                    && sub.samples >= 64
                    && sub.sample_mode == super::SampleMode::Random
                    && sample_cap > leaf_cap as usize
                    && on_path.saturating_add(self.cons.len()) <= sample_cap
                {
                    sample_cons.clear();
                    sample_cons.extend_from_slice(&self.cons);
                    sample_cons.extend(fails[..on_path].iter().map(|g| g.index()));
                    let goal = cx.id(leaf)?;
                    if let Some(model) = super::sample_words::try_sample_with_limit(
                        cx,
                        goal,
                        &sample_cons,
                        None,
                        &sub.with_samples(64),
                        sample_cap,
                        sub.simplify_budget.pass_work,
                    )
                    .and_then(|trial| trial.model)
                    {
                        return Ok(Verdict::Refuted(model));
                    }
                }
                None
            };
            match status {
                Some(crate::solve::Status::Unsat) if value.is_some() => stats.empty += 1,
                Some(crate::solve::Status::Unsat) => stats.held += 1,
                _ => {
                    stats.open += 1;
                    exact &= value.is_some();
                    if fails.is_empty() {
                        // A singleton false leaf with no path. The question is false
                        // wherever the (possibly lifted) constraints hold.
                        let always = cx.bool(true)?;
                        return guarded(cx, always, true);
                    }
                    let mut parts = fails.into_iter();
                    if let Some(first) = parts.next() {
                        let mut f = first;
                        for g in parts {
                            f = cx.bin(BinOp::And, f, g)?;
                        }
                        unless = Some(match unless {
                            Some(u) => cx.bin(BinOp::Or, u, f)?,
                            None => f,
                        });
                    }
                }
            }
        }
        Ok(match unless {
            Some(u) => return guarded(cx, u, exact),
            None if stats.open > 0 => Verdict::Open(None),
            None => Verdict::Proved,
        })
    }
}
