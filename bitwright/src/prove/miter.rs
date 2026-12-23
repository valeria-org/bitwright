//! Refute disjunctions of output mismatches under a shared abstraction.
//! Give distinct reads and wide arithmetic operations independent
//! arbitrary words. Shared terms still have a single value. This drops
//! consistency requirements, so only a refutation carries over. The
//! shared circuit supports SAT checks by output, or a decision diagram for
//! large families of comparisons controlled by a few inputs.
mod diagram;
pub(crate) mod guards;
pub(crate) mod ranked;

use super::{
    Blaster, Config,
    aig::{Aig, Cnf, FALSE, L, TRUE},
    sat,
};
use crate::{
    Context, Expr,
    engine::budget::{Counter, Meter},
    expr::OpCode,
    hash::IdSet,
};

/// Split only at a positive OR or negative AND, preserving polarity.
fn outputs(cx: &Context, root: Expr, meter: &mut Meter<'_>) -> Option<Vec<u32>> {
    let mut pending = vec![(root.index(), true)];
    let mut seen = IdSet::default();
    let mut leaves = Vec::new();
    while let Some((id, positive)) = pending.pop() {
        if !seen.insert((id, positive)) {
            continue;
        }
        meter.charge(Counter::NodeVisits, 1).ok()?;
        let n = cx.node(id);
        match (n.op, positive) {
            (OpCode::Not, _) => pending.push((n.a, !positive)),
            (OpCode::Or, true) | (OpCode::And, false) => {
                pending.extend([(n.b, positive), (n.a, positive)]);
            }
            (OpCode::Const, _) if cx.const_val(id)?.is_zero() == positive => {}
            (OpCode::Eq, false) | (OpCode::Ne, true) if leaves.len() < 512 => leaves.push(id),
            _ => return None,
        }
    }
    (leaves.len() >= 8).then_some(leaves)
}

/// Recognize repeated bit lanes without assuming that all lanes are
/// symmetric. If target is an instance of pattern under a consistent
/// substitution for each free input, falsity of pattern entails falsity
/// of target. Shared subgraphs must also constrain that substitution.
#[derive(Default)]
struct Matcher {
    stamp: u32,
    images: Vec<(u32, L)>,
    // Cache only cones that a complete match visited identically. Every
    // input in such a cone is protected against subsequent renaming.
    fixed: Vec<u32>,
    reuse: Option<(L, u32)>,
    pending: Vec<(L, L)>,
}

impl Matcher {
    fn instance(&mut self, g: &Aig, pattern: L, target: L, meter: &mut Meter<'_>) -> Option<bool> {
        // A shared input of an earlier lane may be renamed in a later
        // lane. If an old protection blocks it, try once without reuse.
        // Taking the saved epoch before walking bounds this to two tries.
        loop {
            self.stamp = self.stamp.checked_add(1)?;
            self.images.resize(g.len(), (0, 0));
            self.fixed.resize(g.len(), 0);
            // Keep the cache disabled if the walk fails or is interrupted.
            // An identical root may have been seen before all its inputs.
            let epoch = match self.reuse.take() {
                Some((prior, epoch)) if pattern == prior => epoch,
                _ => self.stamp,
            };
            self.pending.clear();
            self.pending.push((pattern, target));
            let mut work = 0u64;
            let mut valid = true;
            let mut retry = false;
            while let Some((p, q)) = self.pending.pop() {
                work += 1;
                if work.is_multiple_of(16_384) {
                    meter.deadline_now().ok()?;
                }
                let at = (p >> 1) as usize;
                let t = q ^ (p & 1);
                if self.fixed[at] == epoch {
                    if p == q {
                        continue;
                    }
                    if g.is_input(at) {
                        retry = epoch != self.stamp;
                        valid = false;
                        break;
                    }
                } else if p == q {
                    self.fixed[at] = epoch;
                }
                let image = &mut self.images[at];
                if image.0 == self.stamp {
                    if image.1 != t {
                        valid = false;
                        break;
                    }
                    continue;
                }
                *image = (self.stamp, t);
                if g.is_input(at) {
                    continue;
                }
                if p <= TRUE {
                    if p != q {
                        valid = false;
                        break;
                    }
                    continue;
                }
                let (a, b) = g.gate(at)?;
                let Some((c, d)) = g.gate((t >> 1) as usize).filter(|_| t & 1 == 0) else {
                    valid = false;
                    break;
                };
                if a == d || b == c {
                    self.pending.extend([(a, d), (b, c)]);
                } else {
                    self.pending.extend([(a, c), (b, d)]);
                }
            }
            meter.charge(Counter::PassWork, work).ok()?;
            if valid {
                self.reuse = Some((pattern, epoch));
            }
            if !retry {
                return Some(valid);
            }
        }
    }
}

pub(crate) fn refute(
    cx: &mut Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> bool {
    let [root] = es else { return false };
    if !(128..=40_000).contains(&order.len())
        || cx.any_declared()
        || cfg.max_conflicts < 4
        || cfg.max_propagations < 4
    {
        return false;
    }
    let Some(mut leaves) = outputs(cx, *root, meter) else {
        return false;
    };
    leaves.sort_by_key(|&id| (cx.node(cx.node(id).a).width, cx.meta[id as usize].height));
    // A long sequence of word comparisons may share a small set of
    // controls. Build all these cones before choosing a proof strategy.
    let batch = leaves.len() >= 64 && order.len() >= 1024 && cfg.max_propagations >= 1_000_000;
    let cap = cfg.max_nodes.min(if batch { 800_000 } else { 500_000 });
    let cap = cap.min(usize::try_from(meter.left_in(|b| b.pass_work)).unwrap_or(usize::MAX));
    if meter.deadline_now().is_err() {
        return false;
    }
    let mut b = Blaster::new(cx, cap);
    b.g.limit_nodes(cap);
    for &id in order {
        let n = b.cx.node(id);
        if n.op.as_ext().is_some() {
            return false;
        }
        // A routing identity may hold for every possible result of a
        // datapath operation. Keep small control arithmetic concrete.
        if n.op == OpCode::ArrSelect
            || n.width >= 8
                && matches!(
                    n.op,
                    OpCode::Add
                        | OpCode::Sub
                        | OpCode::Mul
                        | OpCode::Shl
                        | OpCode::LShr
                        | OpCode::AShr
                )
        {
            let inputs = (0..n.width).map(|_| b.g.input()).collect();
            b.bits.insert(id, inputs);
            if b.g.refused_gate() {
                return false;
            }
        }
    }
    let mut matcher = Matcher::default();
    let mut cnf = Cnf::empty(false);
    let mut solver = sat::Solver::new();
    let conflicts = (cfg.max_conflicts / 4).min(50_000);
    let propagations = (cfg.max_propagations / 4).min(100_000_000);
    let mut solve = |g: &Aig, roots: &[L], meter: &mut Meter<'_>| -> Option<()> {
        meter.deadline_now().ok()?;
        cnf.extend(g, roots, &mut solver, false);
        for &bit in roots {
            meter.deadline_now().ok()?;
            let limits = sat::Limits {
                conflicts: conflicts.saturating_sub(solver.conflicts),
                propagations: propagations
                    .saturating_sub(solver.propagations)
                    .min(1_000_000),
            };
            if !matches!(
                solver.solve_assuming(&[cnf.lit(bit)], limits),
                sat::Answer::Unsat
            ) {
                return None;
            }
        }
        Some(())
    };
    let mut charged = 0;
    let mut deferred = Vec::new();
    let mut check = |id| -> Option<()> {
        meter.deadline_now().ok()?;
        let n = b.cx.node(id);
        let x = b.blast(n.a).ok()?;
        let y = b.blast(n.b).ok()?;
        matcher.reuse = None;
        let mut roots = Vec::new();
        for (u, v) in x.into_iter().zip(y) {
            let bit = b.g.xor(u, v);
            if bit == FALSE {
                continue;
            }
            if let Some(&first) = roots.first()
                && matcher.instance(&b.g, first, bit, meter)?
            {
                continue;
            }
            roots.push(bit);
        }
        if b.too_large
            || b.g.refused_gate()
            || b.g.len() > cap
            || !b.arrays.is_empty()
            || !b.ext_calls.is_empty()
        {
            return None;
        }
        meter
            .charge(Counter::PassWork, (b.g.len() - charged) as u64)
            .ok()?;
        charged = b.g.len();
        if roots.is_empty() {
            return Some(());
        }
        if batch {
            deferred.extend(roots);
            Some(())
        } else {
            solve(&b.g, &roots, meter)
        }
    };
    let ready = leaves.into_iter().all(|id| check(id).is_some());
    let proved = ready
        && (deferred.is_empty()
            || match diagram::refute(
                &b.g,
                &deferred,
                cfg.max_nodes,
                cfg.max_propagations / 2,
                meter,
            ) {
                Some(result) => result,
                None => solve(&b.g, &deferred, meter).is_some(),
            });
    cfg.max_conflicts = cfg.max_conflicts.saturating_sub(solver.conflicts);
    cfg.max_propagations = cfg.max_propagations.saturating_sub(solver.propagations);
    proved && meter.deadline_now().is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, Width};

    fn attempt(cx: &mut Context, roots: &[Expr], cfg: &mut Config) -> bool {
        let ids = roots.iter().map(|e| e.index()).collect::<Vec<_>>();
        let order = cx.post_order_ids(&ids);
        let mut meter = Meter::new(cfg.simplify_budget, None);
        refute(cx, roots, &order, cfg, &mut meter)
    }

    #[test]
    fn only_a_proof_for_every_output_suffices() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::W8;
        let f = cx.array_symbol("f", w, w)?;
        let x = cx.symbol("x", w)?;
        let mut all_equal = cx.bool(true)?;
        let mut different = cx.bool(false)?;
        for i in 0..32 {
            let y = cx.symbol(format!("y{i}"), w)?;
            let a = cx.array_select(f, y)?;
            let p = cx.xor(x, a)?;
            let b = cx.xor(x, p)?;
            let same = cx.eq(a, b)?;
            let diff = cx.ne(a, b)?;
            all_equal = cx.and(all_equal, same)?;
            different = cx.or(different, diff)?;
        }
        let not_all = cx.not(all_equal)?;
        let count = cx.len();
        let mut cfg = Config::default();
        for goal in [not_all, different] {
            assert!(attempt(&mut cx, &[goal], &mut cfg));
        }
        assert_eq!(cx.len(), count);
        let mask = cx.constant_u64(w, 0x80)?;
        let changed = cx.xor(x, mask)?;
        let actual = cx.ne(x, changed)?;
        let possible = cx.or(not_all, actual)?;
        assert!(!attempt(&mut cx, &[possible], &mut cfg));
        assert!(!attempt(&mut cx, &[not_all, actual], &mut cfg));
        assert!(!attempt(&mut cx, &[all_equal], &mut cfg));
        cfg.max_conflicts = 1;
        assert!(!attempt(&mut cx, &[different], &mut cfg));
        Ok(())
    }

    #[test]
    fn lane_matching_preserves_shared_inputs_and_polarity() {
        let mut m = Matcher::default();
        let mut meter = Meter::new(Config::default().simplify_budget, None);
        let mut g = Aig::new();
        let a = g.input();
        let b = g.input();
        let c = g.input();
        let d = g.input();
        let shared = g.and(a, b);
        let p = g.and(a ^ 1, c);
        let pattern = g.and(shared, p);
        let distractor = g.and(d ^ 1, c);
        let target = g.and(shared, distractor);
        assert_eq!(m.instance(&g, pattern, target, &mut meter), Some(false));
        let renamed = g.and(d, b);
        let matching = g.and(renamed, distractor);
        // d is later in the graph than c. The greedy matcher may miss
        // that renaming. An aligned renaming must still be recognized.
        let alternate = g.and(a ^ 1, d);
        let aligned = g.and(shared, alternate);
        assert_eq!(m.instance(&g, pattern, aligned, &mut meter), Some(true));
        let values = g.eval_words(|i| {
            let stride = 1u32 << i;
            u64::MAX / ((1u64 << stride) + 1)
        });
        assert_eq!(Aig::word(&values, pattern), 0);
        assert_ne!(Aig::word(&values, target), 0);
        assert_eq!(Aig::word(&values, matching), 0);
        // All lanes of this tiny circuit can be checked exhaustively.
        for x in 0..(2 * g.len() as L) {
            for y in 0..(2 * g.len() as L) {
                if Aig::word(&values, x) == 0 && m.instance(&g, x, y, &mut meter) == Some(true) {
                    assert_eq!(Aig::word(&values, y), 0);
                }
            }
        }
    }

    #[test]
    fn batch_checks_all_words_including_the_last_mismatch() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::W8;
        let mut different = cx.bool(false)?;
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        // A nontrivial equality per word, with the same two shared
        // controls. The number of reachable expressions selects batching.
        for i in 0..192 {
            let z = cx.symbol(format!("z{i}"), w)?;
            let p = cx.and(x, z)?;
            let q = cx.and(y, z)?;
            let lhs = cx.or(p, q)?;
            let xy = cx.or(x, y)?;
            let rhs = cx.and(xy, z)?;
            let diff = cx.ne(lhs, rhs)?;
            different = cx.or(different, diff)?;
        }
        assert!(cx.post_order_ids(&[different.index()]).len() >= 1024);
        let mut cfg = Config::default();
        assert!(attempt(&mut cx, &[different], &mut cfg));
        let actual = cx.ne(x, y)?;
        let possible = cx.or(different, actual)?;
        assert!(!attempt(&mut cx, &[possible], &mut cfg));
        Ok(())
    }

    #[test]
    fn cached_lanes_keep_their_shared_inputs_fixed() {
        let mut g = Aig::new();
        let a = g.input();
        let b = g.input();
        let c = g.input();
        let d = g.input();
        let fixed = g.and(a, b);
        let mut family = g.and(a ^ 1, c);
        let mut sibling = g.and(a ^ 1, d);
        let other = g.input();
        let mut wrong = g.and(d ^ 1, other);
        for _ in 0..4 {
            let k = g.input();
            family = g.and(family, k);
            sibling = g.and(sibling, k);
            wrong = g.and(wrong, k);
        }
        let pattern = g.and(fixed, family);
        let aligned = g.and(fixed, sibling);
        let conflict = g.and(other, d);
        let changed = g.and(fixed, conflict);
        let altered = g.and(fixed, wrong);
        let mut matcher = Matcher::default();
        let mut meter = Meter::new(Config::default().simplify_budget, None);
        assert_eq!(
            matcher.instance(&g, pattern, aligned, &mut meter),
            Some(true)
        );
        assert!(matcher.reuse.is_some());
        // Both lanes share a subgraph. Replacing the second use of a
        // changes its polarity relationship with that shared cone.
        assert_eq!(
            matcher.instance(&g, pattern, altered, &mut meter),
            Some(false)
        );
        assert!(matcher.reuse.is_none());
        assert_eq!(
            matcher.instance(&g, pattern, changed, &mut meter),
            Some(false)
        );
        let mut empty = Meter::new(crate::engine::Budget::ZERO, None);
        assert_eq!(matcher.instance(&g, pattern, aligned, &mut empty), None);
        assert!(matcher.reuse.is_none());
        assert_eq!(
            matcher.instance(&g, pattern, altered, &mut meter),
            Some(false)
        );
    }

    #[test]
    fn protection_from_an_earlier_lane_can_be_reconsidered() {
        let mut g = Aig::new();
        let a = g.input();
        let b = g.input();
        let c = g.input();
        let pattern = g.and(a, b);
        let target = g.and(a, c);
        let mut meter = Meter::new(Config::default().simplify_budget, None);
        let mut matcher = Matcher::default();
        assert_eq!(
            matcher.instance(&g, pattern, pattern, &mut meter),
            Some(true)
        );
        let before = meter.spent.pass_work;
        assert_eq!(
            matcher.instance(&g, pattern, target, &mut meter),
            Some(true)
        );
        assert!(meter.spent.pass_work - before > 3);
    }
}
