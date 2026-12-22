//! Refute disjunctions of output mismatches one output at a time.
//! Give distinct reads and wide arithmetic operations independent
//! arbitrary words. Shared terms still have a single value. This drops
//! consistency requirements, so only a refutation carries over. Each
//! proof is unconditional and the shared circuit retains learned clauses.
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
    pending: Vec<(L, L)>,
}

impl Matcher {
    fn instance(&mut self, g: &Aig, pattern: L, target: L, meter: &mut Meter<'_>) -> Option<bool> {
        self.stamp = self.stamp.checked_add(1)?;
        self.images.resize(g.len(), (0, 0));
        self.pending.clear();
        self.pending.push((pattern, target));
        let mut work = 0u64;
        let mut valid = true;
        while let Some((p, q)) = self.pending.pop() {
            work += 1;
            if work.is_multiple_of(16_384) {
                meter.deadline_now().ok()?;
            }
            let at = (p >> 1) as usize;
            let t = q ^ (p & 1);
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
        Some(valid)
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
    let cap = cfg.max_nodes.min(500_000);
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
    let mut charged = 0;
    let mut check = |id| -> Option<()> {
        meter.deadline_now().ok()?;
        let n = b.cx.node(id);
        let x = b.blast(n.a).ok()?;
        let y = b.blast(n.b).ok()?;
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
        cnf.extend(&b.g, &roots, &mut solver, false);
        for bit in roots {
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
    let proved = leaves.into_iter().all(|id| check(id).is_some());
    cfg.max_conflicts = cfg.max_conflicts.saturating_sub(solver.conflicts);
    cfg.max_propagations = cfg.max_propagations.saturating_sub(solver.propagations);
    proved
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
}
