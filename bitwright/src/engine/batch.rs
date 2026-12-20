//! One completed request in the context memo. A sharing-dependent
//! simplification is a function of all the inputs, including their order.
//! Neither its cost decision nor the expression is reusable in isolation.

use super::{
    Admission, Budget, Context, End, Inner, Outcome, Reliance, RootOutcome, Run, Sharing, Stats,
};

/// Bound the payload to one page of input/output pairs per context.
#[derive(Clone, Debug)]
pub(super) struct Batch {
    pairs: Box<[(u32, u32)]>,
    completed: [u64; 2],
}

pub(super) fn eligible(inner: &Inner, cx: &Context, ids: &[u32], run: &Run<'_>) -> bool {
    if !(2..=super::PAGE).contains(&ids.len())
        || inner.strategy.sharing != Sharing::Roots
        || run.per_call != Budget::default()
        || run.admission != Admission::default()
        || run.allowance.is_some()
        || run.observer.is_some()
        || run.deadline.is_some()
        || run.hooks.is_some()
        || run.assumptions.is_some()
        || run.mba_rejections.is_some()
        || !inner.host.is_empty()
        || cx.registry().is_some()
        || cx.any_declared()
    {
        return false;
    }
    // A service may learn new answers or have its own charging policy.
    #[cfg(feature = "mba")]
    if inner
        .phases
        .iter()
        .any(|p| matches!(p, super::PhaseImpl::Mba(_)))
    {
        return false;
    }
    true
}

impl Batch {
    pub(super) fn completed(ids: &[u32], roots: &[RootOutcome], stats: &Stats) -> Option<Self> {
        if stats.degraded != 0
            || stats.quarantined != 0
            || stats.cycles_cut != 0
            || stats.rejected != 0
            || stats.rounds_capped != 0
            || stats.reruns_capped != 0
            || roots
                .iter()
                .any(|r| r.end != End::Completed || !r.relies_on.is_none())
        {
            return None;
        }
        Some(Self {
            pairs: ids
                .iter()
                .zip(roots)
                .map(|(&id, r)| (id, r.expr.index()))
                .collect(),
            completed: stats.completed,
        })
    }

    pub(super) fn replay(&self, cx: &Context, ids: &[u32]) -> Option<Outcome> {
        if !self.pairs.iter().map(|p| p.0).eq(ids.iter().copied()) {
            return None;
        }
        Some(Outcome {
            roots: self
                .pairs
                .iter()
                .map(|&(input, output)| RootOutcome {
                    expr: cx.handle(output),
                    changed: input != output,
                    idempotent: false,
                    end: End::Completed,
                    relies_on: Reliance::NONE,
                })
                .collect(),
            stats: Stats {
                completed: self.completed,
                memo_hits: self.completed.iter().sum(),
                ..Stats::default()
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::{Engine, Phase, Strategy};
    use crate::{Error, ParseOptions, Width};

    fn comparisons() -> Engine {
        Engine::builder()
            .strategy(Strategy::new("batch", vec![Phase::Compares]))
            .build()
            .unwrap()
    }

    #[test]
    fn proof_and_reading_policies_distinguish_memo_epochs() {
        let strategy = Strategy::new("policy", vec![Phase::Words, Phase::LinearMba]);
        let epoch = |s| Engine::builder().strategy(s).build().unwrap().inner.id;
        let baseline = epoch(strategy.clone());
        for variant in [
            strategy.clone().with_words_proved(true),
            strategy.clone().with_whole_first(false),
            strategy.clone().with_basis_sums(false),
            strategy.with_kept_steps(0),
        ] {
            assert_ne!(baseline, epoch(variant));
        }
    }

    #[test]
    fn only_a_whole_ordered_request_can_hit() -> Result<(), Error> {
        let mut cx = Context::new();
        let e = comparisons();
        let diff = cx.parse("(x+z)^(y+z)", &ParseOptions::width(Width::W64))?;
        let count = cx.ctz(diff)?;
        let roots = [count, diff, count];
        let initial = e.run(&mut cx, &roots, Run::default())?;
        assert_eq!(initial.roots[0].expr, count);
        assert!(cx.memo.batch.is_some());
        let hit = e.run(&mut cx, &roots, Run::default())?;
        assert_eq!(hit.roots, initial.roots);
        assert_eq!(hit.stats.completed, [2, 0]);
        assert_eq!(hit.stats.memo_hits, 2);
        assert_eq!(hit.stats.pass_work, 0);
        assert_eq!(hit.stats.node_visits, 0);

        let swapped = e.run(&mut cx, &[diff, count, count], Run::default())?;
        assert_eq!(swapped.roots[0].expr, diff);
        assert!(swapped.stats.pass_work > 0);
        assert_ne!(e.simplify(&mut cx, count)?.expr, count);
        assert!(cx.memo.batch.is_none());
        assert_eq!(e.run(&mut cx, &roots, Run::default())?.roots, initial.roots);
        cx.forget_results();
        assert!(cx.memo.batch.is_none());
        Ok(())
    }

    #[test]
    fn limits_and_engine_changes_cannot_replay_a_previous_batch() -> Result<(), Error> {
        let mut cx = Context::new();
        let e = comparisons();
        let opts = ParseOptions::width(Width::W64);
        let count = cx.parse("ctz((x+z)^(y+z))", &opts)?;
        let roots = [count, cx.parse("ctz((a+b)^(c+b))", &opts)?];
        let checkpoint = cx.checkpoint();
        let first = e.run(&mut cx, &roots, Run::default())?;
        assert!(first.roots.iter().all(|r| r.changed));
        assert!(cx.memo.batch.is_some());
        let restricted =
            Run::default().with_admission(Admission::default().with_max_root_height(1));
        let declined = e.run(&mut cx, &roots, restricted)?;
        assert_eq!(declined.stats.declined, 2);
        assert!(cx.memo.batch.is_none());
        e.run(&mut cx, &roots, Run::default())?;
        cx.rollback(checkpoint)?;
        assert!(cx.memo.batch.is_none());
        let stopped = e.run(&mut cx, &roots, Run::default().with_per_call(Budget::ZERO))?;
        assert!(
            stopped
                .roots
                .iter()
                .all(|r| matches!(r.end, End::BudgetTerminated(_)))
        );
        assert!(cx.memo.batch.is_none());
        e.run(&mut cx, &roots, Run::default())?;
        let other = Engine::builder()
            .strategy(Strategy::new("local", vec![Phase::FactFold]))
            .build()
            .unwrap();
        let plain = other.run(&mut cx, &roots, Run::default())?;
        assert!(plain.roots.iter().all(|r| !r.changed));
        assert!(cx.memo.batch.is_none());
        Ok(())
    }
}
