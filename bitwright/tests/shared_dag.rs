//! Shared-output costs depend on the other live roots, including their aliases.
mod common;

use bitwright::engine::{
    Allowance, Budget, By, Clock, Deadline, End, Engine, Exhausted, Hooks, Outcome, Phase, Run,
    Scratch, Strategy,
};
use bitwright::{BitVec, Context, Error, Expr, ParseOptions, SymbolKey, Width};
use common::Canonical;

fn engine() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new(
            "shared",
            vec![Phase::Linear, Phase::Compares],
        ))
        .build()
        .unwrap()
}

// Use the independent bit-serial evaluator, even on partial results. Exhaust
// three-bit inputs and sample wraparound and sign boundaries at 64 bits.
fn check(cx: &mut Context, roots: &[Expr], out: &Outcome, w: Width) -> Result<(), Error> {
    assert_eq!(roots.len(), out.roots.len());
    let mut both = roots.to_vec();
    for (&before, r) in roots.iter().zip(&out.roots) {
        assert!(r.relies_on.is_none());
        assert_eq!(r.changed, before != r.expr);
        both.push(r.expr);
    }
    let dag = Canonical::new(cx, &both);
    let samples = if w == Width::W64 {
        [0, 1, 2, 3, 1 << 63, (1 << 63) - 1, u64::MAX - 2, u64::MAX]
    } else {
        assert_eq!(w.bits(), 3);
        [0, 1, 2, 3, 4, 5, 6, 7]
    };
    for x in samples {
        for y in samples {
            for z in samples {
                let env = [
                    (SymbolKey::from("x"), BitVec::from_u64(w, x)?),
                    (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
                    (SymbolKey::from("z"), BitVec::from_u64(w, z)?),
                ];
                let values = dag.eval(&env, &[]);
                let (input, output) = values.split_at(roots.len());
                assert_eq!(input, output, "x={x}, y={y}, z={z}");
            }
        }
    }
    Ok(())
}

#[test]
fn the_last_reader_controls_a_warm_rewrite() -> Result<(), Error> {
    let e = engine();
    let mut scratch = Scratch::new();
    let registry = common::registry();
    let mix = registry.id(common::ExtKind::Mix.name()).unwrap();
    let mut cx = common::ext_context(&registry);
    let w = Width::new(3)?;
    let opts = ParseOptions::width(w);
    let diff = cx.parse("(x+z)^(y+z)", &opts)?;
    let count = cx.ctz(diff)?;
    let solo = cx.parse("ctz(x^y)", &opts)?;
    let twice = cx.concat(diff, diff)?;
    let reader = cx.ext_output(mix, 0, &[diff])?;
    let a = cx.parse("x&z", &opts)?;
    let b = cx.parse("y&z", &opts)?;
    let c = cx.parse("x|z", &opts)?;
    assert_eq!(e.simplify(&mut cx, count)?.expr, solo);

    // One retained node can have two edges, its own output slot, and a
    // separate opaque consumer. Releasing just one must not free that node.
    for owners in [
        &[diff, twice, reader][..],
        &[twice],
        &[reader],
        &[],
        &[diff],
    ] {
        let mut roots = vec![a, count, b, count, c];
        roots.extend_from_slice(owners);
        for _ in 0..2 {
            roots.reverse();
            let out = e.run_with_scratch(&mut cx, &roots, Run::default(), &mut scratch)?;
            assert!(out.roots.iter().all(|r| r.end == End::Completed));
            check(&mut cx, &roots, &out, w)?;
            let expected = if owners.is_empty() { solo } else { count };
            for (&root, r) in roots.iter().zip(&out.roots) {
                if root == count {
                    assert_eq!(r.expr, expected);
                }
            }
        }
    }
    Ok(())
}

struct Still;
impl Clock for Still {
    fn now_ticks(&self) -> u64 {
        0
    }
}

#[test]
fn shared_work_matches_the_full_walk_even_on_a_partial_retry() -> Result<(), Error> {
    let e = engine();
    let mut scratch = Scratch::new();
    let mut initial = Context::new();
    let w = Width::new(3)?;
    let opts = ParseOptions::width(w);
    let a = initial.parse("ctz((-x)^(-y))", &opts)?;
    let b = initial.parse("ctz((~x)^(~y))", &opts)?;
    let diff = initial.parse("(x+z)^(y+z)", &opts)?;
    let count = initial.ctz(diff)?;
    let twice = initial.concat(diff, diff)?;
    let pred = initial.parse("popcnt(x^z)==popcnt(x|z)", &opts)?;
    let packed = initial.parse("concat(popcnt(x^z),popcnt(x|z))", &opts)?;
    // a and b converge to one expression. Both the old and new duplicate
    // outputs must leave exactly one set of outgoing edges in the graph.
    let roots = [a, b, count, twice, pred, diff, packed, a];
    let deadline = Deadline::new(&Still, 1).with_check_every(1);
    let mut fresh = initial.fork();
    let full = e.run(&mut fresh, &roots, Run::default().with_deadline(deadline))?;
    assert!(full.roots.iter().all(|r| r.end == End::Completed));
    assert!(full.roots[0].changed);
    assert_eq!(full.roots[0].expr, full.roots[1].expr);
    assert_eq!(full.roots[4].expr, pred);

    let work = full.stats.pass_work;
    assert!(work > 1);
    let mut partial = false;
    for limit in [1, work / 2, work - 1, work, work + 1] {
        let mut cx = initial.fork();
        let mut reference = initial.fork();
        let budget = Budget::UNLIMITED.with_pass_work(limit);
        let mut allowance = Allowance::new(budget);
        let run = Run::default()
            .with_per_call(Budget::UNLIMITED)
            .with_allowance(&mut allowance);
        let out = e.run_with_scratch(&mut cx, &roots, run, &mut scratch)?;
        // A live deadline requires individual work charges and forces the
        // full sibling traversal. A stationary clock keeps it from expiring.
        let run = Run::default().with_per_call(budget).with_deadline(deadline);
        let slow = e.run(&mut reference, &roots, run)?;
        assert_eq!(out.stats, slow.stats, "limit={limit}");
        assert_eq!(allowance.spent().pass_work, out.stats.pass_work);
        assert_eq!(allowance.remaining().pass_work, limit - out.stats.pass_work);
        for (r, s) in out.roots.iter().zip(&slow.roots) {
            assert_eq!(r.end, s.end);
            assert_eq!(
                cx.display(r.expr).to_string(),
                reference.display(s.expr).to_string()
            );
        }
        check(&mut cx, &roots, &out, w)?;
        let stopped = out
            .roots
            .iter()
            .any(|r| r.end == End::BudgetTerminated(Exhausted::PassWork));
        partial |= stopped && out.roots.iter().any(|r| r.end == End::Completed);
        if limit >= work {
            assert!(!stopped);
        }

        let retry = e.run_with_scratch(&mut cx, &roots, Run::default(), &mut scratch)?;
        for (r, expected) in retry.roots.iter().zip(&full.roots) {
            assert_eq!(r.end, End::Completed);
            assert_eq!(
                cx.display(r.expr).to_string(),
                fresh.display(expected.expr).to_string()
            );
        }
        check(&mut cx, &roots, &retry, w)?;
    }
    assert!(partial);
    Ok(())
}

struct Veto;
impl Hooks for Veto {
    fn admit(&self, _: &Context, _: Expr, _: Expr, by: By<'_>) -> bool {
        by.name() != "compares"
    }
    fn revision(&self) -> u64 {
        1
    }
}

#[test]
fn shared_quadratic_refusals_do_not_cross_hook_or_retention_changes() -> Result<(), Error> {
    let e = engine();
    let mut scratch = Scratch::new();
    let mut cx = Context::new();
    let w = Width::new(3)?;
    let opts = ParseOptions::width(w);
    let p = cx.parse("x*x-x!=y*y-y", &opts)?;
    let pack = cx.parse("concat(x*x-x,y*y-y)", &opts)?;
    let a = cx.parse("x&z", &opts)?;
    let b = cx.parse("y&z", &opts)?;
    let c = cx.parse("x|z", &opts)?;
    let solo = e.simplify(&mut cx, p)?.expr;
    assert_ne!(solo, p);
    for (held, veto) in [(true, false), (false, true), (true, true), (false, false)] {
        let roots = [p, a, if held { pack } else { c }, b, p];
        let mut run = Run::default();
        if veto {
            run = run.with_hooks(&Veto);
        }
        let out = e.run_with_scratch(&mut cx, &roots, run, &mut scratch)?;
        assert!(out.roots.iter().all(|r| r.end == End::Completed));
        if veto && !held {
            assert!(out.stats.hook_vetoes > 0);
        }
        assert_eq!(out.roots[0], out.roots[4]);
        assert_eq!(out.roots[0].expr, if held || veto { p } else { solo });
        check(&mut cx, &roots, &out, w)?;
    }
    Ok(())
}

#[test]
fn a_factored_operand_is_shared_by_its_expanded_aliases() -> Result<(), Error> {
    let e = engine();
    let mut scratch = Scratch::new();
    let mut cx = Context::new();
    let w = Width::new(3)?;
    let opts = ParseOptions::width(w);
    let expanded = cx.parse("z*x*x+(z|1)*x", &opts)?;
    let other = cx.parse("x*x*z+(z|1)*x", &opts)?;
    let factored = cx.parse("x*(z*x+(z|1))", &opts)?;
    let p = cx.parse("x*(z*x+(z|1))==y*(z*y+(z|1))", &opts)?;
    let a = cx.parse("x&z", &opts)?;
    let b = cx.parse("y&z", &opts)?;
    assert_ne!(expanded, other);
    for operand in [expanded, other] {
        assert_eq!(e.simplify(&mut cx, operand)?.expr, factored);
    }
    let solo = e.simplify(&mut cx, p)?.expr;
    assert_ne!(solo, p);
    // An output that is only known to be equivalent still owns the
    // factored operand, even when the comparison is visited first.
    for roots in [
        vec![p, expanded, a, other, b],
        vec![other, a, p, b],
        vec![p, a, b, expanded],
    ] {
        let out = e.run_with_scratch(&mut cx, &roots, Run::default(), &mut scratch)?;
        assert!(out.roots.iter().all(|r| r.end == End::Completed));
        check(&mut cx, &roots, &out, w)?;
        let mut after = out.roots.iter().map(|r| r.expr).collect::<Vec<_>>();
        let slot = roots.iter().position(|&r| r == p).unwrap();
        assert_eq!(after[slot], p);
        let shared = cx.post_order(&after)?.len();
        after[slot] = solo;
        assert!(cx.post_order(&after)?.len() > shared);
        assert_eq!(e.simplify(&mut cx, p)?.expr, solo);
    }
    Ok(())
}

#[test]
fn an_unrelated_shared_count_must_not_freeze_a_new_linear_alias() -> Result<(), Error> {
    for e in [engine(), Engine::standard()] {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W64);
        let p = cx.parse("x*(x+3)==y*(y+3)", &opts)?;
        let expanded = cx.parse("x*x+3*x", &opts)?;
        let factored = cx.parse("x*(x+3)", &opts)?;
        let diff = cx.parse("(x+z)^(y+z)", &opts)?;
        let count = cx.ctz(diff)?;
        let roots = [p, expanded, count, diff];
        let shared = cx.post_order(&[p, factored, count, diff])?.len();

        // The comparison may run before Linear discovers that expanded
        // factors to its left operand. A sharing refusal on count must not
        // make that first decision permanent for the whole batch.
        let mut previous = usize::MAX;
        for i in 0..3 {
            let out = e.run(&mut cx, &roots, Run::default())?;
            assert!(out.roots.iter().all(|r| r.end == End::Completed));
            check(&mut cx, &roots, &out, Width::W64)?;
            let answers = out.roots.iter().map(|r| r.expr).collect::<Vec<_>>();
            let size = cx.post_order(&answers)?.len();
            if i != 0 {
                assert!(
                    size <= previous && size <= shared,
                    "repeat {i} kept {size} nodes, shared form takes {shared}"
                );
            }
            previous = size;
        }
    }
    Ok(())
}

#[test]
fn requiring_a_word_proof_cannot_replay_an_unchecked_batch() -> Result<(), Error> {
    let build = |strict| {
        Engine::builder()
            .strategy(
                Strategy::new("carry", vec![Phase::Words, Phase::Compares])
                    .with_words_proved(strict),
            )
            .build()
            .unwrap()
    };
    let mut cx = Context::new();
    let w = Width::new(3)?;
    let opts = ParseOptions::width(w);
    // The upper two sum bits reconstructed with a carry from bit zero.
    let high = cx.parse(
        "trunc<2>((x >>u 1) + (y >>u 1) + zext<3>(((x+y)&1) <u (x&1)))",
        &opts,
    )?;
    let diff = cx.parse("(x+z)^(y+z)", &opts)?;
    let roots = [high, cx.ctz(diff)?, diff];
    let loose = build(false).run(&mut cx, &roots, Run::default())?;
    assert!(loose.stats.passes["words"].changed > 0);
    check(&mut cx, &roots, &loose, w)?;

    let strict = build(true).run(&mut cx, &roots, Run::default())?;
    assert!(strict.roots.iter().all(|r| r.end == End::Completed));
    let words = strict
        .stats
        .passes
        .get("words")
        .expect("Words must run under the new policy");
    assert!(words.calls > 0);
    assert_eq!(words.changed > 0, cfg!(feature = "prove"));
    check(&mut cx, &roots, &strict, w)?;
    Ok(())
}
