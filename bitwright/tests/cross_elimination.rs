//! Cross-check modular elimination against bit-serial evaluation and original circuit proofs.
#![cfg(feature = "prove")]

mod common;

use bitwright::engine::{Budget, Clock, Deadline};
use bitwright::prove::{self, Config, Outcome, Question, Unknown};
use bitwright::solve::{self, Answers, CoreItem, Solver, Status, Tier};
use bitwright::{Assumptions, BitVec, Context, Error, Expr, ParseOptions, SymbolKey, Width};
use common::Canonical;
use std::cell::Cell;

const CHAIN: [&str; 4] = ["a*x==y*y", "b*x==c*u", "d*u==z*z", "a*c*z*z!=y*y*b*d"];

const SIGNED_CHAIN: [&str; 4] = ["0-a*x==y*y", "b*x==c*u", "d*u==z*z", "a*c*z*z!=0-y*y*b*d"];

// Give the polynomial trial its ordinary allowance, with neither a circuit
// nor an enumeration big enough to decide these examples on a miss.
fn limited() -> Config {
    Config::default()
        .with_simplify_budget(Budget::ZERO.with_pass_work(4096))
        .with_respell(false)
        .with_max_nodes(1)
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_samples(0)
        .with_enumeration_work(0)
        .with_algebra_work(0)
        .with_case_splits(0)
        .with_opaque_checks(false)
        .with_escalation(false)
}

fn config() -> solve::Config {
    let quick = solve::Config::quick_default()
        .with_max_nodes(1)
        .with_max_conflicts(1)
        .with_max_propagations(1);
    solve::Config::default()
        .with_prove(limited())
        .with_quick(Some(quick))
        .with_slice(false)
        .with_probes(0)
        .with_halves(false)
        .with_hensel(false)
        .with_affine_bits(false)
        .with_solve_equations(false)
        .with_minimize_cores(false)
}

fn clauses(cx: &mut Context, width: Width, inputs: &[&str]) -> Result<Vec<Expr>, Error> {
    let opts = ParseOptions::width(width);
    inputs.iter().map(|s| cx.parse(s, &opts)).collect()
}

#[test]
fn three_equations_are_necessary_and_sufficient() -> Result<(), Error> {
    check_three_equations(&CHAIN)?;
    check_three_equations(&SIGNED_CHAIN)
}

fn check_three_equations(inputs: &[&str; 4]) -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(2)?;
    let es = clauses(&mut cx, w, inputs)?;
    let oracle = Canonical::new(&mut cx, &es);
    let mut env =
        ["x", "y", "z", "a", "b", "c", "d", "u"].map(|s| (SymbolKey::from(s), BitVec::zero(w)));
    let mut necessary = [false; 3];
    let mut models = 0;
    for packed in 0..1u64 << 16 {
        for (i, (_, v)) in env.iter_mut().enumerate() {
            *v = BitVec::wrapping_from_u64(w, packed >> (2 * i));
        }
        let values = oracle.eval(&env, &[]);
        let bad = values[3].bit(0);
        let guards = &values[..3];
        if guards.iter().all(|v| v.bit(0)) {
            models += 1;
            assert!(!bad, "{env:?}");
        }
        if bad {
            for (i, found) in necessary.iter_mut().enumerate() {
                *found |= guards.iter().enumerate().all(|(j, v)| i == j || v.bit(0));
            }
        }
    }
    assert!(models > 0);
    assert_eq!(necessary, [true; 3]);
    let goal = cx.not(es[3])?;
    let mut scope = Assumptions::new();
    for &e in &es[..3] {
        scope.assume_true(&mut cx, e)?;
    }
    assert!(matches!(
        prove::valid_under(&mut cx, goal, Some(&scope), &limited())?,
        Outcome::Proved(None)
    ));

    // A certificate request must retain the original implication.
    let cert = Config::default()
        .with_certificate(true)
        .with_samples(0)
        .with_enumeration_work(0);
    let mut q = Question::valid_under(&mut cx, goal, Some(&scope), &cert)?;
    assert!(!q.stats().simplification.ran);
    let Outcome::Proved(Some(proof)) = q.solve(&mut cx, cert.limits())? else {
        panic!("missing circuit proof")
    };
    proof.check().unwrap();
    prove::lrat::check(&proof.clauses, &proof.lrat().unwrap()).unwrap();
    Ok(())
}

#[test]
fn exact_multiples_and_mixed_scopes() -> Result<(), Error> {
    for bits in [8, 31, 64, 127, 256, 512] {
        for inputs in [
            CHAIN,
            SIGNED_CHAIN,
            [
                "(-a)*x==y*y",
                "b*x==c*(-u)",
                "d*u==z*z",
                "a*c*z*z <s y*y*b*d",
            ],
            ["2*x==p*p", "6*x==2*u", "10*u==q*q", "q*q!=15*p*p"],
            [
                "a*x+u==p*p",
                "b*x+v==d*w",
                "e*w+h==q*q",
                "a*d*(q*q-h)!=b*e*(p*p-u)+a*e*v",
            ],
            [
                "(a|1)*x==p*p",
                "(a^q)*x==w*d",
                "w*(e&d)==r*r",
                "(a|1)*d*r*r!=(a^q)*(e&d)*p*p",
            ],
        ] {
            let mut cx = Context::new();
            let es = clauses(&mut cx, Width::new(bits)?, &inputs)?;
            let mut scope = Assumptions::new();
            for split in 0..=3 {
                let mut bad = es[3];
                for &e in &es[split..3] {
                    bad = cx.and(bad, e)?;
                }
                let goal = cx.not(bad)?;
                let cfg = limited();
                let mut q = Question::valid_under(&mut cx, goal, Some(&scope), &cfg)?;
                assert!(
                    matches!(q.solve(&mut cx, cfg.limits())?, Outcome::Proved(None)),
                    "W{bits} split {split} {inputs:?}"
                );
                assert!(q.stats().simplification.decided);
                if split < 3 {
                    scope.assume_true(&mut cx, es[split])?;
                }
            }
        }
    }
    Ok(())
}

#[test]
fn decoys_keep_original_indices_and_replay_after_reordering() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let mut decoys = Vec::new();
    for i in 0..6 {
        decoys.push(cx.parse(&format!("a*w{i}==y*y"), &opts)?);
        decoys.push(cx.parse(&format!("d*k{i}==z*z"), &opts)?);
    }
    for cmp in ["!=", "<u", "<s"] {
        let mut real = clauses(&mut cx, Width::W64, &CHAIN[..3])?;
        real.push(cx.parse(&format!("a*c*z*z {cmp} y*y*b*d"), &opts)?);
        let mut es = decoys.clone();
        es.extend_from_slice(&real);
        for rotation in 0..16 {
            es.rotate_left(1);
            let split = rotation * 3 % 17;
            let mut solver = Solver::new(config());
            let mut expected = Vec::new();
            for (i, &e) in es.iter().enumerate() {
                let item = if i < split {
                    CoreItem::Assertion(solver.assert(&cx, e)?)
                } else {
                    CoreItem::Assumption(i - split)
                };
                if real.contains(&e) {
                    expected.push(item);
                }
            }
            assert_eq!(solver.check_assuming(&mut cx, &es[split..])?, Status::Unsat);
            assert_eq!(solver.tier(), Some(Tier::Simplifier));
            let mut core = solver.unsat_core(&mut cx)?.unwrap();
            core.sort();
            expected.sort();
            assert_eq!(core, expected);
            let subset = es
                .iter()
                .copied()
                .filter(|e| real.contains(e))
                .collect::<Vec<_>>();
            assert_eq!(
                Solver::new(config()).check_assuming(&mut cx, &subset)?,
                Status::Unsat
            );
        }
    }
    Ok(())
}

#[test]
fn long_products_preserve_assertion_and_assumption_indices() -> Result<(), Error> {
    // All nine links are needed. Replacing square endpoints must use two
    // occurrences. The unrelated products touch the same symbol a.
    let mut cx = Context::new();
    let mut es = clauses(
        &mut cx,
        Width::W64,
        &[
            "a*x==y*y",
            "b2*x==c2*u2",
            "b3*u2==c3*u3",
            "b4*u3==c4*u4",
            "b5*u4==c5*u5",
            "b6*u5==c6*u6",
            "b7*u6==c7*u7",
            "b8*u7==c8*u8",
            "b9*u8==z*z",
            "a*c2*c3*c4*c5*c6*c7*c8*z*z!=y*y*b2*b3*b4*b5*b6*b7*b8*b9",
        ],
    )?;
    let mut scope = Assumptions::new();
    for &e in &es[..9] {
        scope.assume_true(&mut cx, e)?;
    }
    let goal = cx.not(es[9])?;
    assert!(matches!(
        prove::valid_under(&mut cx, goal, Some(&scope), &limited())?,
        Outcome::Proved(None)
    ));

    let opts = ParseOptions::width(Width::W64);
    let mut solver = Solver::new(config());
    let mut expected = Vec::new();
    for i in 0..6 {
        let noise = cx.parse(&format!("a*m{i}==p{i}*q{i}"), &opts)?;
        solver.assert(&cx, noise)?;
    }
    es.reverse();
    for &e in &es[..4] {
        expected.push(CoreItem::Assertion(solver.assert(&cx, e)?));
    }
    expected.extend((0..6).map(CoreItem::Assumption));
    assert_eq!(solver.check_assuming(&mut cx, &es[4..])?, Status::Unsat);
    assert_eq!(solver.tier(), Some(Tier::Simplifier));
    let mut actual = solver.unsat_core(&mut cx)?.unwrap();
    actual.sort();
    expected.sort();
    assert_eq!(actual, expected);
    assert_eq!(
        Solver::new(config()).check_assuming(&mut cx, &es)?,
        Status::Unsat
    );
    Ok(())
}

#[test]
fn nonunits_and_weakened_premises_keep_concrete_models() -> Result<(), Error> {
    for inputs in [
        ["-(a*x)==y*y", "b*x==c*u", "d*u==z*z", "a*c*z*z!=y*y*b*d"],
        ["-(a*x)==y*y", "b*x==c*u", "d*u==z*z", "a*c*z*k!=-(y*y*b*d)"],
        ["-a*x==y*y", "h*x==h*u", "d*u==z*z", "a*z*z!=-(d*y*y)"],
        ["2*x==2*p", "4*x==4*u", "2*u==2*q", "p!=q"],
        ["a*x==a*p", "a*x==a*u", "a*u==a*q", "p!=q"],
        ["a*x==y*y", "b*x<=u c*u", "d*u==z*z", "a*c*z*z!=y*y*b*d"],
        ["a*x==y*y", "b*x==c*u", "d*u==z*z", "a*c*z*z!=y*y*b*d+1"],
        [
            "6:4*trunc<4>(x)==6:4*trunc<4>(y)",
            "u*u==v",
            "t==u",
            "2*x!=2*y",
        ],
    ] {
        let mut cx = Context::new();
        let es = clauses(&mut cx, Width::W8, &inputs)?;
        let mut solver = Solver::new(solve::Config::default().with_probes(0));
        assert_eq!(
            solver.check_assuming(&mut cx, &es)?,
            Status::Sat,
            "{inputs:?}"
        );
        let values = Canonical::new(&mut cx, &es).eval(solver.model().unwrap(), &[]);
        assert!(values.iter().all(|v| v.bit(0)));
    }
    Ok(())
}

#[test]
fn interrupted_chain_never_leaves_a_cached_proof() -> Result<(), Error> {
    check_interrupted(&CHAIN)?;
    check_interrupted(&SIGNED_CHAIN)
}

fn check_interrupted(inputs: &[&str]) -> Result<(), Error> {
    struct Ticks(Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            let now = self.0.get();
            self.0.set(now + 1);
            now
        }
    }
    let mut cx = Context::new();
    let es = clauses(&mut cx, Width::W64, inputs)?;
    for cfg in [config(), config().with_quick(None)] {
        for limit in 0..12 {
            let ticks = Ticks(Cell::new(0));
            let mut solver = Solver::new(cfg.clone()).with_answers(Answers::new());
            let result = solver.check_within(
                &mut cx,
                &es,
                Some(Deadline::new(&ticks, limit).with_check_every(1)),
            )?;
            if ticks.0.get() > limit {
                assert_eq!(result, Status::Unknown(Unknown::Deadline));
                assert!(solver.answers().unwrap().is_empty());
                assert_eq!(solver.check_assuming(&mut cx, &es)?, Status::Unsat);
            } else {
                assert_eq!(result, Status::Unsat);
            }
        }
    }
    Ok(())
}
