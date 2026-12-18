//! Equal powers follow from a two-row consequence, even over a ring with zero divisors.
#![cfg(feature = "prove")]

mod common;

use bitwright::engine::{Budget, Clock, Deadline};
use bitwright::prove::{Config, Outcome, Question, Unknown};
use bitwright::solve::{self, Answers, CoreItem, Solver, Status, Tier};
use bitwright::{Assumptions, Context, Error, Expr, ParseOptions, Width};
use common::Canonical;
use std::cell::Cell;

const SQUARE: [&str; 3] = ["a*x==p*p", "b*x==q*q", "a*a*q*q*q*q!=b*b*p*p*p*p"];

const DOUBLED: [&str; 3] = ["2*x==2*p", "2*x==2*q", "p*p!=q*q"];

// Force the simplifier to decide. A one-gate circuit cannot prove these products.
fn proof(work: u64) -> Config {
    Config::default()
        .with_strict(true)
        .with_simplify_budget(Budget::ZERO.with_pass_work(work))
        .with_max_nodes(1)
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_samples(0)
        .with_enumeration_work(0)
        .with_algebra_work(0)
        .with_case_splits(0)
        .with_opaque_checks(false)
        .with_respell(false)
        .with_escalation(false)
}

fn limited() -> solve::Config {
    solve::Config::default()
        .with_prove(proof(4096))
        .with_quick(Some(solve::Config::quick_default().with_max_nodes(1)))
        .with_minimize_cores(false)
        .with_slice(false)
        .with_probes(0)
        .with_halves(false)
        .with_hensel(false)
        .with_affine_bits(false)
        .with_solve_equations(false)
}

fn clauses(cx: &mut Context, width: Width, inputs: &[&str]) -> Result<Vec<Expr>, Error> {
    let opts = ParseOptions::width(width);
    inputs.iter().map(|s| cx.parse(s, &opts)).collect()
}

#[test]
fn powered_consequences_keep_the_scale_and_strict_comparisons() -> Result<(), Error> {
    for bits in [7, 64, 129, 512] {
        for inputs in [
            SQUARE,
            DOUBLED,
            ["6*x==6*p", "6*x==6*q", "p*p!=q*q"],
            // An odd power preserves the existing low bits.
            ["3*x==3*p", "3*x==3*q", "p*p*p!=q*q*q"],
            ["6*x==6*p", "6*x==6*q", "2*p*p*p*p*p!=2*q*q*q*q*q"],
            ["4*x==4*p", "4*x==4*q", "p*p*p*p <u q*q*q*q"],
            ["x==p", "12*x==12*q", "6*p*p <u 6*q*q"],
            ["2*x==2*p", "2*x==2*q", "p*p*p*p <s q*q*q*q"],
            ["2*x==2*p", "2*x==2*q", "p*p*p*p*p*p!=q*q*q*q*q*q"],
            ["x==p", "x==q", "p*p*p!=q*q*q"],
            ["2*x==2*p", "2*x==2*q", "2*p*p!=2*q*q"],
            ["2*x==2*p", "2*x==2*q", "(p*p)<<1!=(q*q)<<1"],
            [
                "2*a*x==2*p*p",
                "2*b*x==2*q*q",
                "2*(a*q*q)*(a*q*q) <s 2*(b*p*p)*(b*p*p)",
            ],
            [
                "a*x==p*p",
                "b*x==q*q",
                "(a*q*q)*(a*q*q)*(a*q*q) <u (b*p*p)*(b*p*p)*(b*p*p)",
            ],
            [
                "a*x==p",
                "b*x==q",
                "(a*q*a*q)*(a*q*a*q) != (b*p*b*p)*(b*p*b*p)",
            ],
        ] {
            let mut cx = Context::new();
            let es = clauses(&mut cx, Width::new(bits)?, &inputs)?;
            let mut solver = Solver::new(limited());
            assert_eq!(
                solver.check_assuming(&mut cx, &es)?,
                Status::Unsat,
                "W{bits} {inputs:?}"
            );
            assert_eq!(solver.tier(), Some(Tier::Simplifier));
        }
    }
    Ok(())
}

#[test]
fn equal_parity_gives_an_extra_bit_for_higher_even_powers() -> Result<(), Error> {
    for inputs in [
        ["128*x==128*p", "128*x==128*q", "16*p*p*p*p!=16*q*q*q*q"],
        [
            "128*x==128*p",
            "128*x==128*q",
            "32*p*p*p*p*p*p!=32*q*q*q*q*q*q",
        ],
    ] {
        let mut cx = Context::new();
        let es = clauses(&mut cx, Width::W8, &inputs)?;
        let mut solver = Solver::new(limited());
        assert_eq!(solver.check_assuming(&mut cx, &es)?, Status::Unsat);
        assert_eq!(solver.tier(), Some(Tier::Simplifier));
    }
    Ok(())
}

#[test]
fn powered_core_uses_only_original_positions() -> Result<(), Error> {
    check_core(&SQUARE)?;
    check_core(&DOUBLED)
}

fn check_core(inputs: &[&str]) -> Result<(), Error> {
    let mut cx = Context::new();
    let mut es = clauses(&mut cx, Width::W64, inputs)?;
    let decoy = cx.parse("u*v==t", &ParseOptions::width(Width::W64))?;
    es.push(decoy);
    for split in 0..=es.len() {
        es.rotate_left(1);
        let mut solver = Solver::new(limited());
        let mut expected = Vec::new();
        for (i, &e) in es.iter().enumerate() {
            let item = if i < split {
                CoreItem::Assertion(solver.assert(&cx, e)?)
            } else {
                CoreItem::Assumption(i - split)
            };
            if e != decoy {
                expected.push(item);
            }
        }
        assert_eq!(solver.check_assuming(&mut cx, &es[split..])?, Status::Unsat);
        let mut actual = solver.unsat_core(&mut cx)?.unwrap();
        actual.sort();
        expected.sort();
        assert_eq!(actual, expected);
    }
    Ok(())
}

#[test]
fn invalid_power_inferences_keep_concrete_models() -> Result<(), Error> {
    for inputs in [
        // A square can recover one bit of scale, a cube none.
        // Set x=q=1 and p=65 or p=129 respectively.
        ["4*x==4*p", "4*x==4*q", "p*p!=q*q"],
        ["2*x==2*p", "2*x==2*q", "p*p*p!=q*q*q"],
        // Doubling the target coefficient would give zero.
        ["p*z==u*u", "q*z==v*v", "128*p*p!=128*q*q"],
        // An odd fifth power gets no parity bonus. Use x=q=1, p=3.
        ["128*x==128*p", "128*x==128*q", "64*p*p*p*p*p!=64*q*q*q*q*q"],
        // With only parity fixed, p=1 and q=3 refute a fourth bit of gain.
        ["128*x==128*p", "128*x==128*q", "8*p*p*p*p!=8*q*q*q*q"],
        // With two bits fixed, p=1 and q=5 refute a third bit of gain.
        ["64*x==64*p", "64*x==64*q", "8*p*p*p*p!=8*q*q*q*q"],
        // Dropping the scale fails for a=b=1, x=p=0, q=2.
        ["128*a*x==128*p*p", "128*b*x==128*q*q", SQUARE[2]],
        [
            "trunc<2>(a*x)==trunc<2>(p*p)",
            "trunc<2>(b*x)==trunc<2>(q*q)",
            SQUARE[2],
        ],
        ["a*x==p*x", "b*x==q*x", "a*a*q*q!=b*b*p*p"],
        // Equal squares need not have equal bases. Take p=1, q=-1.
        [SQUARE[0], SQUARE[1], "a*q!=b*p"],
        [
            SQUARE[0],
            SQUARE[1],
            "(a*q*q)*(a*q*q)!=(b*p*p)*(b*p*p)*(b*p*p)",
        ],
        [SQUARE[0], SQUARE[1], "a*a*q*q*q*q!=255*b*b*p*p*p*p"],
    ] {
        let mut cx = Context::new();
        let es = clauses(&mut cx, Width::W8, &inputs)?;
        let mut solver = Solver::new(limited());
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
fn doubled_power_stays_within_the_original_trial_allowance() -> Result<(), Error> {
    let mut cx = Context::new();
    let es = clauses(&mut cx, Width::W64, &DOUBLED)?;
    let mut scope = Assumptions::new();
    for &e in &es[..2] {
        scope.assume_true(&mut cx, e)?;
    }
    let goal = cx.not(es[2])?;
    // The trial can spend one eighth of available pass work. Check both
    // sides of the observed boundary while allowing earlier proofs.
    let mut decided = false;
    for work in [0, 8 * 167 - 1, 8 * 167, 4096] {
        let cfg = proof(work);
        let mut q = Question::valid_under(&mut cx, goal, Some(&scope), &cfg)?;
        let result = q.solve(&mut cx, cfg.limits())?;
        let hit = matches!(result, Outcome::Proved(None));
        assert!(hit || matches!(result, Outcome::Unknown(_)));
        assert!(q.stats().simplification.spent.pass_work <= work);
        assert!(hit || !decided && work < 8 * 167);
        decided = hit;
    }
    Ok(())
}

#[test]
fn interrupted_power_trial_leaves_no_answer() -> Result<(), Error> {
    struct Ticks(Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            let now = self.0.get();
            self.0.set(now + 1);
            now
        }
    }
    let mut cx = Context::new();
    let es = clauses(&mut cx, Width::W64, &SQUARE)?;
    for limit in 0..12 {
        let ticks = Ticks(Cell::new(0));
        let mut solver = Solver::new(limited()).with_answers(Answers::new());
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
    Ok(())
}
