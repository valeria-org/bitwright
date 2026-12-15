//! Admission and budget checks for the modular product proof.
#![cfg(feature = "prove")]

use bitwright::engine::Budget;
use bitwright::prove::{Config, Outcome, Question};
use bitwright::solve::{self, CoreItem, Solver, Status, Tier};
use bitwright::{Assumptions, Context, Error, Expr, ParseOptions, Width};

fn balanced(factors: &[String]) -> String {
    if factors.len() == 1 {
        return factors[0].clone();
    }
    let (a, b) = factors.split_at(factors.len() / 2);
    format!("({}*{})", balanced(a), balanced(b))
}

// The goal uses 2n + k distinct atoms. Each link has a private goal
// factor, so the n-1 intermediate symbols must fit in the table too.
// Optional rows share a, but none owns y or any of the b factors.
fn chain(cx: &mut Context, n: usize, k: usize) -> Result<Vec<Expr>, Error> {
    let opts = ParseOptions::width(Width::W64);
    let mut parse = |s: &str| cx.parse(s, &opts);
    let mut rows = vec![parse("a*u1==y*y")?];
    let mut left = (0..k).map(|i| format!("k{i}")).collect::<Vec<_>>();
    let mut right = left.clone();
    left.push("a".into());
    right.extend(["y".to_string(), "y".to_string()]);
    for i in 2..n {
        rows.push(parse(&format!("b{i}*u{}==c{i}*u{i}", i - 1))?);
        left.push(format!("c{i}"));
        right.push(format!("b{i}"));
    }
    rows.push(parse(&format!("b{n}*u{}==z*z", n - 1))?);
    left.extend(["z".to_string(), "z".to_string()]);
    right.push(format!("b{n}"));
    rows.push(parse(&format!(
        "{}!={}",
        balanced(&left),
        balanced(&right)
    ))?);
    for i in 0..15 - n {
        rows.push(parse(&format!("m{i}*a==t{i}*s{i}"))?);
    }
    Ok(rows)
}

fn limited(work: u64) -> Config {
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

#[test]
fn required_atoms_choose_the_search_at_the_leaf_limit() -> Result<(), Error> {
    // At 23 or 24 atoms the ordinary proof still fits, even though
    // counting all the decoys would overflow. At 25 it cannot fit.
    for (extra, charge) in [(6, 416), (7, 425), (8, 312), (9, 318)] {
        let mut cx = Context::new();
        let rows = chain(&mut cx, 6, extra)?;
        let mut scope = Assumptions::new();
        for (i, &row) in rows.iter().enumerate() {
            if i != 6 {
                scope.assume_true(&mut cx, row)?;
            }
        }
        let goal = cx.not(rows[6])?;
        let cfg = limited(8 * charge);
        let mut q = Question::valid_under(&mut cx, goal, Some(&scope), &cfg)?;
        assert!(matches!(
            q.solve(&mut cx, cfg.limits())?,
            Outcome::Proved(None)
        ));
        assert_eq!(q.stats().simplification.spent.pass_work, charge);
    }
    Ok(())
}

#[test]
fn oversized_required_sets_keep_only_the_chain_in_the_core() -> Result<(), Error> {
    let cfg = solve::Config::default()
        .with_prove(limited(4096))
        .with_probes(0)
        .with_halves(false)
        .with_slice(false)
        .with_minimize_cores(false);
    for n in 6..=8 {
        for k in (26 - 3 * n)..=(15 - n) {
            let mut cx = Context::new();
            let rows = chain(&mut cx, n, k)?;
            let mut solver = Solver::new(cfg.clone());
            let first = CoreItem::Assertion(solver.assert(&cx, rows[0])?);
            assert_eq!(solver.check_assuming(&mut cx, &rows[1..])?, Status::Unsat);
            assert_eq!(solver.tier(), Some(Tier::Simplifier));
            let mut expected = vec![first];
            expected.extend((0..n).map(CoreItem::Assumption));
            let mut core = solver.unsat_core(&mut cx)?.unwrap();
            expected.sort();
            core.sort();
            assert_eq!(core, expected, "links={n}, common factors={k}");
            assert_eq!(
                Solver::new(cfg.clone()).check_assuming(&mut cx, &rows[..=n])?,
                Status::Unsat
            );
        }
    }
    Ok(())
}
