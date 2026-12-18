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

fn solver_config() -> solve::Config {
    let quick = solve::Config::quick_default()
        .with_max_nodes(1)
        .with_max_conflicts(1)
        .with_max_propagations(1);
    solve::Config::default()
        .with_prove(limited(4096))
        .with_quick(Some(quick))
        .with_slice(false)
        .with_halves(false)
        .with_probes(0)
        .with_solve_equations(false)
        .with_minimize_cores(false)
}

#[test]
fn product_shortcuts_respect_proof_options() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let powered = vec![
        cx.parse("2*x==2*p", &opts)?,
        cx.parse("2*x==2*q", &opts)?,
        cx.parse("p*p!=q*q", &opts)?,
    ];
    // Fill the sixteen premise slots, leaving the goal separate.
    let mut full = chain(&mut cx, 15, 0)?;
    full.insert(15, cx.parse("m*s==t*r", &opts)?);
    for rows in [powered, full] {
        let (&bad, premises) = rows.split_last().unwrap();
        let mut scope = Assumptions::new();
        for &e in premises {
            scope.assume_true(&mut cx, e)?;
        }
        let goal = cx.not(bad)?;
        let cfg = solver_config();
        let mut solver = Solver::new(cfg.clone());
        assert_eq!(solver.check_assuming(&mut cx, &rows)?, Status::Unsat);
        assert_eq!(solver.tier(), Some(Tier::Simplifier));
        let proof = limited(4096);
        let mut q = Question::valid_under(&mut cx, goal, Some(&scope), &proof)?;
        assert!(matches!(
            q.solve(&mut cx, proof.limits())?,
            Outcome::Proved(None)
        ));
        for mode in [proof.with_certificate(true), proof.with_simplify(false)] {
            let mut q = Question::valid_under(&mut cx, goal, Some(&scope), &mode)?;
            assert!(matches!(
                q.solve(&mut cx, mode.limits())?,
                Outcome::Unknown(_)
            ));
            assert_eq!(q.stats().simplification.spent, Budget::ZERO);
            let mut solver = Solver::new(cfg.clone().with_prove(mode));
            assert!(matches!(
                solver.check_assuming(&mut cx, &rows)?,
                Status::Unknown(_)
            ));
        }
    }
    Ok(())
}

#[test]
fn a_separate_product_goal_restores_public_core_indices() -> Result<(), Error> {
    let cfg = solver_config();
    for links in [17, 16, 15] {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::new(67)?);
        let mut left = vec!["v0".to_owned()];
        let mut right = vec![format!("v{links}")];
        let mut rows = Vec::new();
        // Five negative factors in all three chains.
        for i in 0..links {
            let sign = if i % 3 == 2 { "-" } else { "" };
            rows.push(cx.parse(&format!("a{i}*v{i}=={sign}(b{i}*v{})", i + 1), &opts)?);
            left.push(format!("a{i}"));
            right.push(format!("b{i}"));
        }
        let goal = cx.parse(
            &format!("{}!=-{}", balanced(&left), balanced(&right)),
            &opts,
        )?;
        rows.rotate_left(5);
        if links == 17 {
            // The product mask holds sixteen premises. A seventeenth
            // premise leaves this contradiction outside the strict trial.
            rows.push(goal);
            let result = Solver::new(cfg.clone()).check_assuming(&mut cx, &rows)?;
            assert!(matches!(result, Status::Unknown(_)));
            continue;
        }
        let spare = cx.parse("a0*s==t*u", &opts)?;
        if links == 15 {
            rows.insert(9, spare);
        }
        for (at, split) in [(0, 12), (8, 4), (16, 7)] {
            let mut input = rows.clone();
            input.insert(at, goal);
            let mut solver = Solver::new(cfg.clone());
            let mut expected = Vec::new();
            for (i, &e) in input.iter().enumerate() {
                let item = if i < split {
                    CoreItem::Assertion(solver.assert(&cx, e)?)
                } else {
                    CoreItem::Assumption(i - split)
                };
                if e != spare {
                    expected.push(item);
                }
            }
            assert_eq!(
                solver.check_assuming(&mut cx, &input[split..])?,
                Status::Unsat
            );
            assert_eq!(solver.tier(), Some(Tier::Simplifier));
            let mut core = solver.unsat_core(&mut cx)?.unwrap();
            core.sort();
            expected.sort();
            assert_eq!(core, expected, "links={links}, goal={at}");
        }
    }
    Ok(())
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

// First row, claimed contradiction and a satisfiable neighbor.
// No operand may be divided out, even when it occurs on both sides.
const MIXED: [[&str; 3]; 6] = [
    ["a*y==0", "-(a*t*u)!=0", "-(a*t)!=0"],
    ["-(x*6)==c*y", "-(6*x*d)<u c*t*u", "-(7*x*d)!=c*t*u"],
    ["-(x*c)==c*y", "c*t*u!=-(x*c*d)", "t*u!=-(x*d)"],
    [
        "-(x*x)==(a+1)*y",
        "-(d*x*x)<s (a+1)*t*u",
        "-(d*x*d)!=(a+1)*t*u",
    ],
    ["-(x*(a*b))==c*y", "-(x*(a*b)*d)!=c*t*u", "-(x*a*d)!=c*t*u"],
    [
        "-(x*(a&b))==c*y",
        "-(x*(a&b)*d)!=c*t*u",
        "-(x*(a|b)*d)!=c*t*u",
    ],
];
const SECOND: &str = "d*y==t*u";
const DECOY: &str = "w*g==h*j";

#[test]
fn mixed_links_keep_both_original_rows_and_omit_the_decoy() -> Result<(), Error> {
    let opts = ParseOptions::width(Width::W8);
    let cfg = solve::Config::default()
        .with_prove(limited(4096))
        .with_quick(Some(solve::Config::quick_default().with_max_nodes(1)))
        .with_probes(0)
        .with_halves(false)
        .with_slice(false)
        .with_minimize_cores(false);
    for [first, goal, _] in MIXED {
        let mut cx = Context::new();
        let decoy = cx.parse(DECOY, &opts)?;
        let a = cx.parse(first, &opts)?;
        let es = [cx.parse(goal, &opts)?, cx.parse(SECOND, &opts)?];
        let mut solver = Solver::new(cfg.clone());
        solver.assert(&cx, decoy)?;
        let tag = solver.assert(&cx, a)?;
        assert_eq!(
            solver.check_assuming(&mut cx, &es)?,
            Status::Unsat,
            "{goal}"
        );
        assert_eq!(solver.tier(), Some(Tier::Simplifier));
        let mut core = solver.unsat_core(&mut cx)?.unwrap();
        core.sort();
        let mut wanted = vec![
            CoreItem::Assertion(tag),
            CoreItem::Assumption(0),
            CoreItem::Assumption(1),
        ];
        wanted.sort();
        assert_eq!(core, wanted, "{goal}");
    }
    Ok(())
}

#[test]
fn mixed_links_never_cancel_a_nonunit_or_use_a_missing_row() -> Result<(), Error> {
    let opts = ParseOptions::width(Width::W8);
    for [first, goal, changed] in MIXED {
        for input in [
            [first, SECOND, changed],
            [DECOY, SECOND, goal],
            [first, DECOY, goal],
        ] {
            let mut cx = Context::new();
            let rows = input
                .iter()
                .map(|s| cx.parse(s, &opts))
                .collect::<Result<Vec<_>, _>>()?;
            let mut solver = Solver::new(solve::Config::default().with_probes(0).with_slice(false));
            assert_eq!(
                solver.check_assuming(&mut cx, &rows)?,
                Status::Sat,
                "{input:?}"
            );
            let values = cx.eval(&rows, solver.model().unwrap().as_slice())?;
            assert!(values.iter().all(|v| !v.is_zero()));
        }
    }
    Ok(())
}
