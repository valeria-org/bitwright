//! Deductions from forced one-letter runs and aligned word boundaries.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

#[test]
fn comparing_marked_runs_preserves_empty_and_mixed_words() -> Result<(), Error> {
    let source = r#"(set-logic QF_S)
(declare-const x String)
(declare-const y String)
(assert (= (str.++ x "aaa") (str.++ "aaa" x)))
(push 1)
(assert (= (str.++ y "b" y y) (str.++ x "b" "aaa")))
(check-sat)
(pop 1)
(assert (= (str.++ y x) (str.++ x y)))
(assert (= y "b"))
(check-sat)
(get-value (x y))"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    assert_eq!(
        out,
        r#"unsat
sat
((x "") (y "b"))
"#
    );
    Ok(())
}

#[test]
fn a_common_cut_can_expose_a_forced_run() -> Result<(), Error> {
    let source = r#"(set-logic QF_S)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(assert (= (str.++ x y "aaa" y "a" x z "b" z z)
           (str.++ "aaa" y x "a" y x x "b" "aaa")))
(check-sat)"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    assert_eq!(out, "unsat\n");
    Ok(())
}
