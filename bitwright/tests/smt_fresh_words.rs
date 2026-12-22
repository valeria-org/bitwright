//! Fresh string witnesses must respect every active assertion.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};
#[test]
fn fresh_letters_avoid_all_literal_characters() -> Result<(), Error> {
    let source = r#"(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(define-fun taken () String "\u{0}\u{1}ab01\u{d800}\u{dfff}\u{2ffff}")
(assert (distinct x y z))
(assert (= (str.len x) 1))
(assert (= (str.len y) 1))
(assert (= (str.len z) 1))
(assert (not (str.contains taken x)))
(assert (not (str.contains taken y)))
(assert (not (str.contains taken z)))
(check-sat)
(push 1)
(assert (not (distinct x y z)))
(check-sat)
(pop 1)
(check-sat)
(get-value ((distinct x y z) (str.contains taken x)))"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    assert_eq!(
        out,
        "sat\nunsat\nsat\n(((distinct x y z) true) ((str.contains taken x) false))\n"
    );
    Ok(())
}

#[test]
fn repeated_fresh_letters_reuse_the_length_bounds() -> Result<(), Error> {
    let source = r#"(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (= (str.len x) 7))
(assert (= (str.len y) 13))
(assert (distinct (str.at x 0) (str.at y 0)))
(assert (not (str.contains x "a")))
(assert (not (str.contains y "a")))
(check-sat)
(get-value ((str.len x) (str.len y)))"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    assert_eq!(out, "sat\n(((str.len x) 7) ((str.len y) 13))\n");
    Ok(())
}
