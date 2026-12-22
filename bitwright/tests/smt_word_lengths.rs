//! Exact contradictions and replayed witnesses for string equalities.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

#[test]
fn separators_allow_long_repeated_words() -> Result<(), Error> {
    let source = r#"(set-logic QF_SLIA)
(declare-const a String)
(declare-const b String)
(declare-const c String)
(declare-const d String)
(declare-const e String)
(declare-const f String)
(declare-const g String)
(assert (= (str.++ a "x|" b "|" c "|" d "|" e "|" f "|" g)
           (str.++ b b "x|" c c "|" d d "|" e e "|" f f "|" g g "|" "xxx")))
(check-sat)
(get-value ((str.len a) (str.len b) (str.len c) g))"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    assert_eq!(
        out,
        r#"sat
(((str.len a) 192) ((str.len b) 96) ((str.len c) 48) (g "xxx"))
"#
    );
    Ok(())
}

#[test]
fn dependent_length_equations_obey_scopes() -> Result<(), Error> {
    let source = r#"(set-logic QF_S)
(declare-const a String)
(declare-const b String)
(declare-const c String)
(assert (= (str.++ a a b "xxx") (str.++ c "xxxxxx")))
(assert (= (str.++ b b a "xxx") (str.++ c "xxxxxx")))
(check-sat)
(push 1)
(assert (= (str.++ a a a b b b "xxx") (str.++ c c "xxxxxxxxxx")))
(check-sat)
(pop 1)
(check-sat)"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    assert_eq!(
        out,
        r#"sat
unsat
sat
"#
    );
    Ok(())
}

#[test]
fn a_failed_unary_guess_does_not_refute_a_mixed_word() -> Result<(), Error> {
    let source = r#"(set-logic QF_SLIA)
(declare-const a String)
(declare-const b String)
(assert (= (str.len a) 2))
(assert (= (str.len b) 2))
(assert (= (str.++ a "k" b a "k" b)
           "\u{2ffff}akbc\u{2ffff}akbc"))
(check-sat)
(get-value (a b))"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    assert_eq!(
        out,
        r#"sat
((a "\u{2ffff}a") (b "bc"))
"#
    );
    Ok(())
}

#[test]
fn bounded_conflicts_and_unconstrained_replays() -> Result<(), Error> {
    // All lengths in the first scope lead to conflicting positions.
    // In the second scope the initial replay can fail on the free z.
    let source = r#"(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(assert (<= (str.len x) 2))
(assert (<= (str.len y) 2))
(assert (<= (str.len z) 2))
(push 1)
(assert (= (str.++ "a" y "b" y x) (str.++ z x y x "a" "b" "b" z)))
(check-sat)
(pop 1)
(assert (= (str.len x) 1))
(assert (= (str.len y) 1))
(assert (= (str.++ x "a") (str.++ "a" y)))
(assert (distinct z ""))
(check-sat)"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    assert_eq!(out, "unsat\nsat\n");
    Ok(())
}
