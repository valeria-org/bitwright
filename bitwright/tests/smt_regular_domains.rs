//! Complete small regular domains must distinguish individual codes.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

#[test]
fn range_interior_and_scope_changes() -> Result<(), Error> {
    let s = r#"(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.range "\u{d800}" "\u{d803}")))
(assert (distinct x "\u{d800}" "\u{d802}" "\u{d803}"))
(check-sat)
(get-value (x))
(push 1)
(assert (distinct x "\u{d801}"))
(check-sat)
(pop 1)
(check-sat)
(get-value (x))"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    assert_eq!(
        out,
        r#"sat
((x "\u{d801}"))
unsat
sat
((x "\u{d801}"))
"#
    );
    Ok(())
}

#[test]
fn a_complement_does_not_limit_the_alphabet_to_its_operand() -> Result<(), Error> {
    let s = r#"(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.comp (str.to_re "a"))))
(assert (= (str.len x) 1))
(check-sat)
(get-value ((distinct x "a")))"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    assert_eq!(out, "sat\n(((distinct x \"a\") true))\n");
    Ok(())
}
