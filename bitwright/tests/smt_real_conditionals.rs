//! Consequences of signed real comparisons used in Boolean conditionals.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn an_interval_can_fix_a_signed_conditional_branch() -> Result<(), Error> {
    // All x in this interval satisfy x<3 and (x+2)^4 < 3.
    for branch in [
        "(ite g (= p 130) (= p 2))",
        "(not (ite (not g) (distinct p 2) (distinct p 130)))",
        "(ite (not g) (= p 2) (= p 130))",
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const g Bool)
            (define-fun p () Real (+ 16 (* 32 x) (* 24 x x) (* 8 x x x) (* x x x x)))
            (assert (< (- 1) x (- (/ 3 4))))
            (assert (= g (< x 3)))(assert {branch})(check-sat)"
        ))?;
        assert_eq!(out, "unsat\n", "{branch}");
    }
    Ok(())
}

#[test]
fn an_endpoint_cannot_select_an_open_branch() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const g Bool)
        (assert (<= x 0))(assert (= (* y y) 4))
        (assert (= g (< x 0)))(assert (ite g (= y (- 2)) (= y 2)))
        (push 1)(assert (>= x 0))(check-sat)(get-value ((= y 2) (not g)))
        (pop 1)(assert (< x (- 1)))(check-sat)(get-value ((= y (- 2)) g))")?;
    assert_eq!(out.lines().filter(|&v| v == "sat").count(), 2, "{out}");
    assert_eq!(out.matches(" true)").count(), 4, "{out}");
    Ok(())
}
