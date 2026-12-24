//! Array equality uses floating-point values, including one NaN and two zeros.
#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::solve::{Config, Solver, Status};
use bitwright::{Context, Error, smtlib};

fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    let result = smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    assert_eq!(result.errors, 0, "{out}");
    Ok(out)
}

fn both(script: &str, expected: Status) -> Result<(), Error> {
    let mut cx = Context::new();
    let input = smtlib::import(&mut cx, script)?;
    let mut solver = Solver::new(Config::default());
    for predicate in input.assertions {
        solver.assert(&cx, predicate)?;
    }
    assert_eq!(solver.check(&mut cx)?, expected, "{script}");
    let status = match expected {
        Status::Sat => "sat\n",
        Status::Unsat => "unsat\n",
        _ => unreachable!(),
    };
    assert_eq!(run(&format!("{script}(check-sat)"))?, status);
    Ok(())
}

const PAIR: &str = "
    (define-sort A () (Array Bool (_ FloatingPoint 5 11)))
    (declare-const a A) (declare-const b A)
    (assert (fp.isNaN (select a false)))
    (assert (fp.isNaN (select b false)))
    (assert (= (select a true) (select b true)))";

#[test]
fn different_nan_payloads_are_never_a_witness() -> Result<(), Error> {
    both(&format!("{PAIR} (assert (distinct a b))"), Status::Unsat)?;
    both(&format!("{PAIR} (assert (= a b))"), Status::Sat)?;
    both(
        "(define-sort A () (Array (_ BitVec 2) (_ FloatingPoint 5 11)))
         (assert (distinct ((as const A) ((_ to_fp 5 11) #x7c01))
                           ((as const A) ((_ to_fp 5 11) #xffff))))",
        Status::Unsat,
    )
}

#[test]
fn stored_nan_has_one_identity_in_a_fresh_comparison() -> Result<(), Error> {
    let out = run(&format!(
        "{PAIR}
        (check-sat)
        (get-model)
        (get-value ((= a b) (= a (store a false ((_ to_fp 5 11) #xfc02)))))
        (get-value ((fp.eq (select a false) (select b false))))
        (get-model)"
    ))?;
    let result: Vec<_> = out.lines().filter(|s| s.starts_with("((")).collect();
    assert_eq!(
        result,
        [
            "(((= a b) true) ((= a (store a false ((_ to_fp 5 11) #xfc02))) true))",
            "(((fp.eq (select a false) (select b false)) false))",
        ],
        "{out}"
    );
    let models: Vec<_> = out
        .lines()
        .filter(|line| line.contains("define-fun"))
        .collect();
    assert_eq!(models.len(), 4, "{out}");
    assert_eq!(models[..2], models[2..]);
    Ok(())
}

#[test]
fn signed_zeros_differ_as_data_even_when_fp_eq_holds() -> Result<(), Error> {
    let text = "
        (define-sort A () (Array (_ BitVec 32) (_ FloatingPoint 8 24)))
        (declare-const a A) (declare-const i (_ BitVec 32))
        (assert (= (select a i) (_ -zero 8 24)))
        (define-fun b () A (store a i (_ +zero 8 24)))
        (assert (fp.eq (select a i) (select b i)))";
    both(&format!("{text}(assert (distinct a b))"), Status::Sat)?;
    both(&format!("{text}(assert (= a b))"), Status::Unsat)
}

#[test]
fn congruence_uses_array_value_equality() -> Result<(), Error> {
    let script = format!(
        "{PAIR}
        (declare-fun f (A) (_ BitVec 4))
        (push 1) (assert (distinct (f a) (f b)))
        (check-sat) (pop 1)
        (check-sat)
        (get-value ((= (f a) (f b))))"
    );
    assert_eq!(run(&script)?, "unsat\nsat\n(((= (f a) (f b)) true))\n");
    Ok(())
}

#[test]
fn complete_coverage_can_hide_different_default_values() -> Result<(), Error> {
    let text = "
        (define-sort A () (Array Bool (_ FloatingPoint 5 11)))
        (declare-const flag Bool)
        (define-fun a () A ((as const A) (_ NaN 5 11)))
        (define-fun b () A (store (store ((as const A) (_ +oo 5 11))
             false (_ NaN 5 11)) flag ((_ to_fp 5 11) #x7c04)))
        (assert (= (ite flag a b) (ite flag b a)))";
    both(&format!("{text}(assert flag)"), Status::Sat)?;
    both(&format!("{text}(assert (not flag))"), Status::Unsat)
}

#[test]
fn payload_sort_is_checked_even_at_equal_bit_widths() {
    for v in ["#x0000", "(_ NaN 8 8)", "true"] {
        let s = format!(
            "(declare-const a (Array Bool (_ FloatingPoint 5 11)))
            (assert (= a (store a true {v})))"
        );
        assert!(smtlib::import(&mut Context::new(), &s).is_err());
    }
}

/// Three questions another solver gets wrong. A NaN is one value as an argument too, `fp.min`
/// gives its other operand for a NaN, and stores cannot make two arrays with different
/// defaults equal when a fourth index is left.
#[test]
fn defaults_and_nan_arguments_decide() -> Result<(), Error> {
    const DECLS: &str = "
        (define-sort F () (_ FloatingPoint 3 3)) (define-sort A () (Array (_ BitVec 2) F))
        (declare-const x F) (declare-const y F)
        (declare-const b (_ BitVec 2)) (declare-const c (_ BitVec 2))";
    both(
        &format!(
            "{DECLS} (assert (= (store (store ((as const A) (_ +oo 3 3)) (bvshl b b) x) b y)
                (store ((as const A) ((_ to_fp 3 3) RNE 7)) b x)))"
        ),
        Status::Unsat,
    )?;
    both(
        &format!(
            "{DECLS} (assert (= (store (store ((as const A) (_ NaN 3 3)) b x) c x)
                (store (store ((as const A) ((_ to_fp 3 3) RNE 5)) c (_ +oo 3 3)) (bvnot c) x)))"
        ),
        Status::Unsat,
    )?;
    let g = "(declare-fun g (F) (_ BitVec 2))";
    // Only a NaN tells y from min(y, +oo), and then y / y is the same NaN.
    let moved = "(assert (distinct (g y) (g (fp.min y (_ +oo 3 3)))))";
    assert_eq!(
        run(&format!(
            "{DECLS} {g} {moved} (check-sat) (get-value ((fp.isNaN y)))
             (assert (bvslt (g y) (g (fp.div RTZ y y)))) (check-sat)"
        ))?,
        "sat\n(((fp.isNaN y) true))\nunsat\n"
    );
    Ok(())
}
