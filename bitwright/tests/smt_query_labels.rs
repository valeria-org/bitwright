//! Inline definitions must keep their meaning as the model changes.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn answers(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn fresh_function_query_binds_the_application() -> Result<(), Error> {
    let out = answers(
        "(set-logic ALL)
         (declare-fun f (Float16) Bool)
         (check-sat)
         (get-value ((! (f (_ NaN 5 11)) :named q)))
         (push 1)
         (assert (f (_ NaN 5 11)))
         (assert (not q))
         (check-sat)
         (pop 1)
         (assert q)
         (check-sat)
         (get-value ((f (_ NaN 5 11)) q))",
    )?;
    assert_eq!(
        out,
        "sat\n(((! (f (_ NaN 5 11)) :named q) false))\nunsat\nsat\n(((f (_ NaN 5 11)) true) (q true))\n"
    );
    Ok(())
}

#[test]
fn labels_have_their_own_scope_and_share_nested_definitions() -> Result<(), Error> {
    let out = answers(
        "(declare-fun f (Bool Bool) Bool)
         (declare-const x Bool)
         (assert (not x))
         (check-sat)
         (get-value ((! (not (! (f x true) :named r)) :named s) (= s (not r))))
         (assert (let ((x true)) r))
         (check-sat)
         (get-value ((f false true) r s))
         (check-sat-assuming (s))
         (check-sat)
         (get-value ((! (let ((x false)) (f x true)) :named closed)))
         (assert (distinct closed r))
         (check-sat)",
    )?;
    assert!(!out.contains("error"), "{out}");
    assert!(out.contains("((= s (not r)) true)"), "{out}");
    assert!(
        out.contains("sat\n(((f false true) true) (r true) (s false))\nunsat\nsat\n"),
        "{out}"
    );
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn failed_queries_and_pop_roll_back_names() -> Result<(), Error> {
    let out = answers(
        "(declare-const x Bool)
         (check-sat)
         (get-value ((! x :named free) missing))
         (get-value ((let ((x true)) (! x :named local))))
         (push 1)
         (check-sat)
         (get-value ((! x :named scoped)))
         (pop 1)
         (declare-const scoped Bool)
         (declare-const free Bool)
         (declare-const local Bool)
         (assert (distinct x scoped))
         (check-sat)",
    )?;
    assert_eq!(out.matches("(error").count(), 2, "{out}");
    assert!(out.contains("a named term must be closed"), "{out}");
    assert!(out.ends_with("sat\n"), "{out}");
    Ok(())
}

#[test]
fn arithmetic_labels_survive_temporary_model_terms() -> Result<(), Error> {
    let out = answers(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (>= x 0))
         (check-sat)
         (get-value ((! (+ x 1) :named next)))
         (assert (= x 40))
         (check-sat)
         (get-value (next))
         (assert (distinct next 41))
         (check-sat)",
    )?;
    assert!(!out.contains("error"), "{out}");
    assert!(out.ends_with("sat\n((next 41))\nunsat\n"), "{out}");
    Ok(())
}

#[test]
fn wide_labels_keep_symbolic_addresses() -> Result<(), Error> {
    let out = answers(
        "(set-logic QF_ABV)
         (declare-const x (_ BitVec 513))
         (declare-const a (Array (_ BitVec 513) Bool))
         (check-sat)
         (get-value ((! (select a x) :named bit)))
         (assert bit)
         (assert (not (select a x)))
         (check-sat)",
    )?;
    assert!(!out.contains("error"), "{out}");
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn rounding_modes_bind_operands_once_and_print_constants() -> Result<(), Error> {
    let out = answers(
        "(set-logic QF_FP)
         (declare-const r RoundingMode)
         (declare-const s RoundingMode)
         (assert (= r RTN))
         (check-sat)
         (get-value (RNE RNA RTP RTN RTZ))
         (get-value ((! r :named alias) (! (ite true alias s) :named mode)))
         (get-value ((fp.add mode (! (_ +zero 5 11) :named p) (_ -zero 5 11))))
         (assert (distinct (fp.add alias p (_ -zero 5 11)) (_ -zero 5 11)))
         (check-sat)",
    )?;
    assert!(!out.contains("error"), "{out}");
    assert!(
        out.contains("((RNE RNE) (RNA RNA) (RTP RTP) (RTN RTN) (RTZ RTZ))"),
        "{out}"
    );
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn rounding_labels_are_symbolic_after_model_queries() -> Result<(), Error> {
    let out = answers(
        "(declare-const r RoundingMode)
         (check-sat)
         (get-value ((! r :named alias)
                     (! ((_ to_fp 5 11) alias 1.00048828125) :named halfway)))
         (assert (= r RTP))
         (check-sat)
         (get-value (alias ((_ fp.to_ubv 8) alias halfway)))
         (assert (= ((_ fp.to_sbv 8) alias halfway) #x01))
         (check-sat)",
    )?;
    assert!(!out.contains("error"), "{out}");
    assert!(out.contains("(alias RTP)"), "{out}");
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn repeated_bodies_introduce_a_closed_label_once() -> Result<(), Error> {
    let out = answers(
        "(declare-const g RoundingMode)
         (define-fun same ((r RoundingMode)) Bool
           (let ((q (! (= g g) :named scoped)))
             (and q (= (! (let ((q RNE)) (= q RNE)) :named inner) (= r r)))))
         (check-sat)
         (get-value (scoped inner (same RTN) (same RTZ)))
         (get-value ((forall ((r RoundingMode))
           (let ((q r)) (= (! (= g g) :named stable) (= r q))))))
         (assert (forall ((r RoundingMode))
           (let ((q r)) (= (! (= g g) :named again) (= r q)))))
         (assert (same RTN))
         (assert (and scoped stable again))
         (assert (not (same RTZ)))
         (check-sat)",
    )?;
    assert!(!out.contains("error"), "{out}");
    assert!(
        out.contains("((scoped true) (inner true) ((same RTN) true) ((same RTZ) true))"),
        "{out}"
    );
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn labels_reject_open_terms_and_preserve_binding_order() -> Result<(), Error> {
    let out = answers(
        "(declare-const r RoundingMode)
         (declare-const q RoundingMode)
         (assert (= r RTN))
         (assert (= q RTZ))
         (check-sat)
         (get-value ((let ((q r)) (! (= q RTN) :named local))))
         (define-fun bad ((q RoundingMode)) Bool (! (= q RTN) :named arg))
         (define-fun bad2 ((x Bool)) Bool
           (let ((q r)) (! (= q RTN) :named capture)))
         (declare-const local Bool)
         (declare-const arg Bool)
         (declare-const capture Bool)
         (assert (not (=> (! true :named antecedent) antecedent)))
         (check-sat)",
    )?;
    assert_eq!(
        out.matches("a named term must be closed").count(),
        3,
        "{out}"
    );
    assert_eq!(out.matches("(error").count(), 3, "{out}");
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn string_labels_retain_definitions_and_discard_failed_queries() -> Result<(), Error> {
    let out = answers(
        r#"(set-logic QF_SLIA)
           (declare-const s String)
           (assert (! (= s "a") :named fixed))
           (check-sat)
           (get-value ((str.++ s "discard")
                       (! (str.++ s "!") :named appended)
                       (! (= (str.len appended) 2) :named two)
                       (str.++ appended "?")))
           (get-value (fixed appended two))
           (get-value ((! (str.len s) :named temporary) undeclared))
           (define-fun temporary () Bool true)
           (reset-assertions)
           (assert (= s "abc"))
           (check-sat)
           (get-value (fixed appended two temporary))
           (assert two)
           (check-sat)"#,
    )?;
    assert_eq!(out.matches("(error").count(), 1, "{out}");
    assert!(
        out.contains(r#"((fixed true) (appended "a!") (two true))"#),
        "{out}"
    );
    assert!(
        out.contains(r#"((fixed false) (appended "abc!") (two false) (temporary true))"#),
        "{out}"
    );
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn datatype_labels_use_the_current_interpretation() -> Result<(), Error> {
    let out = answers(
        "(set-logic QF_UFDT)
         (declare-datatype Color ((red) (green)))
         (declare-const x Color)
         (declare-fun f (Color) Color)
         (assert (= (f x) red))
         (check-sat)
         (get-value ((f (f (f green))) (! (f x) :named paint)
                     (! (= paint red) :named isRed) (f red)))
         (get-value (paint isRed))
         (reset-assertions)
         (assert (= (f x) green))
         (check-sat)
         (get-value (paint isRed))
         (assert isRed)
         (check-sat)",
    )?;
    assert!(!out.contains("error"), "{out}");
    assert!(out.contains("((paint red) (isRed true))"), "{out}");
    assert!(out.contains("((paint green) (isRed false))"), "{out}");
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn query_names_respect_scope_and_do_not_capture_outer_variables() -> Result<(), Error> {
    for logic in ["QF_S", "QF_SLIA", "QF_DT", "QF_UFDT"] {
        let out = answers(&format!(
            "(set-logic {logic})
             (declare-const x Bool)
             (check-sat)
             (get-value ((let ((x true)) (! x :named free))))
             (get-value ((let ((x true)) (! (let ((x false)) x) :named closed))))
             (get-value ((! true :named first) (! false :named first)))
             (declare-const first Bool)
             (declare-const free Bool)
             (push 1)
             (check-sat)
             (get-value ((! (not x) :named inner)))
             (assert (= x inner))
             (check-sat)
             (pop 1)
             (declare-const inner Bool)
             (assert (not closed))
             (check-sat)"
        ))?;
        assert_eq!(out.matches("(error").count(), 2, "{logic} {out}");
        assert!(out.ends_with("unsat\nsat\n"), "{logic} {out}");
    }
    Ok(())
}
