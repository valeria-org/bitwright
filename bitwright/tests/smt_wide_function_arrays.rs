//! Array-typed applications with wide indices, elements and both.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    assert!(!out.contains("(error"), "{out}");
    Ok(out)
}

#[test]
fn equality_constrains_wide_function_arrays_in_both_positions() -> Result<(), Error> {
    for (iw, ew) in [(513, 8), (8, 513), (769, 1024)] {
        let out = run(&format!(
            "(set-logic QF_AUFBV)
            (define-sort M () (Array (_ BitVec {iw}) (_ BitVec {ew})))
            (declare-const a M) (declare-const b M)
            (declare-fun f (M) M)
            (declare-fun p (M) Bool)
            (assert (= a b))
            (push 1)(assert (xor (p a) (p b)))(check-sat)(pop 1)
            (push 1)(assert (distinct (f a) (f b)))(check-sat)(pop 1)
            (push 1)(assert (distinct (select (f a) (_ bv7 {iw}))
                                       (select (f b) (_ bv7 {iw}))))(check-sat)(pop 1)
            (assert (p (f a)))(check-sat)"
        ))?;
        assert_eq!(out, "unsat\nunsat\nunsat\nsat\n");
    }
    Ok(())
}

#[test]
fn implicit_array_witness_and_fresh_reads_share_the_printed_function_model() -> Result<(), Error> {
    let input = "(set-logic QF_AUFBV)
        (define-sort M () (Array (_ BitVec 513) (_ BitVec 769)))
        (declare-fun page ((_ BitVec 8)) M)
        (declare-fun valid (M) Bool)
        (declare-fun unused (M) M)
        (assert (valid (page #x00)))
        (assert (not (valid (page #x01))))
        (assert (= (select (page #x00) (_ bv0 513)) (select (page #x01) (_ bv0 513))))";
    let query = "(get-value ((valid (page #x00)) (valid (page #x01))
        (distinct (page #x00) (page #x01)) (valid (page #x23))
        (select (unused (page #x00)) (_ bv5 513))
        (select (page #x00) (_ bv1 513)) (select (page #x01) (_ bv1 513))))";
    let out = run(&format!("{input}(check-sat)(get-model){query}(get-model)"))?;
    let (model, rest) = out
        .strip_prefix("sat\n(\n")
        .unwrap()
        .split_once("\n)\n")
        .unwrap();
    let answers = rest.strip_suffix(&format!("(\n{model}\n)\n")).unwrap();
    assert!(answers.contains("((distinct (page #x00) (page #x01)) true)"));
    let replayed = run(&format!("{model}(check-sat){query}"))?;
    assert_eq!(replayed, format!("sat\n{answers}"));
    Ok(())
}

#[test]
fn newly_queried_rows_do_not_constrain_a_subsequent_solve() -> Result<(), Error> {
    let out = run("(set-logic QF_AUFBV)
        (declare-fun f (Bool) (Array (_ BitVec 513) Bool))
        (check-sat)
        (get-value ((select (f true) (_ bv5 513))))
        (push 1)(assert (select (f true) (_ bv5 513)))(check-sat)
        (get-value ((select (f true) (_ bv5 513))))
        (pop 1)(check-sat)
        (get-value ((select (f true) (_ bv5 513))))")?;
    let test = |value| format!("sat\n(((select (f true) (_ bv5 513)) {value}))\n");
    assert_eq!(out, test(false) + &test(true) + &test(false));
    Ok(())
}

#[test]
fn symbolic_rows_match_all_previous_array_results() -> Result<(), Error> {
    for bits in [4, 513] {
        let mut input = format!(
            "(set-logic QF_AUFBV)
             (declare-fun page ((_ BitVec 3)) (Array (_ BitVec {bits}) (_ BitVec 3)))
             (declare-const k (_ BitVec 3))"
        );
        for i in 0..6 {
            input.push_str(&format!(
                "(assert (= (select (page (_ bv{i} 3)) (_ bv1 {bits})) (_ bv{i} 3)))"
            ));
        }
        let read = format!("(select (page k) (_ bv1 {bits}))");
        let out = run(&format!(
            "{input}(assert (distinct {read} k))
             (push 1)(assert (bvult k #b110))(check-sat)(pop 1)
             (assert (= k #b110))(assert (= {read} #b011))(check-sat)
             (get-value ({read}))"
        ))?;
        assert_eq!(out, format!("unsat\nsat\n(({read} #b011))\n"));
    }
    Ok(())
}

#[test]
fn function_array_equality_needs_no_injective_inputs() -> Result<(), Error> {
    for bits in [4, 513] {
        let out = run(&format!(
            "(set-logic QF_AUFBV)
             (declare-fun f ((_ BitVec 2)) (Array (_ BitVec {bits}) (_ BitVec 513)))
             (declare-const x (_ BitVec 2))
             (declare-const y (_ BitVec 2))
             (push 1)(assert (distinct x y))(assert (= (f x) (f y)))(check-sat)(pop 1)
             (push 1)(assert (= x y))(assert (not (= (f y) (f x))))(check-sat)(pop 1)
             (push 1)(assert (distinct x y))(assert (distinct (f x) (f y)))(check-sat)(pop 1)"
        ))?;
        assert_eq!(out, "sat\nunsat\nsat\n");
    }
    Ok(())
}

/// The bindings of a `let` are parallel: a parameter is still visible beside a binding that
/// shadows it. Read one after the other, these have no model.
#[test]
fn a_shadowed_parameter_selects_a_wide_application() -> Result<(), Error> {
    let out = run("(set-logic ALL)
        (declare-const b Bool)
        (declare-fun g ((_ BitVec 520)) (_ BitVec 520))
        (define-fun f ((c Bool)) (_ BitVec 520)
            (let ((c false) (x (ite c (_ bv3 520) (g (_ bv3 520))))) x))
        (assert (= (f false) (bvxor (_ bv3 520) (f b))))
        (check-sat) (get-value (b (= (g (_ bv3 520)) (_ bv0 520))))
        (assert (not b)) (check-sat)")?;
    assert_eq!(
        out,
        "sat\n((b true) ((= (g (_ bv3 520)) (_ bv0 520)) true))\nunsat\n"
    );
    Ok(())
}
