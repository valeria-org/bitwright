//! Extensionality of arrays with array-valued cells in solver sessions.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn answers(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    Ok(out)
}

const BITS: &str = "
(define-sort R () (Array Bool Bool))
(define-sort T () (Array Bool R))
(define-const z R ((as const R) false))
(define-const o R ((as const R) true))
(define-const zeros T ((as const T) z))
(define-const ones T ((as const T) o))";

#[test]
fn a_fully_written_outer_domain_has_no_default_obligation() -> Result<(), Error> {
    let out = answers(&format!(
        "{BITS}
         (declare-const i Bool)
         (assert (= ones (store (store zeros i o) (not i) o)))
         (check-sat)
         (get-value ((= ones (store (store zeros false o) true o))))
         (assert (= ones (store zeros i o)))
         (check-sat)"
    ))?;
    assert_eq!(
        out,
        "sat\n(((= ones (store (store zeros false o) true o)) true))\nunsat\n"
    );
    Ok(())
}

#[test]
fn later_indices_constraints_and_fallback_rows_agree() -> Result<(), Error> {
    let out = answers(
        "(define-sort R () (Array Bool (_ BitVec 8)))
         (define-sort M () (Array (_ BitVec 48) R))
         (declare-const a M)
         (declare-const b M)
         (declare-const i (_ BitVec 48))
         (declare-const j (_ BitVec 48))
         (define-const r R ((as const R) #x6b))
         (assert (= a ((as const M) r)))
         (assert (= b (store a i (store r false #x4a))))
         (assert (distinct i j))
         (check-sat)
         (get-value ((select (select b i) false) (select (select b j) false)))
         (get-value ((select (select b (bvnot i)) true)))
         (push 1)
         (assert (distinct (select b j) r))
         (check-sat)
         (pop 1)
         (assert (distinct (select b i) (select b j)))
         (check-sat)
         (assert (= a b))
         (check-sat)",
    )?;
    assert_eq!(
        out,
        "sat\n(((select (select b i) false) #x4a) ((select (select b j) false) #x6b))\n(((select (select b (bvnot i)) true) #x6b))\nunsat\nsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn all_unequal_pairs_have_a_real_cell_witness() -> Result<(), Error> {
    let out = answers(&format!(
        "{BITS}
         (declare-const a T)
         (declare-const b T)
         (assert (distinct a b))
         (check-sat)
         (get-value ((distinct a b)))
         (push 1)
         (assert (= (select a false) (select b false)))
         (assert (= (select a true) (select b true)))
         (check-sat)
         (pop 1)
         (check-sat)
         (assert (and (= a zeros) (= b ones)))
         (check-sat)
         (get-value ((= a b) (= a zeros) (= b ones)))"
    ))?;
    assert_eq!(
        out,
        "sat\n(((distinct a b) true))\nunsat\nsat\nsat\n(((= a b) false) ((= a zeros) true) ((= b ones) true))\n"
    );
    Ok(())
}

#[test]
fn row_choices_respect_function_congruence_and_queries() -> Result<(), Error> {
    let out = answers(&format!(
        "{BITS}
         (declare-const p Bool)
         (declare-const i Bool)
         (declare-const j Bool)
         (declare-fun f (Bool) T)
         (declare-fun g (T) Bool)
         (assert (= (f i) (ite p zeros ones)))
         (assert (= i j))
         (assert (g (f i)))
         (push 1)
         (assert (not (g (f j))))
         (check-sat)
         (pop 1)
         (assert p)
         (check-sat)
         (get-value ((g zeros) (= (f j) zeros) (select (select (f j) true) true)))
         (get-value ((= (store (f j) true o) (f j))))
         (assert (distinct (select (f j) true) z))
         (check-sat)"
    ))?;
    assert_eq!(
        out,
        "unsat\nsat\n(((g zeros) true) ((= (f j) zeros) true) ((select (select (f j) true) true) false))\n(((= (store (f j) true o) (f j)) false))\nunsat\n"
    );
    Ok(())
}

#[test]
fn float_rows_distinguish_zero_signs_and_merge_nan_encodings() -> Result<(), Error> {
    let out = answers(
        "(define-sort R () (Array Bool Float16))
         (define-sort M () (Array (_ BitVec 2) R))
         (declare-const a M)
         (declare-const b M)
         (define-const n1 R ((as const R) ((_ to_fp 5 11) #x7fff)))
         (define-const n2 R ((as const R) ((_ to_fp 5 11) #xfc01)))
         (assert (= a ((as const M) n1)))
         (assert (= b ((as const M) n2)))
         (check-sat)
         (get-value ((= a b) (fp.isNaN (select (select b #b10) true))))
         (push 1)
         (assert (distinct a b))
         (check-sat)
         (pop 1)
         (assert (= (store a #b00 (store n1 false (_ +zero 5 11)))
                    (store b #b00 (store n2 false (_ -zero 5 11)))))
         (check-sat)",
    )?;
    assert_eq!(
        out,
        "sat\n(((= a b) true) ((fp.isNaN (select (select b #b10) true)) true))\nunsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn malformed_rows_restore_the_previous_scope() -> Result<(), Error> {
    let out = answers(&format!(
        "{BITS}
         (declare-const a T)
         (assert (= a zeros))
         (assert (= a (store a false #b0)))
         (assert (ite false (distinct a (store b true o)) true))
         (assert (= a (ite false zeros z)))
         (check-sat)
         (get-value ((select (select a true) false)))
         (assert (distinct (select a false) z))
         (check-sat)"
    ))?;
    assert_eq!(out.matches("(error").count(), 3, "{out}");
    assert!(
        out.ends_with("sat\n(((select (select a true) false) false))\nunsat\n"),
        "{out}"
    );
    Ok(())
}

#[test]
fn repeated_stores_and_choices_survive_id_reuse() -> Result<(), Error> {
    let repeated = "(assert (= (store a i o) (ite p a (store a i o))))
                    (assert (= (ite p a (store a i o)) (store a i o)))"
        .repeat(12);
    let out = answers(&format!(
        "(define-sort I () (_ BitVec 16))
         (define-sort R () (Array Bool Bool))
         (define-sort T () (Array I R))
         (define-const z R ((as const R) false))
         (define-const o R ((as const R) true))
         (declare-const i I)
         (declare-const p Bool)
         (declare-const a T)
         (declare-fun f (Bool) T)
         (assert (= a ((as const T) z)))
         (assert (distinct (f false) (f true)))
         (push 1)
         {repeated}
         (check-sat-assuming (p))
         (check-sat-assuming ((not p)))
         (get-value ((= (store a i o) (ite p a (store a i o)))))
         (pop 1)
         (declare-const b T)
         (assert (= b a))
         (assert (distinct b (store a i o)))
         (check-sat-assuming (p))
         (get-value ((= (store a i o) (ite p a (store a i o)))))
         (assert (= b (store a i o)))
         (check-sat)"
    ))?;
    assert_eq!(
        out,
        "unsat\nsat\n(((= (store a i o) (ite p a (store a i o))) true))\nsat\n(((= (store a i o) (ite p a (store a i o))) false))\nunsat\n"
    );
    Ok(())
}
