#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::{Context, Error, smtlib, solve::Config};

fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    let summary = smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    assert_eq!(summary.errors, 0, "{out}");
    assert_eq!(summary.unknown, 0, "{out}");
    Ok(out)
}

#[test]
fn repeated_words_and_arrays_keep_the_requested_order() -> Result<(), Error> {
    let z = format!("#b{}", "0".repeat(513));
    let o = format!("#b{}", "1".repeat(513));
    let out = run("
        (set-logic QF_ABV)
        (define-sort W () (_ BitVec 513))
        (define-sort A () (Array W W))
        (define-fun z () W (_ bv0 513))
        (define-fun o () W (bvnot z))
        (define-fun a () A (store ((as const A) z) z o))
        (check-sat)
        (get-value (z (select a z) true a ((_ extract 3 0) o) (select a o) o false z))
        (get-value (a))
    ")?;
    assert!(
        out.starts_with(&format!("sat\n((z {z}) ((select a z) {o}) (true true) (a ")),
        "{out}"
    );
    assert!(
        out.contains(&format!(
            "(((_ extract 3 0) o) #xf) ((select a o) {z}) (o {o}) (false false) (z {z}))\n((a "
        )),
        "{out}"
    );
    Ok(())
}

#[test]
fn a_new_model_changes_all_shared_answers() -> Result<(), Error> {
    let out = run("
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (define-fun f () (_ BitVec 8) (bvadd x #x01))
        (define-fun g () Bool (= f #x00))
        (check-sat-assuming ((= x #xff)))
        (get-value (g f x g f))
        (check-sat-assuming ((= x #x00)))
        (get-value (g f x g f))
    ")?;
    assert_eq!(
        out,
        "sat\n((g true) (f #x00) (x #xff) (g true) (f #x00))\nsat\n((g false) (f #x01) (x #x00) (g false) (f #x01))\n"
    );
    Ok(())
}
