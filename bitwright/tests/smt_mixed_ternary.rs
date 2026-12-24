#![cfg(feature = "smtlib")]

use bitwright::{BitVec, Context, Error, FnEnv, SymbolKey, Width, smtlib};

const PREFIX: &str = "(set-logic QF_ABV)
    (declare-const p Bool)
    (declare-const q Bool)
    (declare-const a (Array (_ BitVec 2) (_ BitVec 4)))";

#[test]
fn alternating_writes_and_both_choice_arms_can_be_deep() -> Result<(), Error> {
    for (open, close) in [
        ("(store (ite p ", " a) #b00 #x3)"),
        ("(ite p (store ", " #b00 #x3) a)"),
        ("(ite p a (store ", " #b00 #x3))"),
    ] {
        let script = format!(
            "{PREFIX}(define-fun got () (_ BitVec 4) (select {}a{} #b01))(check-sat)",
            open.repeat(2048),
            close.repeat(2048)
        );
        let mut cx = Context::new();
        let input = smtlib::import(&mut cx, &script)?;
        let got = input.definition("got").unwrap();
        // None of the writes touch this cell.
        let env = FnEnv(|_: &SymbolKey, w: Width| Some(BitVec::wrapping_from_u64(w, 11)));
        assert_eq!(cx.eval(&[got], &env)?[0].limbs()[0], 11);

        #[cfg(feature = "prove")]
        {
            let mut out = String::new();
            smtlib::run(
                &mut Context::new(),
                &script,
                &bitwright::solve::Config::default(),
                &mut out,
            )?;
            assert_eq!(out, "sat\n");
        }
    }
    Ok(())
}

#[test]
fn choices_in_both_write_operands_keep_their_order() -> Result<(), Error> {
    let script = format!(
        "{PREFIX}
         (define-fun got () (_ BitVec 4)
          (select (ite p (store a (ite q #b01 #b10) (ite q #x3 #x5))
                         (store a (ite q #b10 #b01) (ite q #x9 #xd)))
                  (ite (= p q) #b01 #b10)))"
    );
    let mut cx = Context::new();
    let input = smtlib::import(&mut cx, &script)?;
    let got = input.definition("got").unwrap();
    for (p, q, val) in [
        (true, true, 3),
        (true, false, 5),
        (false, true, 9),
        (false, false, 13),
    ] {
        let env = FnEnv(|k: &SymbolKey, w: Width| {
            if k == &SymbolKey::from("p") {
                Some(BitVec::from_bool(p))
            } else if k == &SymbolKey::from("q") {
                Some(BitVec::from_bool(q))
            } else {
                Some(BitVec::zero(w))
            }
        });
        assert_eq!(cx.eval(&[got], &env)?[0].limbs()[0], val);
    }
    Ok(())
}

fn reject(term: &str) -> Error {
    let script = format!("{PREFIX}(assert (= a {term}))");
    smtlib::import(&mut Context::new(), &script).expect_err(term)
}

#[test]
fn nested_operators_still_check_arity_and_sorts() {
    for term in [
        "(store (ite p a a) #b00)",
        "(ite p (store a #b00 #x3) a a)",
        "(store (ite p a a a) #b00 #x3)",
        "(ite p a (store a #b00))",
    ] {
        assert!(
            reject(term)
                .to_string()
                .contains("wrong number of operands"),
            "{term}"
        );
    }
    for term in [
        "(store (ite p a a) #b0 #x3)",
        "(store (ite p a a) #b00 #b1)",
        "(ite p (store a #b00 #x3) #x1)",
        "(ite #b1 a (store a #b00 #x3))",
    ] {
        assert!(matches!(reject(term), Error::Syntax(_)), "{term}");
    }
}

#[test]
fn selects_between_writes_and_choices_can_be_deep() -> Result<(), Error> {
    let n = 20_000;
    let script = format!(
        "{PREFIX}(define-fun got () (_ BitVec 4) (select {}a{} #b00))",
        "(store a #b00 (select (ite p ".repeat(n),
        " a) #b00))".repeat(n)
    );
    let mut cx = Context::new();
    let input = smtlib::import(&mut cx, &script)?;
    let got = input.definition("got").unwrap();
    // Every write puts back the value the cell had.
    let env = FnEnv(|_: &SymbolKey, w: Width| Some(BitVec::wrapping_from_u64(w, 11)));
    assert_eq!(cx.eval(&[got], &env)?[0].limbs()[0], 11);
    Ok(())
}
