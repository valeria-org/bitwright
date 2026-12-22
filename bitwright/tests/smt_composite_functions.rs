//! Congruence and model replay for native memories and wide words.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn response(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    Ok(out)
}

fn replay(input: &str, queries: &str) -> Result<String, Error> {
    let script = format!("{input}(check-sat)(get-model){queries}(get-model)");
    let out = response(&script)?;
    assert!(!out.contains("(error"), "{out}");
    let body = out.strip_prefix("sat\n(\n").expect("first model");
    let (definitions, rest) = body.split_once("\n)\n").expect("definitions");
    let answers = rest
        .strip_suffix(&format!("(\n{definitions}\n)\n"))
        .expect("unchanged model");
    let replayed = response(&format!("{definitions}(check-sat){queries}"))?;
    assert_eq!(replayed, format!("sat\n{answers}"), "{out}");
    Ok(answers.into())
}

#[test]
fn congruence_uses_extensional_arrays_and_every_limb() -> Result<(), Error> {
    let declarations = "(set-logic QF_AUFBV)
        (define-sort Bank () (Array (_ BitVec 2) (_ BitVec 8)))
        (define-sort Key () (_ BitVec 513))
        (declare-const a Bank) (declare-const b Bank)
        (declare-const i Key) (declare-const j Key)
        (declare-fun f (Bank Key) Bank)
        (declare-fun g (Key) Key)
        (declare-fun p (Bank) Bool)";
    let out = response(&format!(
        "{declarations}
        (assert (= i j))
        (assert (= (select a #b00) (select b #b00)))
        (assert (= (select a #b01) (select b #b01)))
        (assert (= (select a #b10) (select b #b10)))
        (assert (= (select a #b11) (select b #b11)))
        (push 1)(assert (xor (p a) (p b)))(check-sat)(pop 1)
        (push 1)(assert (distinct (g i) (g j)))(check-sat)(pop 1)
        (push 1)(assert (distinct (f a i) (f b j)))(check-sat)(pop 1)
        (push 1)(assert (distinct (select (f a i) #b00)
                                   (select (f b j) #b00)))(check-sat)(pop 1)
        (assert (distinct (g i) (g (bvnot i))))(check-sat)"
    ))?;
    assert_eq!(out, "unsat\nunsat\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn printed_function_models_agree_on_new_arrays_and_words() -> Result<(), Error> {
    let input = "(set-logic QF_AUFBV)
        (define-sort Data () (_ BitVec 769))
        (define-sort Bank () (Array (_ BitVec 4) (_ BitVec 8)))
        (declare-const a Bank)
        (declare-fun page (Data) Bank)
        (declare-fun lookup (Bank Bool) Data)
        (declare-fun ready (Bank) Bool)
        (declare-fun unused (Bank) Data)
        (declare-fun unused_page (Bool) Bank)
        (assert (= a (store ((as const Bank) #x00) #x1 #x07)))
        (assert (= (page (_ bv5 769)) a))
        (assert (= (lookup a false) (_ bv5 769)))
        (assert (ready a))";
    let out = replay(
        input,
        "(get-value ((page (_ bv5 769)) (page (_ bv6 769)) (unused_page false)))
        (get-value ((lookup (store a #x1 #x07) false) (lookup a true)
          (unused a) (ready (store a #x2 #x0f))
          (select (page (lookup a false)) #x1) (ready (page (_ bv5 769)))))",
    )?;
    assert!(out.contains("((select (page (lookup a false)) #x1) #x07)"));
    assert!(out.contains("((ready (page (_ bv5 769))) true)"));
    assert!(out.contains("((ready (store a #x2 #x0f)) false)"));
    Ok(())
}

#[test]
fn applications_can_be_nested_over_mixed_sorts() -> Result<(), Error> {
    let input = "(set-logic QF_AUFBV)
        (declare-fun bits ((_ BitVec 513)) (Array Bool (_ BitVec 1)))
        (declare-fun test ((Array Bool (_ BitVec 1)) (_ BitVec 8)) Bool)
        (assert (= (select (bits (_ bv3 513)) false) #b1))
        (assert (= (select (bits (_ bv3 513)) true) #b0))
        (assert (test (bits (_ bv3 513)) #x05))";
    let out = replay(
        input,
        "(get-value ((select (bits (_ bv3 513)) false)
        (test (store (bits (_ bv3 513)) true #b0) #x05)
        (test (bits (_ bv4 513)) #x05)))",
    )?;
    assert!(out.contains("((test (store (bits (_ bv3 513)) true #b0) #x05) true)"));
    assert!(out.contains("((test (bits (_ bv4 513)) #x05) false)"));
    Ok(())
}

#[test]
fn query_defaults_are_local_and_scopes_restore_rows_and_signatures() -> Result<(), Error> {
    let out = response(
        "(set-logic QF_AUFBV)
        (declare-fun f ((_ BitVec 513)) (Array Bool Bool))
        (check-sat)(get-value ((select (f (_ bv0 513)) false)))
        (push 1)(assert (select (f (_ bv0 513)) false))(check-sat)
        (push 1)(declare-fun g ((Array Bool Bool)) Bool)
        (assert (g (f (_ bv0 513))))(check-sat)
        (pop 1)(declare-fun g ((_ BitVec 513)) Bool)
        (assert (g (_ bv7 513)))(check-sat)(pop 1)
        (check-sat)(get-value ((select (f (_ bv0 513)) false)))
        (assert (select (f (_ bv0 513)) false))(check-sat)
        (check-sat-assuming ((not (select (f (_ bv0 513)) false))))",
    )?;
    let value = "(((select (f (_ bv0 513)) false) false))";
    assert_eq!(
        out,
        format!("sat\n{value}\nsat\nsat\nsat\nsat\n{value}\nsat\nunsat\n")
    );
    Ok(())
}

#[test]
fn tuple_arity_and_nominal_sorts_are_checked_before_application() -> Result<(), Error> {
    for call in [
        "(p a)",
        "(p a (_ bv0 513) false)",
        "(p a (_ bv0 514))",
        "(p a (_ bv0 512))",
        "(p b (_ bv0 513))",
    ] {
        let out = response(&format!(
            "(set-logic QF_AUFBV)
            (declare-const a (Array Bool (_ BitVec 1)))
            (declare-const b (Array (_ BitVec 1) Bool))
            (declare-fun p ((Array Bool (_ BitVec 1)) (_ BitVec 513)) Bool)
            (assert {call})
            (assert (p a (_ bv0 513)))(check-sat)"
        ))?;
        assert_eq!(out.matches("(error").count(), 1, "{call} {out}");
        assert!(out.ends_with("sat\n"));
    }
    Ok(())
}

#[test]
fn repeated_assembly_of_the_same_wide_argument_uses_one_result() -> Result<(), Error> {
    let calls = "(assert (= ((_ extract 7 0) (f (_ bv0 513))) #x01))".repeat(64);
    let input = format!(
        "(set-logic QF_AUFBV)
        (declare-fun f ((_ BitVec 513)) (_ BitVec 513)) {calls}"
    );
    let out = replay(&input, "(get-value (((_ extract 7 0) (f (_ bv0 513)))))")?;
    assert!(out.contains(" #x01)"));
    Ok(())
}

#[test]
fn shared_native_arrays_keep_their_declared_sorts_in_printed_rows() -> Result<(), Error> {
    let call = "(combine ((as const (Array Bool Bool)) true)
                  ((as const (Array (_ BitVec 1) (_ BitVec 1))) #b1)
                  ((as const (Array Bool (_ BitVec 1))) #b1)
                  ((as const (Array (_ BitVec 1) Bool)) true))";
    let out = replay(
        &format!(
            "(set-logic QF_AUFBV)
             (declare-fun combine ((Array Bool Bool) (Array (_ BitVec 1) (_ BitVec 1))
                                   (Array Bool (_ BitVec 1)) (Array (_ BitVec 1) Bool)) Bool)
             (assert {call})"
        ),
        &format!("(get-value ({call}))"),
    )?;
    assert!(out.contains(" true))"));
    Ok(())
}
