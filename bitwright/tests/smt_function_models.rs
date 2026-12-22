//! Model stability for functions that use pairwise congruence.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    assert!(!out.contains("(error"), "{out}");
    Ok(out)
}

fn replay(input: &str, queries: &str) -> Result<String, Error> {
    // All fresh applications must evaluate in the first model. A second
    // request for that model must have exactly the same definitions.
    let response = run(&format!(
        "{input}(check-sat)(get-model){queries}(get-model)"
    ))?;
    let body = response.strip_prefix("sat\n(\n").expect("model");
    let (definitions, rest) = body.split_once("\n)\n").expect("definitions");
    let answers = rest
        .strip_suffix(&format!("(\n{definitions}\n)\n"))
        .expect("unchanged model");
    let independent = run(&format!("{definitions}(check-sat){queries}"))?;
    assert_eq!(independent, format!("sat\n{answers}"));
    Ok(answers.into())
}

#[test]
fn fresh_disjoint_tuple_uses_the_printed_function_default() -> Result<(), Error> {
    let input = "(set-logic QF_AUFBV)
        (declare-fun route ((_ BitVec 256) (_ BitVec 257)) (_ BitVec 8))
        (assert (= (route (_ bv0 256) (_ bv0 257)) #x2a))";
    let out = replay(
        input,
        "(get-value ((route (_ bv1 256) (_ bv0 257))))
        (get-value ((route (_ bv0 256) (_ bv0 257))))",
    )?;
    assert!(out.contains("#x00") && out.contains("#x2a"));
    Ok(())
}

#[test]
fn queries_through_arguments_aliases_and_nested_calls_preserve_the_model() -> Result<(), Error> {
    let input = "(set-logic QF_AUFBV)
        (declare-fun f ((_ BitVec 512) (_ BitVec 8)) (_ BitVec 8))
        (declare-fun p ((_ BitVec 512) Bool) Bool)
        (declare-fun unused ((_ BitVec 512) Bool) Bool)
        (declare-const x (_ BitVec 512))
        (declare-const y (_ BitVec 512))
        (assert (= x (_ bv3 512)))
        (assert (= x y))
        (assert (p x false))
        (assert (= (f x #x01) #x02))
        (assert (= (f x #x02) #x03))
        (assert (= (f y #x01) #x02))
        (assert (= (f y #x03) #x00))";
    let out = replay(
        input,
        "(get-value ((f (bvadd x (_ bv0 512)) #x01) (f y (f x #x01))))
        (get-value ((p y false) (p y true) (p y (p y true)) (unused y true)))
        (get-value ((f (bvadd x (_ bv1 512)) #x01) (f y #x03)))",
    )?;
    assert!(out.contains("#x03") && out.contains("(p y false) true"));
    Ok(())
}

#[test]
fn floating_arguments_use_semantic_nan_equality_and_distinguish_zero_signs() -> Result<(), Error> {
    let input = "(declare-fun convert ((_ FloatingPoint 8 24)) (_ BitVec 8))
        (assert (= (convert ((_ to_fp 8 24) #x7fc00000)) #x01))
        (assert (= (convert (_ +zero 8 24)) #x02))
        (assert (= (convert (_ -zero 8 24)) #x03))";
    let out = replay(
        input,
        "(get-value ((convert ((_ to_fp 8 24) #xffc00001))
        (convert ((_ to_fp 8 24) #x00000000)) (convert ((_ to_fp 8 24) #x80000000))
        (convert ((_ to_fp 8 24) #x3f800000))))",
    )?;
    for value in ["#x01", "#x02", "#x03", "#x00"] {
        assert!(out.contains(&format!(" {value})")), "{out}");
    }
    Ok(())
}

#[test]
fn push_pop_discards_only_scoped_interpretation_rows() -> Result<(), Error> {
    let script = "(set-logic QF_AUFBV)
        (declare-fun p ((_ BitVec 512) Bool) Bool)
        (assert (p (_ bv1 512) false))
        (push 1)
        (assert (p (_ bv2 512) true))
        (check-sat)
        (get-value ((p (_ bv2 512) true)))
        (pop 1)
        (check-sat)
        (get-value ((p (_ bv2 512) true) (p (_ bv1 512) false)))";
    assert_eq!(
        run(script)?,
        "sat\n(((p (_ bv2 512) true) true))\nsat\n\
              (((p (_ bv2 512) true) false) ((p (_ bv1 512) false) true))\n"
    );
    Ok(())
}

#[test]
fn literal_columns_keep_every_matching_row_and_check_the_remaining_arguments() -> Result<(), Error>
{
    let mut input = "(set-logic QF_AUFBV)
        (declare-fun f ((_ BitVec 4) (_ BitVec 513)) (_ BitVec 8))
        (declare-const x (_ BitVec 513)) (assert (= x (_ bv1 513)))
        (declare-const y (_ BitVec 513)) (assert (= y (_ bv0 513)))
        (declare-const key (_ BitVec 4)) (assert (= key #x1))"
        .to_owned();
    for i in 0..8 {
        input.push_str(&format!(
            "(assert (= (f (_ bv{} 4) (_ bv{} 513)) (_ bv{} 8)))",
            i / 2,
            i % 2,
            i + 1
        ));
    }
    let out = replay(
        &input,
        "(get-value ((f #x0 x) (f #x0 y) (f #x1 y) (f #x1 x)
                     (f #x2 (_ bv2 513)) (f #x4 x) (f key x) (f #x3 y)))",
    )?;
    for answer in [
        "((f #x0 x) #x02)",
        "((f #x0 y) #x01)",
        "((f #x2 (_ bv2 513)) #x00)",
        "((f #x4 x) #x00)",
        "((f key x) #x04)",
        "((f #x3 y) #x07)",
    ] {
        assert!(out.contains(answer), "{out}");
    }
    Ok(())
}

#[test]
fn a_symbolic_row_must_not_be_dropped_from_a_literal_column() -> Result<(), Error> {
    let mut input = "(set-logic QF_AUFBV)
        (declare-fun f ((_ BitVec 513)) (_ BitVec 8))
        (declare-const k (_ BitVec 513)) (assert (= k (_ bv9 513)))"
        .to_owned();
    for i in 0..12 {
        let arg = if i == 9 {
            "k".into()
        } else {
            format!("(_ bv{i} 513)")
        };
        input.push_str(&format!("(assert (= (f {arg}) (_ bv{} 8)))", i + 1));
    }
    let terms = "(f (_ bv9 513)) (f (_ bv13 513)) ".repeat(4);
    let out = replay(&input, &format!("(get-value ({terms}))"))?;
    assert_eq!(out.matches(" #x0a)").count(), 4);
    assert_eq!(out.matches(" #x00)").count(), 4);
    Ok(())
}

#[test]
fn indexed_function_rows_do_not_outlive_their_scope() -> Result<(), Error> {
    let mut script = "(set-logic QF_AUFBV)".to_owned();
    for base in [0, 16] {
        script.push_str(
            "(push 1)
             (declare-fun page ((_ BitVec 520)) (Array (_ BitVec 4) (_ BitVec 8)))
             (define-fun read ((key (_ BitVec 8))) (_ BitVec 8)
                 (select (page (concat key (_ bv0 512))) #x0))",
        );
        for i in 0..8 {
            script.push_str(&format!(
                "(assert (= (read (_ bv{i} 8)) (_ bv{} 8)))",
                base + i + 1
            ));
        }
        let terms = "(read #x07) (read #x08) ".repeat(4);
        script.push_str(&format!("(check-sat)(get-value ({terms}))(pop 1)"));
    }
    let out = run(&script)?;
    assert_eq!(out.matches("((read #x07) #x08)").count(), 4);
    assert_eq!(out.matches("((read #x07) #x18)").count(), 4);
    assert_eq!(out.matches("((read #x08) #x00)").count(), 8);
    Ok(())
}
