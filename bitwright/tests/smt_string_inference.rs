//! String consequences at character boundaries and through equal lengths.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn answers(commands: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), commands, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn conversions_only_propagate_unique_preimages() -> Result<(), Error> {
    let out = answers(
        r#"(set-logic QF_SLIA)
(declare-const x String)
(declare-const i Int)
(push 1)
(assert (= (str.to_code x) 196607))
(assert (= (str.from_code i) x))
(check-sat)
(get-value (i (str.len x)))
(push 1)
(assert (distinct x "\u{2ffff}"))
(check-sat)
(pop 2)
(push 1)
(assert (= (str.to_code x) 196608))
(check-sat)
(pop 1)
(push 1)
(assert (= (str.from_code i) "AB"))
(check-sat)
(pop 1)
(push 1)
(assert (= (str.from_int i) "001"))
(check-sat)
(pop 1)
(push 1)
(assert (= (str.from_int i) "250"))
(check-sat)
(get-value (i))
(pop 1)
(assert (= (str.to_code x) (- 1)))
(assert (= (str.from_code i) ""))
(assert (= i 196608))
(push 1)
(assert (= x "ab"))
(check-sat)
(pop 1)
(assert (= (str.len x) 0))
(check-sat)"#,
    )?;
    assert_eq!(
        out,
        "sat\n((i 196607) ((str.len x) 1))\nunsat\nunsat\nunsat\nunsat\nsat\n((i 250))\nsat\nsat\n"
    );
    Ok(())
}

#[test]
fn lengths_propagate_with_repeated_and_unbounded_operands() -> Result<(), Error> {
    let out = answers(
        r#"(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(assert (= (str.len x) 37))
(assert (= y (str.++ x "-" x)))
(assert (= z (str.++ y x)))
(push 1)
(assert (< (str.len z) 112))
(check-sat)
(pop 1)
(push 1)
(assert (>= (str.len z) 113))
(check-sat)
(pop 1)
(check-sat)
(get-value ((str.len z)))
(reset)
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (= (str.len x) 170141183460469231731687303715884105727))
(assert (= y (str.++ x x x)))
(assert (<= (str.len y) 5))
(check-sat)"#,
    )?;
    assert_eq!(out, "unsat\nunsat\nsat\n(((str.len z) 112))\nunsat\n");
    Ok(())
}

#[test]
fn forced_runs_keep_only_compatible_inclusions() -> Result<(), Error> {
    let out = answers(
        r#"(set-logic QF_S)
(declare-const x String)
(declare-const y String)
(assert (= (str.++ x "aa") (str.++ "aa" x)))
(assert (= (str.++ y "b" y y) (str.++ x "b" "aa")))
(push 1)
(assert (str.contains y "b"))
(check-sat)
(pop 1)
(push 1)
(assert (str.prefixof "b" y))
(check-sat)
(pop 1)
(push 1)
(assert (str.suffixof "b" y))
(check-sat)
(pop 1)
(assert (not (str.contains y "b")))
(assert (str.prefixof "" x))
(assert (str.suffixof "a" y))
(check-sat)
(get-value (x y))"#,
    )?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\n((x \"a\") (y \"a\"))\n");
    Ok(())
}

#[test]
fn irrelevant_large_inclusions_leave_the_word_proof_available() -> Result<(), Error> {
    use std::fmt::Write;
    let mut script = format!(
        r#"(set-logic QF_SLIA)
(declare-const x String)
(define-fun blob () String "{}")
(assert (= (str.++ x "aaaaa") (str.++ "bbbbb" x)))"#,
        "c".repeat(800_000)
    );
    for i in 0..15 {
        write!(script,
          "(declare-const y{i} String)(assert (str.contains y{i} blob))(assert (str.prefixof blob y{i}))(assert (str.suffixof blob y{i}))"
        ).unwrap();
    }
    script.push_str("(check-sat)");
    assert_eq!(answers(&script)?, "unsat\n");
    Ok(())
}
