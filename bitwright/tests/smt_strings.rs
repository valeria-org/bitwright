//! String sessions use code points, replayed witnesses and scoped names.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn answers(commands: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), commands, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn string_values_use_smt_code_points_and_reparse() -> Result<(), Error> {
    let q = r#"(set-logic QF_SLIA)
        (declare-const x String)
        (assert (= x "a""\u{0}\ud800\u{2ffff}"))
        (assert (= 5 (str.len x)))
        (assert (= 55296 (str.to_code (str.at x 3))))
        (assert (= "\u{2ffff}" (str.from_code 196607)))
        (assert (= "" (str.from_code 196608)))
        (assert (= "" (str.from_code (- 1))))
        (assert (= (- 1) (str.to_code x)))
        (assert (= (str.substr x 1 4) """\u0000\ud800\u{2ffff}"))
        (check-sat)
        (get-value (x))
        (push 1)
        (assert (str.contains x "\u{5c}"))
        (check-sat)
        (pop 1)
        (check-sat)
        (get-value (x))"#;
    let out = answers(q)?;
    let lines = out.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 5, "{out}");
    assert_eq!((lines[0], lines[2], lines[3]), ("sat", "unsat", "sat"));
    assert_eq!(lines[1], lines[4]);
    let literal = lines[1]
        .strip_prefix("((x ")
        .unwrap()
        .strip_suffix("))")
        .unwrap();
    let replay = format!(
        r#"(set-logic QF_S)
        (assert (distinct {literal} "a""\u0000\ud800\u{{2ffff}}")) (check-sat)"#
    );
    assert_eq!(answers(&replay)?, "unsat\n");
    Ok(())
}

#[test]
fn nested_first_edits_and_an_empty_needle() -> Result<(), Error> {
    let q = r#"(set-logic QF_S)
        (declare-const x String)
        (declare-const y String)
        (assert (= (str.replace "aaaa" "aa" "B") "Baa"))
        (assert (= (str.replace_all "aaaaa" "aa" "B") "BBa"))
        (assert (= (str.replace "aa" "" "B") "Baa"))
        (assert (= (str.replace_all "aa" "" "B") "aa"))
        (check-sat)
        (push 1)
        (assert (distinct (str.replace (str.replace x y x) x y)
                          (ite (str.contains x y) x y)))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (distinct (str.replace (str.replace x "x" "") "y" "")
                          (str.replace (str.replace x "y" "") "x" "")))
        (check-sat)
        (pop 1)
        (assert (= x "aba"))
        (assert (= y "ba"))
        (assert (= "aZ" (str.replace (str.replace x y x) x "Z")))
        (check-sat)"#;
    assert_eq!(answers(q)?, "sat\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn fixed_and_fresh_letters_have_different_roles() -> Result<(), Error> {
    let q = r#"(set-logic QF_SLIA)
        (declare-const x String) (declare-const y String)
        (push 1)
        (assert (distinct (str.replace "@" (str.replace x y "@") x)
                          (str.replace "@" (str.replace y x "@") y)))
        (check-sat)
        (pop 1)
        (assert (= (str.len x) 1)) (assert (= (str.len y) 1))
        (assert (distinct (str.to_code x) (str.to_code y)))
        (check-sat)
        (push 1) (assert (= x y)) (check-sat) (pop 1)
        (check-sat)"#;
    assert_eq!(answers(q)?, "unsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn resetting_assertions_keeps_definitions_and_rebinds_scoped_names() -> Result<(), Error> {
    let q = r#"(set-logic QF_SLIA)
        (declare-const u String)
        (assert (= "bc" (str.++ u "c")))
        (declare-const v String)
        (define-fun join () String (str.++ (str.++ u "c") v))
        (push 1)
        (declare-const t String)
        (assert false)
        (check-sat)
        (reset-assertions)
        (declare-const t Int)
        (assert (= t 3))
        (assert (= u "a"))
        (assert (= v "b"))
        (check-sat)
        (get-value (u v t join))
        (push 1) (assert (distinct join "acb")) (check-sat) (pop 1)
        (reset-assertions)
        (assert (= u "")) (assert (= v "C")) (assert (= t (- 1)))
        (check-sat) (get-value (u v t join))"#;
    assert_eq!(
        answers(q)?,
        r#"unsat
sat
((u "a") (v "b") (t 3) (join "acb"))
unsat
sat
((u "") (v "C") (t (- 1)) (join "cC"))
"#
    );
    Ok(())
}

#[test]
fn selecting_strings_or_datatypes_stays_local_until_reset() -> Result<(), Error> {
    let q = r#"(set-logic QF_S)
        (declare-const s String) (assert (= s "a")) (check-sat)
        (set-logic QF_DT) (get-value (s))
        (reset)
        (set-logic QF_DT)
        (declare-datatype Color ((red) (blue)))
        (declare-const s Color) (assert (= s blue)) (check-sat)
        (set-logic QF_S) (get-value (s))
        (reset) (set-logic QF_SLIA)
        (declare-const s Int) (assert (= s 2))
        (check-sat) (get-value (s))"#;
    let out = answers(q)?;
    let lines = out.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 8, "{out}");
    assert!(
        lines[1].starts_with("(error ") && lines[4].starts_with("(error "),
        "{out}"
    );
    assert_eq!(
        [lines[0], lines[2], lines[3], lines[5], lines[6], lines[7]],
        ["sat", "((s \"a\"))", "sat", "((s blue))", "sat", "((s 2))"]
    );
    Ok(())
}

#[test]
fn search_exhaustion_cannot_prove_an_integer_equation() -> Result<(), Error> {
    let q = r#"(set-logic QF_SLIA)
        (declare-const x String)
        (declare-const i Int)
        (assert (= (str.len x) (+ i 301)))
        (assert (> i 42))
        (check-sat)"#;
    assert!(matches!(answers(q)?.as_str(), "unknown\n" | "sat\n"));
    Ok(())
}

#[test]
fn equality_supports_symbolic_function_arguments_only_when_forced() -> Result<(), Error> {
    let q = r#"(set-logic QF_SLIA)
        (declare-const x String) (declare-const y String) (declare-const z String)
        (assert (or (= x y) (distinct x y)))
        (assert (= y z))
        (push 1)
        (assert (distinct (str.to_code (str.at x 0)) (str.to_code (str.at z 0))))
        (check-sat)
        (check-sat-assuming ((= x y)))
        (pop 1)
        (assert (= (str.substr x 0 1) (str.substr z 0 1)))
        (check-sat-assuming ((distinct (str.len (str.substr x 0 1)) (str.len (str.substr y 0 1)) 3)))
        (check-sat-assuming ((str.contains z x) (not (str.contains y x))))
        (check-sat)"#;
    assert_eq!(answers(q)?, "sat\nunsat\nunsat\nunsat\nsat\n");
    Ok(())
}
