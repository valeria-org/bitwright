//! Marker layouts in equations with unbounded unary context words.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn answers(commands: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), commands, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn unequal_interior_runs_conflict_across_different_contexts() -> Result<(), Error> {
    // All four context words commute with "a". The two b characters
    // are therefore in x and the gap between them cannot change.
    let out = answers(
        r#"(set-logic QF_S)
(declare-const u String)
(declare-const v String)
(declare-const w String)
(declare-const z String)
(declare-const x String)
(assert (= (str.++ u "a") (str.++ "a" u)))
(assert (= (str.++ v "a") (str.++ "a" v)))
(assert (= (str.++ w "a") (str.++ "a" w)))
(assert (= (str.++ z "a") (str.++ "a" z)))
(assert (= (str.++ u x v) (str.++ w "aaabaaabaaaa" z)))
(push 1)
(assert (= (str.++ u x w) (str.++ z "aaabaabaaaa" z)))
(check-sat)
(pop 1)
(assert (= (str.++ u x w) (str.++ z "aaabaaabaaaa" z)))
(check-sat)
(get-value ((str.contains x "baaab")))"#,
    )?;
    assert_eq!(out, "unsat\nsat\n(((str.contains x \"baaab\") true))\n");
    Ok(())
}

#[test]
fn marker_identity_survives_splitting_and_rotation() -> Result<(), Error> {
    // Rotating xy into yx preserves the circular order of its markers.
    // The assumption swaps two of them. The second check rotates all three.
    let out = answers(
        r#"(set-logic QF_SLIA)
(declare-const u String)
(declare-const v String)
(declare-const t String)
(declare-const x String)
(declare-const y String)
(assert (= (str.++ u "a") (str.++ "a" u)))
(assert (= (str.++ v "a") (str.++ "a" v)))
(assert (= (str.++ t "a") (str.++ "a" t)))
(assert (= (str.len t) 200))
(assert (= (str.++ u "b" x y "b" u) (str.++ v "b" t "c" t "\u{d800}" t "\u{2ffff}" "b" v)))
(check-sat-assuming ((= (str.++ v "b" y x "b" u) (str.++ u "b" t "c" t "\u{2ffff}" t "\u{d800}" "b" v))))
(assert (= (str.++ v "b" y x "b" u) (str.++ u "b" t "\u{d800}" t "\u{2ffff}" t "c" "b" v)))
(check-sat)
(get-value ((str.len x) (str.len y) (str.to_code (str.at y 200))))"#,
    )?;
    assert_eq!(
        out,
        "unsat\nsat\n(((str.len x) 201) ((str.len y) 402) ((str.to_code (str.at y 200)) 55296))\n"
    );
    Ok(())
}

#[test]
fn a_failed_replay_or_skipped_layout_is_inconclusive() -> Result<(), Error> {
    for middle in ["baaab", &"ab".repeat(18)] {
        // A valid assignment uses u = "", v = "aaaaaaa" and x equal
        // to v followed by the middle literal. The extra assertion may
        // reject trial assignments with shorter free runs.
        let out = answers(&format!(
            r#"(set-logic QF_S)
(declare-const u String)
(declare-const v String)
(declare-const x String)
(assert (= (str.++ u "a") (str.++ "a" u)))
(assert (= (str.++ v "a") (str.++ "a" v)))
(assert (= (str.++ u x) (str.++ v "{middle}")))
(assert (str.contains x "aaaaaaa"))
(check-sat)"#
        ))?;
        assert!(matches!(out.as_str(), "sat\n" | "unknown\n"));
    }
    Ok(())
}

#[test]
fn restricted_work_preserves_unknown() -> Result<(), Error> {
    let mut cfg = Config::default();
    cfg.prove.max_propagations = 1;
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        r#"(set-logic QF_S)
(declare-const x String)
(declare-const y String)
(assert (= (str.++ x y) "abbc"))
(assert (= (str.++ y x) "abcb"))
(check-sat)"#,
        &cfg,
        &mut out,
    )?;
    assert_eq!(out, "unknown\n");
    Ok(())
}

#[test]
fn unary_contexts_expose_equal_bounded_interiors() -> Result<(), Error> {
    // The guarded interiors contain more markers than there are run
    // slots. A non-rotation fails, then the split after seven works.
    let out = answers(
        r#"(set-logic QF_S)
(declare-const u String)
(declare-const v String)
(declare-const w String)
(declare-const z String)
(declare-const x String)
(declare-const y String)
(assert (= (str.++ u "a") (str.++ "a" u)))
(assert (= (str.++ v "a") (str.++ "a" v)))
(assert (= (str.++ w "a") (str.++ "a" w)))
(assert (= (str.++ z "a") (str.++ "a" z)))
(assert (= (str.++ u "b" x y "b" v) (str.++ w "bbbcccbbcbccbcbcccbbbb" z)))
(push 1)
(assert (= (str.++ v "b" y x "b" w) (str.++ z "bbcbccbbcbccbcbcccbbbb" u)))
(check-sat)
(pop 1)
(assert (= (str.++ v "b" y x "b" w) (str.++ z "bcbccbcbcccbbbbbcccbbb" u)))
(check-sat)
(get-value ((str.len x) (str.len y)))"#,
    )?;
    assert_eq!(out, "unsat\nsat\n(((str.len x) 7) ((str.len y) 13))\n");
    Ok(())
}

#[test]
fn rotations_must_match_the_whole_word_and_both_lengths() -> Result<(), Error> {
    // All four possible cuts are equivalent modulo five. The early
    // occurrences violate the length bound. The last one is allowed.
    let out = answers(
        r#"(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (= (str.++ x y) "abbababbababbababbab"))
(push 1)
(assert (= (str.++ y x) "abbababbababbabababb"))
(check-sat)
(pop 1)
(assert (= (str.++ y x) "bbababbababbababbaba"))
(assert (>= (str.len x) 15))
(push 1)
(assert (<= (str.len x) 15))
(check-sat)
(pop 1)
(check-sat)
(get-value ((str.len x) (str.len y)))"#,
    )?;
    assert_eq!(
        out,
        "unsat\nunsat\nsat\n(((str.len x) 16) ((str.len y) 4))\n"
    );
    Ok(())
}

#[test]
fn endpoint_splits_preserve_unicode_scalars() -> Result<(), Error> {
    let out = answers(
        r#"(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (= (str.++ x y) "\u{2ffff}aa\u0000"))
(assert (= (str.++ y x) "\u{2ffff}aa\u0000"))
(push 1)
(assert (> (str.len y) 0))
(assert (> (str.len x) 0))
(check-sat)
(pop 1)
(assert (> (str.len x) 0))
(check-sat)
(get-value ((str.len x) (str.len y)))"#,
    )?;
    assert_eq!(out, "unsat\nsat\n(((str.len x) 4) ((str.len y) 0))\n");
    Ok(())
}
