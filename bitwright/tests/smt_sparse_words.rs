//! Witnesses with long runs separated by a small number of markers.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

#[test]
fn separated_runs_respect_other_assertions_and_scopes() -> Result<(), Error> {
    // One solution has v0..v3 equal to runs of length 1,4,16,64 and
    // x equal to v3 followed by a marker and then v2. The two sides
    // begin with x and v3, so their nonempty prefixes cannot disagree.
    let source = r#"(set-logic QF_SLIA)
(set-option :produce-models true)
(declare-const x String)
(declare-const v0 String)
(declare-const v1 String)
(declare-const v2 String)
(declare-const v3 String)
(assert (= (str.++ x "b" v1 "b" v2 "b" v3 "b" v0 "b" x)
           (str.++ v3 "b" v2 "b" v0 v0 v0 v0 "b" v1 v1 v1 v1 "b"
                   v2 v2 v2 v2 "b" "a" "b" v3 "b" v2)))
(push 1)
(assert (str.prefixof "c" x))
(assert (str.prefixof "a" v3))
(check-sat)
(pop 1)
(assert (= (str.len x) 81))
(assert (= (str.at x 64) "b"))
(check-sat)
(get-value ((str.len x) (str.at x 64)))"#;
    let mut out = String::new();
    smtlib::run(&mut Context::new(), source, &Config::default(), &mut out)?;
    let (first, rest) = out.split_once('\n').unwrap();
    assert!(matches!(first, "unknown" | "unsat"));
    assert_eq!(
        rest,
        r#"sat
(((str.len x) 81) ((str.at x 64) "b"))
"#
    );
    Ok(())
}
