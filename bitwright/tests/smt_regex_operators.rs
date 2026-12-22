//! Counted regular languages and leftmost shortest replacement.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn answers(commands: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), commands, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn zero_inverted_and_nullable_powers() -> Result<(), Error> {
    let q = r#"(set-logic QF_S)
        (define-fun a () RegLan (str.to_re "a"))
        (define-fun eps () RegLan (str.to_re ""))
        (assert (= ((_ re.^ 0) re.none) ((_ re.loop 0 0) re.all) eps))
        (assert (= ((_ re.loop 1 0) a) ((_ re.loop 3 2) eps) re.none))
        (assert (= ((_ re.loop 1 2) a) (re.union a (re.++ a a))))
        (assert (= ((_ re.^ 3) (re.opt a)) ((_ re.loop 0 3) a)))
        (assert (str.in_re "aa" ((_ re.^ 4294967295) (re.opt a))))
        (assert (not (str.in_re "aa" ((_ re.^ 4294967295) a))))
        (assert (= "aa" (str.replace_re_all "aa" ((_ re.^ 4294967295) a) "x")))
        (check-sat)"#;
    assert_eq!(answers(q)?, "sat\n");
    Ok(())
}

#[test]
fn shortest_at_the_earliest_start_skipping_empty_matches_only_for_all() -> Result<(), Error> {
    let q = r#"(set-logic QF_S)
        (define-fun ab () RegLan (str.to_re "ab"))
        (define-fun p () RegLan (re.union (str.to_re "aba") ab (str.to_re "b")))
        (assert (= "xab" (str.replace_re "abab" p "x")))
        (assert (= "xx" (str.replace_re_all "abab" p "x")))
        (assert (= "xabab" (str.replace_re "abab" (re.opt p) "x")))
        (assert (= "xx" (str.replace_re_all "abab" (re.opt p) "x")))
        (assert (= "x" (str.replace_re "" re.all "x")))
        (assert (= "" (str.replace_re_all "" re.all "x")))
        (assert (= "baa" (str.replace_re_all "baa" ((_ re.^ 0) p) "x")))
        (assert (= "xbx" (str.replace_re_all "aabaa" ((_ re.loop 2 3) (str.to_re "a")) "x")))
        (assert (= "xxa" (str.replace_re_all "aabaa" ((_ re.loop 2 3) (re.range "a" "z")) "x")))
        (assert (= "aa" (str.replace_re_all "\u{d800}\u{2ffff}" (re.diff re.all (str.to_re "")) "a")))
        (assert (= "z" (str.replace_re_all "abc" (re.++ ab (str.to_re "c")) "z")))
        (check-sat)"#;
    assert_eq!(answers(q)?, "sat\n");
    Ok(())
}

#[test]
fn counted_language_witness_and_readback() -> Result<(), Error> {
    let q = r#"(set-logic QF_SLIA)
        (define-fun l () RegLan ((_ re.loop 2 3) (str.to_re "ab")))
        (declare-const x String)
        (assert (str.in_re x l))
        (push 1)
        (assert (= 5 (str.len x)))
        (check-sat)
        (pop 1)
        (assert (= 4 (str.len x)))
        (check-sat)
        (get-value (x l (str.replace_re_all x ((_ re.^ 2) (str.to_re "ab")) "y")))"#;
    assert_eq!(
        answers(q)?,
        r#"unsat
sat
((x "abab") (l ((_ re.loop 2 3) (str.to_re "ab"))) ((str.replace_re_all x ((_ re.^ 2) (str.to_re "ab")) "y") "y"))
"#
    );
    Ok(())
}

#[test]
fn malformed_indices_arity_and_sorts() -> Result<(), Error> {
    for term in [
        "((_ re.loop 2) re.all)",
        "((_ re.loop 0 1 2) re.none)",
        "((_ re.^ 0 1) re.all)",
        "((_ re.^ #x02) re.all)",
        "((_ re.^ 4294967296) re.all)",
        "((_ re.^ (- 1)) re.all)",
        "((_ re.^ 1) re.all re.none)",
        "((_ re.^ 1) \"a\")",
        "(str.replace_re \"aa\" \"a\" \"b\")",
        "(str.replace_re_all \"aa\" re.all)",
    ] {
        let q = format!("(set-logic QF_S)(assert (= {term} {term}))");
        assert!(answers(&q)?.contains("(error "), "{q}");
    }
    Ok(())
}
