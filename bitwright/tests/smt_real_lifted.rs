//! Products of real bounds must retain exact sign and strictness.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn check(src: &str, config: &Config) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), src, config, &mut out)?;
    Ok(out)
}

#[test]
fn signs_and_zero_factors_across_scopes() -> Result<(), Error> {
    let src = "(set-logic QF_NRA)
        (declare-const x Real)
        (declare-const y Real)
        (declare-const z Real)
        (declare-const g Bool)
        (define-fun sq () Real (- (+ (* x x) (* y y)) (* 2 x y)))
        (assert (<= z 0))
        (push 1)
        (assert (> (* z sq) 0))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (= z 0))
        (assert (>= (* z sq) 0))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (or (and g (< sq 0)) (and (not g) (>= (* z sq) 0))))
        (check-sat-assuming (g))
        (check-sat-assuming ((not g)))
        (pop 1)
        (push 1)
        (assert (> x 2))
        (assert (> y 3))
        (assert (<= (+ (* x y) 6) (+ (* 2 y) (* 3 x))))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (= x 2))
        (assert (> y 3))
        (assert (<= (+ (* x y) 6) (+ (* 2 y) (* 3 x))))
        (check-sat)
        (pop 1)";
    assert_eq!(
        check(src, &Config::default())?,
        "unsat\nsat\nunsat\nsat\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn incomplete_branches_are_never_refutations() -> Result<(), Error> {
    let src = "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (declare-const p Bool)(declare-const q Bool)
        (assert (or p (> x 2))) (assert (or q (> y 3)))
        (assert (<= (+ (* x y) 6) (+ (* 2 y) (* 3 x))))
        (check-sat)
        (check-sat-assuming ((not p) (not q)))
        (check-sat-assuming (p q))";
    for probes in [0, 1, 4096, 65_536, 1_000_000] {
        let mut cfg = Config::default();
        cfg.probes = probes;
        let out = check(src, &cfg)?;
        let answers: Vec<_> = out.lines().collect();
        assert_eq!(answers.len(), 3);
        for (ans, expected) in answers.into_iter().zip(["sat", "unsat", "sat"]) {
            assert!(
                ans == expected || ans == "unknown",
                "{probes} probes: {out}"
            );
        }
    }
    assert_eq!(check(src, &Config::default())?, "sat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn the_only_rational_face_has_a_non_dyadic_endpoint() -> Result<(), Error> {
    // All three factors x-y-4, 5-3y and 3+2z are nonnegative.
    // The first and last are strictly positive. Only y=5/3 can
    // make their expanded product nonpositive.
    let src = "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (> (- x y) 4))
        (assert (>= 5 (* 3 y)))
        (assert (> (+ 3 (* 2 z)) 0))
        (assert (<= (+ (- 60) (* 15 x) (* (- 9) x y) (* (- 6) x y z) (* 10 x z)
            (* 21 y) (* 9 y y) (* 6 y y z) (* 14 y z) (* (- 40) z)) 0))
        (check-sat)(get-value ((= (* 3 y) 5)))
        (check-sat-assuming ((< (* 3 y) 5)))
        (check-sat)";
    assert_eq!(
        check(src, &Config::default())?,
        "sat\n(((= (* 3 y) 5) true))\nunsat\nsat\n"
    );
    Ok(())
}
