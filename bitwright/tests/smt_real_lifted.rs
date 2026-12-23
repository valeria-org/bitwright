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

#[test]
fn signed_projection_requires_a_nonnegative_multiplier() -> Result<(), Error> {
    // Multiplying the first inequality by x cancels y*z. The claim is
    // impossible on the unit interval. The endpoint and both excluded
    // sides have witnesses when strictness or a premise changes.
    let src = "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (define-const m Real (- 1 x))
        (assert (>= (- 1 (* y y) (* 2 y z m)) 0))
        (define-const delta Real (- (+ (* x x y y) (* 2 x m y (+ 1 z))) 1))
        (push 1)
        (assert (<= 0 x 1))
        (assert (> delta 0))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (<= 0 x 1))
        (assert (>= delta 0))
        (assert (= x 1))
        (assert (= y 1))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (= x 2))
        (assert (= y 2))
        (assert (= z (/ 3 4)))
        (assert (> delta 0))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (= x (- 1)))
        (assert (= y (- 1)))
        (assert (= z 0))
        (assert (> delta 0))
        (check-sat)
        (pop 1)";
    assert_eq!(check(src, &Config::default())?, "unsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn product_forces_the_only_finite_endpoint() -> Result<(), Error> {
    // The expanded product -f*h must be nonnegative despite h < 0
    // and f <= 0. Only the endpoint y = -1/3 can work.
    let src = "(set-logic QF_NRA)
        (declare-const x Real)
        (declare-const y Real)
        (declare-const z Real)
        (define-fun f () Real (- (* (- 3) y) 1))
        (define-fun a () Real (+ (* (+ y 1) x) 1))
        (define-fun b () Real (+ (* x y) 3))
        (define-fun h () Real (+ (* z a) b))
        (assert (>= (+ (* (- f) a z) (* (- b) f)) 0))
        (assert (< h 0))
        (assert (<= f 0))
        (check-sat)
        (get-value ((= f 0) (= (* 3 y) (- 1))))";
    assert_eq!(
        check(src, &Config::default())?,
        "sat\n(((= f 0) true) ((= (* 3 y) (- 1)) true))\n"
    );
    Ok(())
}
