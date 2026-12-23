//! Refutations from unconditional finite domains of nonlinear columns.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str, config: &Config) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, config, &mut out)?;
    Ok(out)
}

const POWERS: &str = "(set-logic QF_NRA)
    (declare-const x Real)(declare-const y Real)
    (define-fun X () Real (* x x x x x))
    (define-fun Y () Real (* y y))
    (define-fun z () Real (* x y))
    (define-fun P () Real (* z z z z z z z z z z))
    (assert (> x 0))(assert (> y 0))
    (assert (or (= X 2) (= X 3) (= X 5) (= X 7) (= X 11) (= X 13) (= X 17) (= X 19)))
    (assert (or (= Y 2) (= Y 8) (= Y 32) (= Y 128)
                (= Y 512) (= Y 2048) (= Y 8192) (= Y 32768)))";

#[test]
fn all_power_choices_must_violate_the_active_bounds() -> Result<(), Error> {
    // P = X^2 Y^5 is a multiple of 32. The closed endpoint is attained.
    let checks = "(check-sat-assuming ((= P 131073)))
                  (check-sat-assuming ((< 131072 P 131073)))";
    let out = run(
        &format!(
            "{POWERS} {checks}
            (check-sat-assuming ((<= 131072 P 131072)))
            (get-value (X Y P))"
        ),
        &Config::default(),
    )?;
    assert_eq!(out, "unsat\nunsat\nsat\n((X 2.0) (Y 8.0) (P 131072.0))\n");
    let mut cfg = Config::default();
    cfg.probes = 0;
    assert_eq!(run(&format!("{POWERS} {checks}"), &cfg)?, "unsat\nunsat\n");
    cfg.prove.max_propagations = 1;
    assert_eq!(
        run(
            &format!("{POWERS} (check-sat-assuming ((= P 131072)))"),
            &cfg
        )?,
        "unknown\n"
    );
    Ok(())
}

#[test]
fn inactive_or_mixed_disjunction_does_not_limit_a_column() -> Result<(), Error> {
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const g Bool)
        (define-fun X () Real (* x x x))(define-fun Y () Real (* y y))
        (assert (= x 3))(assert (= y 1))
        (assert (or (= Y 1) (= Y 4)))
        (assert (= (* X Y) 27))
        (assert (or g (= X 1) (= X 8)))
        (check-sat-assuming (g))
        (get-value (X Y))
        (check-sat-assuming ((not g)))
        (check-sat)
        (push 1)
        (assert (or (= X 1) (= x 3)))
        (check-sat)
        (pop 1)
        (check-sat)",
        &Config::default(),
    )?;
    assert_eq!(out, "sat\n((X 27.0) (Y 1.0))\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn overflowing_reordered_product_keeps_its_real_witness() -> Result<(), Error> {
    // X^2 overflows before cancellation by Y^2. The original expression
    // uses z = x*y = 2 and is directly evaluable.
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun X () Real (* x x))(define-fun Y () Real (* y y))
        (define-fun z () Real (* x y))
        (assert (= x 4294967296))(assert (= y (/ 1 2147483648)))
        (assert (or (= X 1) (= X 18446744073709551616)))
        (assert (or (= Y 1) (= Y (/ 1 4611686018427387904))))
        (assert (= (* z z z z) 16))
        (check-sat)
        (get-value (z))",
        &Config::default(),
    )?;
    assert_eq!(out, "sat\n((z 2.0))\n");
    Ok(())
}

#[test]
fn unresolved_signs_and_large_domains_preserve_witnesses() -> Result<(), Error> {
    // Knowing Y = y^2 cannot determine the sign of y.
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun X () Real (* x x x))(define-fun Y () Real (* y y))
        (assert (or (= X 1) (= X 8)))(assert (or (= Y 1) (= Y 4)))
        (assert (= x 2))(assert (= y (- 2)))
        (assert (= (* x y) (- 4)))(assert (< y 0))
        (check-sat)
        (get-value (x y X Y))
        (reset-assertions)
        (assert (or (= X 1) (= X 2) (= X 3) (= X 4) (= X 5) (= X 6) (= X 7) (= X 8) (= X 9)
                    (= X 10) (= X 11) (= X 12) (= X 13) (= X 14) (= X 15) (= X 16) (= X 27)))
        (assert (or (= Y 1) (= Y 4)))
        (assert (= x 3))(assert (= y 1))(assert (= (* X Y) 27))
        (check-sat)
        (get-value (X Y))",
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "sat\n((x 2.0) (y (- 2.0)) (X 8.0) (Y 4.0))\nsat\n((X 27.0) (Y 1.0))\n"
    );
    Ok(())
}

#[test]
fn a_tuple_cap_cannot_exclude_the_last_possible_witness() -> Result<(), Error> {
    // All three axes must take their largest value. A prefix of the 512
    // tuples cannot witness this combination or prove it impossible.
    let mut script = String::from("(set-logic QF_NRA)");
    for axis in ["x", "y", "z"] {
        let options: String = (1..=8)
            .map(|i| format!("(= (* {axis} {axis}) {})", i * i))
            .collect();
        script.push_str(&format!(
            "(declare-const {axis} Real)(assert (or {options}))(assert (= {axis} 8))"
        ));
    }
    script.push_str("(assert (= (* x x y y z z) 262144))(check-sat)");
    assert_eq!(run(&script, &Config::default())?, "sat\n");
    Ok(())
}

#[test]
fn nested_false_guard_is_local_to_the_proof() -> Result<(), Error> {
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const g Bool)
        (define-fun X () Real (* x x))
        (define-fun Y () Real (* y y y))
        (define-fun z () Real (* x y))
        (define-fun u () Real (* z z y))
        (define-fun P () Real (+ (* 2 u u) (* (- 3) X) (* 5 Y) (- 4)))
        (assert (or g (= X 1) (= X 4) (= X 9)))
        (assert (or g (= Y (- 8)) (= Y 0) (= Y 1)))
        (check-sat-assuming ((not g) (> P 10297)))
        (push 1)
        (assert (not g))
        (check-sat-assuming ((< 0 P 21)))
        (pop 1)
        (check-sat-assuming ((= x 4) (= y 4) (> P 10297)))
        (get-value (g X Y P))
        (check-sat-assuming (g (= x 4) (= y 1) (= P 465)))
        (get-value (X Y P))",
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "unsat\nunsat\nsat\n((g true) (X 16.0) (Y 64.0) (P 2097420.0))\n\
         sat\n((X 16.0) (Y 1.0) (P 465.0))\n"
    );
    Ok(())
}

#[test]
fn guarded_choices_do_not_mask_an_unconditional_refutation() -> Result<(), Error> {
    // All three axes together would exceed the tuple cap.
    let out = run(
        &format!(
            "{POWERS}
            (declare-const g Bool)(declare-const t Real)
            (define-fun T () Real (* t t))
            (assert (or g (= T 1) (= T 4) (= T 9) (= T 16) (= T 25) (= T 36)))
            (assert (not g))
            (assert (= P 131073))
            (check-sat)"
        ),
        &Config::default(),
    )?;
    assert_eq!(out, "unsat\n");
    Ok(())
}

#[test]
fn out_of_range_choices_cannot_force_an_overflow() -> Result<(), Error> {
    // At X = Y = 3/2 the value of F is 2031/32. The first target
    // exceeds it by 1/100003. Squaring the first X option would
    // overflow, but |x| < 3 already excludes that option.
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun X () Real (* x x x))
        (define-fun Y () Real (* y y))
        (define-fun F () Real (+ (* 5 X X (* Y Y Y)) (* (- 3) X Y) (* 7 Y Y) (* 11 X)))
        (assert (< (- 3) x 3))(assert (< (- 3) y 3))(assert (> y 0))
        (assert (or (= X 1237940039285380274899124226) (= X (- 2))
                    (= (* 2 X) 3) (= (* 3 X) (- 5)) (= (* 5 X) 7)))
        (assert (or (= Y 1152921504606846979) (= Y 2) (= (* 2 Y) 3) (= (* 3 Y) 5)))
        (check-sat-assuming ((= F (/ 203106125 3200096))))
        (check-sat-assuming ((= F (/ 2031 32))))
        (get-value (X Y F))",
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "unsat\nsat\n((X (/ 3.0 2.0)) (Y (/ 3.0 2.0)) (F (/ 2031.0 32.0)))\n"
    );
    Ok(())
}

#[test]
fn shifted_products_keep_the_attainable_closed_endpoint() -> Result<(), Error> {
    // The first disjunction can discard y^2 = 137. After reset, y^2 = 9
    // is the only true alternative and Y is outside the listed choices.
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun X () Real (* x x x))
        (define-fun Y () Real (* (- y (/ 1 2)) (- y (/ 1 2))))
        (define-fun F () Real (+ (* 5 X X (* Y Y Y)) (* (- 3) X Y) (* 7 Y Y) (* 11 X)))
        (assert (< (- 3) x 3))(assert (< (- 3) y 3))(assert (> (- y (/ 1 2)) 0))
        (assert (or (= X (- 2)) (= (* 2 X) 3) (= (* 3 X) (- 5)) (= (* 5 X) 7)))
        (assert (or (= (* y y) 137) (= Y 2) (= (* 2 Y) 3) (= (* 3 Y) 5)))
        (assert (= (* (- (* y y) (/ 7 4)) (- (* y y) (/ 7 4))) (/ 3 2)))
        (check-sat-assuming ((= F (/ 203106125 3200096))))
        (reset-assertions)
        (assert (= x 1))(assert (<= 0 y 3))(assert (= y 3))
        (assert (or (= X 1) (= X 8)))
        (assert (or (= (* y y) 9) (= Y 1) (= Y 4)))
        (assert (= F (/ 95129 64)))
        (check-sat)
        (get-value (X Y F))",
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "unsat\nsat\n((X 1.0) (Y (/ 25.0 4.0)) (F (/ 95129.0 64.0)))\n"
    );
    Ok(())
}
