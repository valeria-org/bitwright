#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::{Context, Error, smtlib, solve::Config};

fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    let summary = smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    assert_eq!(summary.errors, 0, "{out}");
    assert_eq!(summary.unknown, 0, "{out}");
    Ok(out)
}

#[test]
fn the_quotient_bit_is_the_full_width_subtraction_carry() -> Result<(), Error> {
    for w in [513, 768] {
        let low = "0".repeat(w - 1);
        let script = format!(
            "
            (set-logic QF_BV)
            (define-sort W () (_ BitVec {w}))
            (declare-const x W)
            (declare-const y W)
            (define-fun z () W (_ bv0 {w}))
            (define-fun one () W (_ bv1 {w}))
            (define-fun top () W #b1{low})
            (define-fun all () W (bvnot z))
            (define-fun uq () W (bvudiv x y))
            (define-fun ur () W (bvurem x y))
            (define-fun sq () W (bvsdiv x y))
            (define-fun sr () W (bvsrem x y))
            (define-fun sm () W (bvsmod x y))
            (push 1)
            (assert (= x top))
            (assert (= y all))
            (check-sat)
            (get-value ((and (= uq z) (= ur top) (= sq top) (= sr z) (= sm z))))
            (pop 1)
            (push 1)
            (assert (= x top))
            (assert (= y z))
            (check-sat)
            (get-value ((and (= uq all) (= ur top) (= sq one) (= sr top) (= sm top))))
            (pop 1)
            (push 1)
            (assert (= x all))
            (assert (= y top))
            (check-sat)
            (get-value ((and (= uq one) (= ur (bvsub top one)) (= sq z) (= sr all) (= sm all))))
            (pop 1)
            (push 1)
            (assert (= x (bvneg (_ bv7 {w}))))
            (assert (= y (_ bv3 {w})))
            (check-sat)
            (get-value ((and (= sq (bvneg (_ bv2 {w}))) (= sr all) (= sm (_ bv2 {w})))))
            (pop 1)
        "
        );
        let out = run(&script)?;
        assert_eq!(out.lines().filter(|l| *l == "sat").count(), 4, "{out}");
        assert_eq!(out.matches(" true))").count(), 4, "{out}");
    }
    Ok(())
}

#[test]
fn wide_slices_consume_partial_and_skipped_pieces() -> Result<(), Error> {
    let bits = (0..1547)
        .map(|i| {
            if (i * 17 + i / 13) % 23 < 11 {
                '1'
            } else {
                '0'
            }
        })
        .collect::<String>();
    let mut word = format!("#b{}", &bits[..257]);
    let mut at = 257;
    for width in [511, 3, 259, 509, 8] {
        word = format!("(concat {word} #b{})", &bits[at..at + width]);
        at += width;
    }
    assert_eq!(at, bits.len());
    for (hi, lo) in [(1546, 0), (1300, 127), (1409, 517), (1023, 512)] {
        let expected = &bits[at - 1 - hi..at - lo];
        let out = run(&format!(
            "
            (set-logic QF_BV)
            (assert (distinct ((_ extract {hi} {lo}) {word}) #b{expected}))
            (check-sat)
        "
        ))?;
        assert_eq!(out, "unsat\n");
    }
    Ok(())
}

#[test]
fn constant_divisors_at_and_across_limb_boundaries() -> Result<(), Error> {
    let n = 4097;
    let mut script = format!(
        "
        (set-logic QF_BV)
        (define-sort W () (_ BitVec {n}))
        (declare-const x W)
        (define-fun zero () W (_ bv0 {n}))
        (define-fun ones () W (bvnot zero))
        (assert (= x ones))
        (check-sat)
        (get-value ((and (= (bvudiv x zero) ones) (= (bvurem x zero) x))))
    "
    );
    for k in [0, 1, 255, 256, 257, 4096] {
        let d = format!("#b{}1{}", "0".repeat(n - k - 1), "0".repeat(k));
        let q = format!("#b{}{}", "0".repeat(k), "1".repeat(n - k));
        let r = format!("#b{}{}", "0".repeat(n - k), "1".repeat(k));
        script.push_str(&format!(
            "(get-value ((and (= (bvudiv x {d}) {q}) (= (bvurem x {d}) {r}))))\n"
        ));
    }
    let out = run(&script)?;
    assert_eq!(out.matches(" true))").count(), 7, "{out}");

    // Two set bits in different limbs cannot use the shift shortcut.
    let x = format!("#b0{}", "1".repeat(512));
    let y = format!("#b{}1{}1", "0".repeat(256), "0".repeat(255));
    let q = format!("#b{}{}", "0".repeat(257), "1".repeat(256));
    let out = run(&format!(
        "
        (set-logic QF_BV)
        (assert (distinct (bvudiv {x} {y}) {q}))
        (check-sat)
    "
    ))?;
    assert_eq!(out, "unsat\n");
    Ok(())
}
