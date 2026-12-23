//! Mixed real literals, rounding and total integer conversions.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn answers(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn the_undefined_integer_branch_remains_open_across_scopes() -> Result<(), Error> {
    // 2^32 is outside the unsigned 32-bit range. Converting the highest
    // integer back to binary32 also gives 2^32 under nearest-even.
    let s = "(set-logic QF_BVFPLRA)
    (declare-const x Float32)
    (assert (= x ((_ to_fp 8 24) RNE 4294967296)))
    (define-fun i () (_ BitVec 32) ((_ fp.to_ubv 32) RTZ x))
    (define-fun a () Bool (fp.eq (fp.roundToIntegral RTZ x) ((_ to_fp_unsigned 8 24) RNE i)))
    (push 1)(assert a)(assert (= i #xffffffff))(check-sat)(pop 1)
    (push 1)(assert (not a))(assert (= i #x00000000))(check-sat)(pop 1)
    (assert a)(assert (= i #x00000000))(check-sat)";
    assert_eq!(answers(s)?, "sat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn numeric_equality_distinguishes_the_rounding_modes_but_not_zero_signs() -> Result<(), Error> {
    let s = "(set-logic QF_BVFPLRA)
    (declare-const x Float32)
    (define-fun y () Float32 (fp.roundToIntegral RTZ x))
    (define-fun z () Float32 ((_ to_fp 8 24) RTP ((_ fp.to_sbv 8) RTZ x)))
    (push 1)(assert (= x ((_ to_fp 8 24) RNE (- (/ 1 4)))))
    (assert (fp.eq z y))(assert (distinct z y))(check-sat)(pop 1)
    (push 1)(assert (fp.isNaN x))(assert (fp.eq z y))(check-sat)(pop 1)
    (push 1)(assert (= x ((_ to_fp 8 24) RNE (/ 3 2))))
    (assert (not (fp.eq z (fp.roundToIntegral RNE x))))(check-sat)(pop 1)";
    assert_eq!(answers(s)?, "sat\nunsat\nsat\n");
    Ok(())
}
