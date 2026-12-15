//! Compare-directed samples must replay on the complete, unsimplified predicate.
#![cfg(feature = "prove")]

mod common;

use bitwright::prove::{Config, Limits, Outcome, Question};
use bitwright::{Context, Error, ParseOptions, Width};
use common::Canonical;

fn check(src: &str, witness: bool) -> Result<(), Error> {
    let mut cx = Context::new();
    let goal = cx.parse(src, &ParseOptions::width(Width::W64))?;
    let cfg = Config::default()
        .with_samples(128)
        .with_max_nodes(1)
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_escalation(false);
    let mut question = Question::valid(&mut cx, goal, &cfg)?;
    let result = question.solve(
        &mut cx,
        Limits {
            conflicts: 0,
            propagations: 0,
        },
    )?;
    if let Outcome::Refuted(model) = result {
        assert!(witness, "spurious model for {src}");
        assert!((1..=64).contains(&question.stats().samples));
        assert_eq!(model.len(), cx.symbols_in(&[goal])?.len());
        assert!(cx.eval(&[goal], &model[..])?[0].is_zero());
        assert!(!Canonical::new(&mut cx, &[goal]).eval(&model, &[])[0].bit(0));
    } else {
        assert!(!witness, "missed {src} with {result:?}");
    }
    Ok(())
}

#[test]
fn product_of_correlated_case_labels_needs_a_joint_witness() -> Result<(), Error> {
    let gate = "let g = zext<64>(a ^ b ^ 0x2cabdac87134459f | a ^ c ^ 0x672b98a12feeccdd == 0) * zext<64>((d ^ e) + 0x1234fedcba098765 == 0);";
    check(&format!("{gate} g * payload == 0"), true)?;
    // Two distances determine a third. Requiring its negation is impossible.
    check(
        &format!(
            "{gate} g * zext<64>((b ^ c) != (0x2cabdac87134459f ^ 0x672b98a12feeccdd)) * payload == 0"
        ),
        false,
    )?;
    Ok(())
}

#[test]
fn shifted_slice_witness_includes_dead_inputs() -> Result<(), Error> {
    for word in [
        "trunc<64>(concat(payload, ignored) >>u 64)",
        "extract<64,64>(concat(ignored, payload) << 64)",
        "trunc<64>(concat(payload, ignored) >>u 79)",
        "extract<64,64>(concat(ignored, payload) << 77)",
        "extract<32,64>(concat(hi, lo) >>u 7)",
        "extract<32,64>(concat(hi, lo) << 9)",
    ] {
        check(
            &format!("zext<64>((x ^ y) == 0x0123456789abcdef) * {word} == 0"),
            true,
        )?;
    }
    Ok(())
}

#[test]
fn weighted_squares_have_sparse_joint_witnesses() -> Result<(), Error> {
    check("(x*x+3*y*y == 0) == ((x|y)&0xffffffff == 0)", true)?;
    check("(x*x+y*y+3*z*z == 0) == ((x|y|z)&0xffffffff == 0)", true)?;
    check("(trunc<32>(x*x+3*y*y)==0) == (trunc<16>(x|y)==0)", true)?;
    check("(x*x+y*y+z*z == 0) == ((x|y|z)&0xffffffff == 0)", false)
}
