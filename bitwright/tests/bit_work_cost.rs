//! The width-aware objective is shared by synthesis and DAG extraction.
#![cfg(feature = "eqsat")]

use bitwright::eqsat::{CostModel, CostOp, ExtractionMode, SaturateConfig, Saturator, SearchRun};
use bitwright::{BinOp, Context, Width};

#[test]
fn bit_work_weights_are_positive_and_monotone_at_all_widths() {
    let model = CostModel::bit_work();
    assert_eq!(model.mode(), ExtractionMode::Dag);
    #[cfg(feature = "prove")]
    let synth = bitwright::synth::CostFn::bit_work();
    for op in BinOp::ALL {
        let mut previous = 0;
        for bits in 1..=Width::MAX_BITS {
            let w = Width::new(bits).unwrap();
            let weight = model.cost(CostOp::Bin(op), w);
            assert!(weight > previous, "{op:?} at {bits} bits");
            previous = weight;
            #[cfg(feature = "prove")]
            assert_eq!(weight, synth.eval(bitwright::synth::SynthOp::Bin(op), w));
        }
    }
}

#[test]
fn a_narrow_product_pays_for_the_extra_cast() {
    let model = CostModel::bit_work();
    let cast = |from, to| model.cost(CostOp::Sext { from, to }, to);
    let mul = |w| model.cost(CostOp::Bin(BinOp::Mul), w);
    let narrow = |w| 2 * cast(Width::W8, w) + mul(w) + cast(w, Width::W64);
    let wide = 2 * cast(Width::W8, Width::W64) + mul(Width::W64);
    assert!(narrow(Width::W16) < narrow(Width::W32));
    assert!(narrow(Width::W32) < wide);
}

#[test]
fn extraction_accounts_for_casts_shared_across_roots() -> Result<(), bitwright::Error> {
    let (sat, _) = Saturator::builtin_groups(&["eqsat.casts"], SaturateConfig::extended());
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let sx = cx.sext(x, Width::W64)?;
    let sy = cx.sext(y, Width::W64)?;
    let wide = cx.bin(BinOp::And, sx, sy)?;
    let and = cx.bin(BinOp::And, x, y)?;
    let narrow = cx.sext(and, Width::W64)?;

    // Both extensions are still needed by other roots. Narrowing the AND uses
    // one extra node in the joint DAG, but replaces 64 bits of work with 8.
    let roots = [wide, sx, sy];
    let run = |model| SearchRun::default().with_cost_model(model);
    let size = sat.search(&mut cx, &roots, run(CostModel::dag_size()))?;
    assert_eq!(size.roots[0].candidate, None);
    let work = sat.search(&mut cx, &roots, run(CostModel::bit_work()))?;
    assert_eq!(work.roots[0].candidate, Some(narrow));
    assert_eq!(work.roots[1].candidate, None);
    assert_eq!(work.roots[2].candidate, None);
    Ok(())
}
