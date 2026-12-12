use bitwright::engine::{Budget, End, Engine, Exhausted, Phase, Run, Strategy};
use bitwright::{BinOp, BitVec, CmpOp, Context, Error, FnEnv, SymbolKey, Width};

fn compares() -> Engine {
    Engine::builder()
        .strategy(Strategy::new("compares", vec![Phase::Compares]))
        .build()
        .unwrap()
}

#[test]
fn high_product_comparisons_cover_every_small_word() -> Result<(), Error> {
    let engine = compares();
    for bits in 1..=4 {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        for k in 0..1u64 << bits {
            let factor = cx.constant_u64(w, k)?;
            let product = cx.umulhi(factor, x)?;
            for c in 0..1u64 << bits {
                let c = cx.constant_u64(w, c)?;
                let mut roots = Vec::new();
                for op in [
                    CmpOp::Eq,
                    CmpOp::Ne,
                    CmpOp::Ult,
                    CmpOp::Ule,
                    CmpOp::Slt,
                    CmpOp::Sle,
                ] {
                    for (left, right) in [(product, c), (c, product)] {
                        let input = cx.cmp(op, left, right)?;
                        let output = engine.simplify(&mut cx, input)?.expr;
                        if k > 1 {
                            assert!(
                                !cx.post_order(&[output])?.contains(&product),
                                "retained product in {} at width {bits}",
                                cx.display(input)
                            );
                        }
                        roots.extend([input, output]);
                    }
                }
                for v in 0..1u64 << bits {
                    let result = cx.eval(
                        &roots,
                        &FnEnv(|_: &SymbolKey, _: Width| Some(BitVec::wrapping_from_u64(w, v))),
                    )?;
                    assert!(
                        result.as_chunks::<2>().0.iter().all(|[a, b]| a == b),
                        "width {bits}, x={v}, k={k}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn high_product_thresholds_cross_wide_limb_boundaries() -> Result<(), Error> {
    let engine = compares();
    // At k = 2^W - 1 the product's high half is x-1 for x != 0.
    for bits in [63, 64, 65, 127, 128, 129, 255, 256, 257, 511, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let k = cx.constant(&BitVec::ones(w))?;
        let product = cx.umulhi(x, k)?;
        for target in [BitVec::one(w), BitVec::smin(w), BitVec::smax(w)] {
            let c = cx.constant(&target)?;
            let input = cx.cmp(CmpOp::Eq, product, c)?;
            let next = BitVec::apply_bin(BinOp::Add, &target, &BitVec::one(w))?;
            let next = cx.constant(&next)?;
            let expected = cx.cmp(CmpOp::Eq, x, next)?;
            assert_eq!(
                engine.simplify(&mut cx, input)?.expr,
                expected,
                "width {bits}"
            );
        }
    }
    Ok(())
}

#[test]
fn standard_engine_removes_the_high_multiply_and_a_tiny_budget_can_stop_it() -> Result<(), Error> {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W32)?;
    let factor = cx.constant_u64(Width::W32, 13)?;
    let product = cx.umulhi(x, factor)?;
    let c = cx.constant_u64(Width::W32, 5)?;
    let input = cx.cmp(CmpOp::Ult, product, c)?;
    let output = Engine::standard().simplify(&mut cx, input)?.expr;
    assert_eq!(cx.post_order(&[output])?.len(), 3);
    for (v, want) in [(0x62762762, 1), (0x62762763, 0)] {
        let value = cx.eval(
            &[output],
            &FnEnv(|_: &SymbolKey, _: Width| Some(BitVec::wrapping_from_u64(Width::W32, v))),
        )?;
        assert_eq!(value[0].to_u64(), Some(want));
    }

    let x = cx.symbol("wide", Width::W512)?;
    let factor = cx.constant_u64(Width::W512, 13)?;
    let product = cx.umulhi(x, factor)?;
    let c = cx.constant_u64(Width::W512, 5)?;
    let input = cx.cmp(CmpOp::Ult, product, c)?;
    let budget = Budget::UNLIMITED.with_pass_work(40);
    let engine = compares();
    let limited = engine.run(&mut cx, &[input], Run::default().with_per_call(budget))?;
    assert_eq!(limited.roots[0].expr, input);
    assert_eq!(
        limited.roots[0].end,
        End::BudgetTerminated(Exhausted::PassWork)
    );
    let retried = engine.simplify(&mut cx, input)?.expr;
    assert_eq!(cx.post_order(&[retried])?.len(), 3);
    Ok(())
}
