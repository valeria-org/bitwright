//! A whole signature may decide a modular difference. A nonconstant
//! difference is never evidence for equality or disequality.
use bitwright::engine::{Budget, Engine, Phase, Run, Strategy};
use bitwright::{BitVec, Context, Error, ParseOptions, SymbolKey, Width};

fn pass() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("signature", vec![Phase::LinearMba]))
        .build()
        .unwrap()
}

const SUM: &str =
    "((x & y) + (x | y)) * 3 + ((x ^ y) + ((x & y) << 1)) * 5 + ((x & z) + (x | z)) * 7";
const TARGET: &str = "x * 15 + y * 8 + z * 7";

#[test]
fn prove_whole_constant_difference_or_keep_both_possibilities() -> Result<(), Error> {
    let engine = pass();
    for bits in [8, 17, 32, 63, 64] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        for (relation, extra, yes) in [
            ("==", 0, true),
            ("!=", 0, false),
            ("==", 1, false),
            ("!=", 1, true),
        ] {
            let p = cx.parse(&format!("{SUM} {relation} {TARGET} + {extra}"), &opts)?;
            let out = engine.run(
                &mut cx,
                &[p],
                Run::default().with_per_call(Budget::fuel(1 << 14)),
            )?;
            assert_eq!(
                out.roots[0].expr,
                cx.bool(yes)?,
                "{bits} {relation} {extra}"
            );
            assert!(out.roots[0].relies_on.is_none());
            assert!(out.stats.pass_work > 0);
        }
    }
    Ok(())
}

#[test]
fn high_bit_poison_and_empty_budget() -> Result<(), Error> {
    let engine = pass();
    for bits in [8, 64, 65, 128, 257, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let p = cx.parse(
            &format!("{SUM} == {TARGET} + (x >>u {})", bits - 1),
            &ParseOptions::width(w),
        )?;
        let empty = engine.run(&mut cx, &[p], Run::default().with_per_call(Budget::fuel(0)))?;
        assert_eq!(empty.roots[0].expr, p);
        assert_eq!(empty.stats.pass_work, 0);
        let got = engine.simplify(&mut cx, p)?.expr;
        for value in [BitVec::zero(w), BitVec::smin(w)] {
            let env = [
                (SymbolKey::from("x"), value),
                (SymbolKey::from("y"), BitVec::ones(w)),
                (SymbolKey::from("z"), BitVec::one(w)),
            ];
            let both = cx.eval(&[p, got], &env[..])?;
            assert_eq!(both[0].is_ones(), value.is_zero());
            assert_eq!(both[0], both[1], "width {bits}");
        }
    }
    Ok(())
}
