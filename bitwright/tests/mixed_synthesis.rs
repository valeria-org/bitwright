//! Typed synthesis, DAG acceptance and proof boundaries.
#![cfg(feature = "prove")]

use bitwright::synth::{Config, CostFn, SynthOp, synthesize, synthesize_report, synthesize_with};
use bitwright::{
    Assumptions, BinOp, BitVec, CmpOp, Context, Error, Expr, ParseOptions, SymbolKey, Width, prove,
};

fn typed() -> Config {
    Config::default().with_mixed_widths(true)
}

fn assert_proved(cx: &mut Context, a: Expr, b: Expr) -> Result<(), Error> {
    assert_eq!(cx.width(a)?, cx.width(b)?);
    let result = prove::equal(
        cx,
        a,
        b,
        &prove::Config::default().with_early_enumeration_bits(16),
    )?;
    assert!(
        matches!(result, prove::Outcome::Proved(_)),
        "{} vs {}: {result:?}",
        cx.display(a),
        cx.display(b)
    );
    Ok(())
}

#[test]
fn signed_byte_product_can_trade_an_extra_cast_for_a_narrow_multiply() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let wide = cx.parse("sext<64>(x:8) * sext<64>(y:8)", &opts)?;
    let medium = cx.parse("sext<64>(sext<32>(x:8) * sext<32>(y:8))", &opts)?;
    let narrow = cx.parse("sext<64>(sext<16>(x:8) * sext<16>(y:8))", &opts)?;
    let cost = CostFn::bit_work();
    assert_eq!(cost.dag_cost(&mut cx, wide)?, 4100);
    assert_eq!(cost.dag_cost(&mut cx, medium)?, 1029);
    assert_eq!(cost.dag_cost(&mut cx, narrow)?, 261);

    let cfg = Config::default().with_bit_work().with_max_size(6);
    for e in [wide, medium] {
        let r = synthesize_report(&mut cx, e, &cfg)?;
        assert_eq!(r.found, Some(narrow), "{r:?}");
        assert_proved(&mut cx, e, narrow)?;
    }
    assert_eq!(synthesize(&mut cx, wide, &typed())?, None);
    assert_eq!(synthesize(&mut cx, wide, &cfg.with_max_size(5))?, None);

    // Use native signed arithmetic as an independent reference, including
    // MIN * MIN and both sign boundaries, for all 65,536 assignments.
    let byte = |v: i8| BitVec::wrapping_from_u64(Width::W8, u64::from(v as u8));
    let mut env = [
        (SymbolKey::from("x"), byte(0)),
        (SymbolKey::from("y"), byte(0)),
    ];
    for x in i8::MIN..=i8::MAX {
        env[0].1 = byte(x);
        for y in i8::MIN..=i8::MAX {
            env[1].1 = byte(y);
            let want = BitVec::wrapping_from_u64(Width::W64, (i64::from(x) * i64::from(y)) as u64);
            assert_eq!(
                cx.eval(&[wide, medium, narrow], &env[..])?,
                [want; 3],
                "{x} * {y}"
            );
        }
    }
    Ok(())
}

#[test]
fn sum_keeps_the_carry_and_each_input_width() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W128);
    let input = cx.parse("zext<128>(x:7) + zext<128>(y:11)", &opts)?;
    let want = cx.parse("zext<128>(zext<12>(x:7) + zext<12>(y:11))", &opts)?;
    let cfg = Config::default()
        .with_bit_work()
        .with_allowed_bin(vec![BinOp::Add]);
    assert_eq!(synthesize(&mut cx, input, &cfg)?, Some(want));
    assert_proved(&mut cx, input, want)
}

#[test]
fn a_bitwise_op_can_move_inside_the_cast_at_512_bits() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W512);
    let e = cx.parse("sext<512>(x:129) & sext<512>(y:129)", &opts)?;
    let want = cx.parse("sext<512>(x:129 & y:129)", &opts)?;
    // Mixed cases beyond the single-word path no longer require an opt-in.
    assert_eq!(synthesize(&mut cx, e, &Config::default())?, Some(want));
    assert_proved(&mut cx, e, want)?;
    let no_and = typed().with_allowed_bin(vec![BinOp::Or]).with_max_size(4);
    assert_eq!(synthesize(&mut cx, e, &no_and)?, None);
    Ok(())
}

#[test]
fn nonzero_slice_can_be_taken_from_an_intermediate() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W512);
    let e = cx.parse("extract<63, 67>(x:257) ^ extract<63, 67>(y:257)", &opts)?;
    let want = cx.parse("extract<63, 67>(x:257 ^ y:257)", &opts)?;
    assert_eq!(synthesize(&mut cx, e, &typed())?, Some(want));
    assert_proved(&mut cx, e, want)
}

#[test]
fn concatenate_uneven_limbs_from_a_shift_and_or() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(132)?;
    let x = cx.symbol("x", Width::new(65)?)?;
    let y = cx.symbol("y", Width::new(67)?)?;
    let want = cx.concat(x, y)?;
    let e = cx.parse(
        "(zext<132>(x:65) << 67) | zext<132>(y:67)",
        &ParseOptions::width(w),
    )?;
    assert_eq!(
        synthesize(&mut cx, e, &typed().with_max_size(3))?,
        Some(want)
    );
    assert_proved(&mut cx, e, want)
}

#[test]
fn comparisons_and_input_flags_are_genuine_one_bit_terms() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(129)?;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let c = cx.symbol("c", Width::W1)?;
    let opts = ParseOptions::width(w);
    let e = cx.parse("((x ^ y) == 0) | (x <u y)", &opts)?;
    let want = cx.cmp(CmpOp::Ule, x, y)?;
    assert_eq!(synthesize(&mut cx, e, &Config::default())?, Some(want));
    assert_eq!(
        synthesize(
            &mut cx,
            e,
            &typed().with_max_size(3).with_comparisons(false)
        )?,
        None
    );
    let e = cx.parse("select(c:1, x, 0) | select(~c:1, y, 0)", &opts)?;
    let want = cx.select(c, x, y)?;
    assert_eq!(
        synthesize(&mut cx, e, &typed().with_max_size(4))?,
        Some(want)
    );
    assert_proved(&mut cx, e, want)
}

#[test]
fn high_limb_counterexample_and_conditional_proof() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W256);
    let guard = cx.parse("x:256 != (1 << 193)", &opts)?;
    let e = cx.parse("select(x:256 != (1 << 193), zext<256>(y:7), 99)", &opts)?;
    let want = cx.parse("zext<256>(y:7)", &opts)?;
    let cfg = typed().with_samples(0).with_max_size(2);
    // The projected candidate agrees at every boundary sample. Only the proof
    // sees the exceptional point with the 193rd bit set.
    let r = synthesize_report(&mut cx, e, &cfg)?;
    assert!(r.found.is_none() && r.unproved.is_none(), "{r:?}");
    let mut a = Assumptions::new();
    a.assume_true(&mut cx, guard)?;
    assert_eq!(synthesize_with(&mut cx, e, &cfg, &a)?, Some(want));
    Ok(())
}

#[test]
fn limits_and_unknown_never_authorize_an_answer() -> Result<(), Error> {
    let mut cx = Context::new();
    let e = cx.parse(
        "((x << z) * y) ^ ((x * y) << z)",
        &ParseOptions::width(Width::W8),
    )?;
    for cfg in [
        typed().with_max_terms(0),
        typed().with_max_terms(1),
        typed().with_max_size(0),
        typed().with_max_vars(2),
    ] {
        assert_eq!(synthesize(&mut cx, e, &cfg)?, None);
    }
    let tight = typed().with_conflicts(1);
    let zero = cx.zero(Width::W8)?;
    assert_eq!(synthesize(&mut cx, e, &tight)?, Some(zero));
    // Changing only out-of-range counts preserves the identity but requires search.
    let e = cx.parse(
        "((x << z) * y) ^ ((x * y) << (z | (z >>u 3)))",
        &ParseOptions::width(Width::W8),
    )?;
    let report = synthesize_report(&mut cx, e, &tight)?;
    assert!(report.found.is_none());
    let (cand, reason) = report.unproved.expect("left for a larger proof budget");
    assert_eq!(cand, cx.zero(Width::W8)?);
    assert!(reason.is_budget());
    Ok(())
}

#[test]
fn equivalence_on_samples_does_not_hide_a_cheaper_operation() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W32);
    let e = cx.parse("x * 3", &opts)?;
    let cfg = typed()
        .with_cost_fn(|op, _| {
            if op == SynthOp::Bin(BinOp::Mul) {
                20
            } else {
                1
            }
        })
        .with_max_size(5)
        .with_allowed_bin(vec![BinOp::Mul, BinOp::Add, BinOp::Shl]);
    let out = synthesize(&mut cx, e, &cfg)?.expect("strength reduction");
    assert!(!cx.display(out).to_string().contains('*'));
    assert_proved(&mut cx, e, out)?;
    // Both operations generate exactly the same observations. Pair lookup
    // cannot recover a missed multiplication, so this checks root matching directly.
    for w in [Width::W32, Width::W128] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let k = cx.constant_u64(w, u64::from(w.bits() - 1))?;
        let e = cx.bin(BinOp::Shl, x, k)?;
        let sign_bit = cx.constant(&BitVec::smin(w))?;
        let want = cx.bin(BinOp::Mul, x, sign_bit)?;
        for cfg in [Config::default(), typed()] {
            let cfg = cfg
                .with_max_size(3)
                .with_allowed_bin(vec![BinOp::Shl, BinOp::Mul])
                .with_cost_fn(|op, _| {
                    if op == SynthOp::Bin(BinOp::Shl) {
                        20
                    } else {
                        1
                    }
                });
            assert_eq!(synthesize(&mut cx, e, &cfg)?, Some(want));
        }
    }
    let shared = cx.parse("(x + y) * (x + y)", &opts)?;
    assert_eq!(CostFn::new(|_, _| 1).dag_cost(&mut cx, shared)?, 4);
    assert_eq!(
        CostFn::new(|_, _| u64::MAX).dag_cost(&mut cx, shared)?,
        u64::MAX
    );
    Ok(())
}

#[test]
fn deposit_and_extract_custom_grammars_support_native_lanes() -> Result<(), Error> {
    for w in [Width::new(7)?, Width::W64, Width::new(65)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        for op in [BinOp::Pdep, BinOp::Pext] {
            let want = cx.bin(op, x, y)?;
            let sum = cx.bin(BinOp::Add, want, y)?;
            let e = cx.bin(BinOp::Sub, sum, y)?;
            for cfg in [Config::default(), typed()] {
                let cfg = cfg.with_allowed_bin(vec![op]).with_max_size(3);
                assert_eq!(synthesize(&mut cx, e, &cfg)?, Some(want));
            }
        }
    }
    Ok(())
}
