//! A rotation's effective count can be fixed only on the bypass arm.
use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BitVec, Context, Error, ParseOptions, SymbolKey, Width};

fn compares() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("guarded rotation", vec![Phase::Compares]))
        .build()
        .unwrap()
}

#[test]
fn guarded_rotations_drop_only_redundant_arms() -> Result<(), Error> {
    let pass = compares();
    for (guard, bypass, rotated, fold) in [
        ("trunc<3>(x) == 1", "y", "rotr(y, 4 - (18 - x ^ 21))", true),
        (
            "x & 7 != 5",
            "y",
            "rotl(y, urem((x ^ 34) + 42 ^ 52, 8) + 27)",
            true,
        ),
        ("x & 15 == 5", "rotl(y, 1)", "rotr(y, x * 3)", true),
        ("x & 3 == 1", "y", "rotl(y, x - 1)", false),
        ("x & 7 == 1", "y", "rotl(y, x - 2)", false),
        ("x & 7 == 1", "y", "rotr(y, urem(x, 6) - 1)", false),
        ("x & 7 == 1", "y", "rotr(y, (x >>u 3) & 7)", false),
    ] {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W8);
        cx.symbol("x", Width::W8)?;
        cx.symbol("y", Width::W8)?;
        let expr = if guard.contains("!=") {
            format!("select({guard}, {rotated}, {bypass})")
        } else {
            format!("select({guard}, {bypass}, {rotated})")
        };
        let root = cx.parse(&expr, &opts)?;
        let expected = cx.parse(rotated, &opts)?;
        let reduced = pass.simplify(&mut cx, root)?;
        assert!(reduced.relies_on.is_none());
        assert_eq!(
            reduced.expr == expected,
            fold,
            "{expr} -> {}",
            cx.display(reduced.expr)
        );
        for x in 0..256 {
            // Rotations of a one-hot word distinguish every effective count.
            let env = [
                (SymbolKey::from("x"), BitVec::from_u64(Width::W8, x)?),
                (SymbolKey::from("y"), BitVec::one(Width::W8)),
            ];
            let vals = cx.eval(&[root, reduced.expr], &env[..])?;
            assert_eq!(vals[0], vals[1], "{expr} at {x}");
        }
    }
    Ok(())
}

#[test]
fn narrow_count_lifting_preserves_every_residue() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    for (count, expected) in [
        ("zext<8>(2 - (trunc<3>(x:8) ^ 1))", Some("(x ^ 6) + 3")),
        ("sext<8>((trunc<4>(x:8) ^ 11) + 9)", Some("(x ^ 3) + 1")),
        ("zext<8>(trunc<2>(x:8))", None),
        ("zext<8>(extract<1,3>(x:8))", None),
    ] {
        let root = cx.parse(&format!("rotl(1:8, {count})"), &opts)?;
        let reduced = pass.simplify(&mut cx, root)?.expr;
        if let Some(expected) = expected {
            assert_eq!(reduced, cx.parse(&format!("rotl(1:8, {expected})"), &opts)?);
        }
        for value in 0..256 {
            let env = [(SymbolKey::from("x"), BitVec::from_u64(Width::W8, value)?)];
            let vals = cx.eval(&[root, reduced], &env[..])?;
            assert_eq!(vals[0], vals[1], "{count} at {value}");
        }
    }
    Ok(())
}

#[test]
fn non_power_of_two_width_needs_the_entire_count() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::new(7)?);
    let root = cx.parse("select(x:7 & 7 == 1, y:7, rotr(y, x - 1))", &opts)?;
    let reduced = compares().simplify(&mut cx, root)?;
    let env = [
        (SymbolKey::from("x"), BitVec::from_u64(Width::new(7)?, 9)?),
        (SymbolKey::from("y"), BitVec::one(Width::new(7)?)),
    ];
    let vals = cx.eval(&[root, reduced.expr], &env[..])?;
    assert_eq!(vals[0], vals[1]);
    Ok(())
}
