//! Wrap predicates, conditional congruences, and polynomial obstructions.
mod common;

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BitVec, Context, Error, ParseOptions, Width};
use common::{Canonical, Rng};

fn compares() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("compare", vec![Phase::Compares]))
        .build()
        .unwrap()
}

#[test]
fn masked_carry_and_borrow_agree_at_every_endpoint() -> Result<(), Error> {
    let mut cx = Context::new();
    let pass = compares();
    let opts = ParseOptions::width(Width::W8);
    let mut roots = Vec::new();
    let mut shrunk = 0;
    for op in ["+", "-"] {
        for d in [
            "zext<8>(c:1)",
            "sext<8>(c:1)",
            "0",
            "1",
            "3",
            "7",
            "8",
            "250",
        ] {
            for cmp in ["<u", "<=u"] {
                for (u, v) in [
                    ("(x:8 & 7)".to_owned(), format!("((x:8 {op} {d}) & 7)")),
                    (
                        "trunc<3>(x:8)".to_owned(),
                        format!("trunc<3>(x:8 {op} {d})"),
                    ),
                    ("(x:8 & 5)".to_owned(), format!("((x:8 {op} {d}) & 5)")),
                    ("(x:8 & 3)".to_owned(), format!("((x:8 {op} {d}) & 7)")),
                ] {
                    for (left, right) in [(&u, &v), (&v, &u)] {
                        let expr = cx.parse(&format!("{left} {cmp} {right}"), &opts)?;
                        let reduced = pass.simplify(&mut cx, expr)?.expr;
                        shrunk += usize::from(reduced != expr);
                        roots.extend([expr, reduced]);
                    }
                }
            }
        }
    }
    assert!(shrunk >= 32);
    let reference = Canonical::new(&mut cx, &roots);
    for v in 0..=255 {
        for b in 0..2 {
            let env = [
                ("x".into(), BitVec::from_u64(Width::W8, v)?),
                ("c".into(), BitVec::from_u64(Width::W1, b)?),
            ];
            for pair in reference.eval(&env, &[]).as_chunks::<2>().0 {
                assert_eq!(pair[0], pair[1], "x={v} c={b}");
            }
        }
    }
    Ok(())
}

#[test]
fn only_cancel_a_multiplier_with_the_precision_it_preserves() -> Result<(), Error> {
    let pass = compares();
    for bits in [8, 64, 128, 129, 257, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let mut roots = Vec::new();
        for (src, want) in [
            (
                "select(x * 12 == y * 12, (x + 5) * 4, (y + 5) * 4)",
                Some("(y + 5) * 4"),
            ),
            (
                "select(x * 12 != y * 12, (x + 5) * 4, (y + 5) * 4)",
                Some("(x + 5) * 4"),
            ),
            ("select(x * 12 == y * 12, (x + 5) * 2, (y + 5) * 2)", None),
            (
                "(x * 12 == y * 12) & (x * 4 == y * 4)",
                Some("x * 12 == y * 12"),
            ),
            (
                "(x * 12 != y * 12) | (x * 4 != y * 4)",
                Some("x * 12 != y * 12"),
            ),
            (
                "select((x & 31) == (y & 31), (x + 1) & 31, (y + 1) & 31)",
                Some("(y + 1) & 31"),
            ),
            (
                "select((x & 31) == (y & 31), (x + 1) & 63, (y + 1) & 63)",
                None,
            ),
        ] {
            let root = cx.parse(src, &opts)?;
            let out = pass.simplify(&mut cx, root)?.expr;
            if let Some(want) = want {
                let expected = cx.parse(want, &opts)?;
                let expected = pass.simplify(&mut cx, expected)?.expr;
                assert_eq!(out, expected, "{src} at {bits} -> {}", cx.display(out));
            }
            roots.extend([root, out]);
        }
        let reference = Canonical::new(&mut cx, &roots);
        let mut rng = Rng(0x4547383);
        let mut near = [0u64; 8];
        near[usize::from((bits - 2) / 64)] = 1 << ((bits - 2) % 64);
        for i in 0..24 {
            let (x, y) = match i {
                0 => (BitVec::wrapping_from_limbs(w, &near), BitVec::zero(w)),
                1 => (BitVec::from_u64(w, 32)?, BitVec::zero(w)),
                _ => (rng.biased(w), rng.biased(w)),
            };
            for pair in reference
                .eval(&[("x".into(), x), ("y".into(), y)], &[])
                .as_chunks::<2>()
                .0
            {
                assert_eq!(pair[0], pair[1], "width {bits}");
            }
        }
    }
    Ok(())
}

#[test]
fn odd_polynomial_difference_can_never_vanish() -> Result<(), Error> {
    let pass = compares();
    for bits in [8, 64, 128, 255, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        for (src, yes) in [
            ("x * x * 4 + 4 == x * 4", false),
            ("x * y * y * 8 + 8 != y * x * 8", true),
            ("x * x * 4 + 4 == x * 4 + y * 8", false),
        ] {
            let root = cx.parse(src, &opts)?;
            let out = pass.simplify(&mut cx, root)?.expr;
            assert_eq!(out, cx.bool(yes)?, "{src} at {bits} -> {}", cx.display(out));
        }
        // Losing a factor of two or changing a variable permits equality.
        for src in ["x * x * 4 + 4 == x * 4 + y * 4", "x * x * 4 + 4 == y * 4"] {
            let root = cx.parse(src, &opts)?;
            let out = pass.simplify(&mut cx, root)?.expr;
            let reference = Canonical::new(&mut cx, &[root, out]);
            for y in 0..=1 {
                let v = reference.eval(
                    &[
                        ("x".into(), BitVec::zero(w)),
                        ("y".into(), BitVec::from_u64(w, y)?),
                    ],
                    &[],
                );
                assert_eq!(v[0], v[1]);
                assert_eq!(v[0].bit(0), y == 1);
            }
        }
    }
    Ok(())
}

#[test]
fn rotation_counts_are_congruent_only_modulo_the_word_width() -> Result<(), Error> {
    let pass = compares();
    for bits in [8, 64, 128, 256, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let src = format!(
            "let k = x * 13 + 19; let t = k * {}; rotl(y, k * {} + t) == rotr(y, t + (rotl(k,1) & {}))",
            bits / 2,
            bits - 2,
            bits - 2
        );
        let goal = cx.parse(&src, &opts)?;
        let out = pass.simplify(&mut cx, goal)?.expr;
        assert_eq!(
            out,
            cx.bool(true)?,
            "{src} at {bits} -> {}",
            cx.display(out)
        );
    }
    // At a non-power-of-two width, negating modulo 2^W can change a
    // rotation even for x=1. A periodic payload can also hide the error.
    for bits in [7, 63, 65, 129, 511] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let goal = cx.parse(
            "rotl(y, x * 3) == rotr(y, -(x * 3))",
            &ParseOptions::width(w),
        )?;
        let out = pass.simplify(&mut cx, goal)?.expr;
        let reference = Canonical::new(&mut cx, &[goal, out]);
        for y in [BitVec::one(w), BitVec::ones(w)] {
            let result = reference.eval(&[("x".into(), BitVec::one(w)), ("y".into(), y)], &[]);
            assert_eq!(result[0], result[1]);
            assert_eq!(result[0].bit(0), y.is_ones());
        }
    }
    Ok(())
}

#[test]
fn weighted_columns_preserve_carries_into_observed_bits() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let mut roots = Vec::new();
    let pre = "let z = x * 37 + y + 11; let a = (z | y) * 3 + (z & y) * 3;";
    for (tail, expected) in [
        (
            "extract<7,1>(a - z * 3 - y * 3 + (x & 31) + 128)",
            Some(true),
        ),
        (
            "extract<7,1>(a - z * 3 - y * 3 + (x & 31) + 96)",
            Some(false),
        ),
        ("extract<7,1>(a - z * 3 - y * 3 + (x & 31) + 97)", None),
        ("extract<7,1>(a - z * 3 - y * 3 - (x & 31) + 30)", None),
        (
            "extract<2,5>(a + (x & 7)) == extract<2,5>(z * 3 + y * 3 + (x & 7) + 128)",
            Some(true),
        ),
        (
            "extract<2,5>(a + (x & 7)) == extract<2,5>(z * 3 + y * 3 + (x & 7) + 1)",
            None,
        ),
    ] {
        let goal = cx.parse(&format!("{pre} {tail}"), &opts)?;
        let out = pass.simplify(&mut cx, goal)?.expr;
        if let Some(value) = expected {
            assert_eq!(out, cx.bool(value)?, "{tail} -> {}", cx.display(out));
        }
        roots.extend([goal, out]);
    }
    let reference = Canonical::new(&mut cx, &roots);
    for x in 0..=255 {
        for y in [0, 1, 7, 128, 255] {
            let env = [
                ("x".into(), BitVec::from_u64(Width::W8, x)?),
                ("y".into(), BitVec::from_u64(Width::W8, y)?),
            ];
            for pair in reference.eval(&env, &[]).as_chunks::<2>().0 {
                assert_eq!(pair[0], pair[1], "x={x} y={y}");
            }
        }
    }
    for w in [64, 128, 257, 512] {
        let opts = ParseOptions::width(Width::new(w)?);
        let mut cx = Context::new();
        let root = cx.parse(
            &format!("{pre} extract<63,1>(a - z * 3 - y * 3 + (x & 31) + 0x8000000000000000)"),
            &opts,
        )?;
        assert_eq!(pass.simplify(&mut cx, root)?.expr, cx.bool(true)?);
    }
    Ok(())
}

#[test]
fn weighted_rotations_share_only_nonwrapping_columns() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let mut roots = Vec::new();
    for (shift, mask, k, v, expected) in [(">>u 5", 7, 16, 8, 35), ("<< 3", 248, 1, 2, 8)] {
        for (rotation, observed) in [
            ("rotl(x, 3)", mask),
            ("rotr(x, 5)", mask),
            ("rotl(x, 4)", mask),
            ("rotl(x, 3)", 255),
        ] {
            let src = format!(
                "let s = x {shift}; ({rotation} & {observed}) * 3 + (s | {k}) * 5 - (s ^ {v}) * 8 + 19 == {expected}"
            );
            let root = cx.parse(&src, &opts)?;
            let out = pass.simplify(&mut cx, root)?.expr;
            if observed == mask && rotation != "rotl(x, 4)" {
                assert_eq!(out, cx.bool(true)?, "{src} -> {}", cx.display(out));
            }
            roots.extend([root, out]);
        }
    }
    let reference = Canonical::new(&mut cx, &roots);
    for x in 0..=255 {
        let env = [("x".into(), BitVec::from_u64(Width::W8, x)?)];
        for pair in reference.eval(&env, &[]).as_chunks::<2>().0 {
            assert_eq!(pair[0], pair[1], "x={x}");
        }
    }
    Ok(())
}
