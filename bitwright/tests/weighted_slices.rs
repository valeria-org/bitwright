//! Weighted columns can cancel matching fields across different cast
//! shapes. Check both the rule and close misses with a bit-serial evaluator.
mod common;

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BitVec, Context, Error, ParseOptions, Width};
use common::{Canonical, Rng};

fn compares() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("columns", vec![Phase::Compares]))
        .build()
        .unwrap()
}

#[test]
fn shifted_coefficients_keep_the_low_bits_and_bias() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let mut roots = Vec::new();
    // t and u are disjoint only if the low nibble of the bias is zero.
    // The rebasing of x*k onto t also requires 16 to divide k.
    for (bias, k, shift, valid) in [
        (48, 48, 4, true),
        (48, 40, 4, false),
        (49, 48, 4, false),
        (48, 48, 3, false),
        (48, 48, 5, true),
    ] {
        let src = format!(
            "let t = (x << 4) + {bias}; let u = y >>u {shift}; \
             (t | u) * 5 - (t ^ u) * 2 + (t & u) * 11 - x * {k} - u * 3 == {}",
            3 * bias
        );
        let goal = cx.parse(&src, &opts)?;
        let out = pass.simplify(&mut cx, goal)?.expr;
        if valid {
            assert_eq!(out, cx.bool(true)?, "{src} -> {}", cx.display(out));
        }
        roots.extend([goal, out]);
    }
    let reference = Canonical::new(&mut cx, &roots);
    for x in 0..=255 {
        for high in 0..32 {
            let env = [
                ("x".into(), BitVec::from_u64(Width::W8, x)?),
                ("y".into(), BitVec::from_u64(Width::W8, high << 3)?),
            ];
            for pair in reference.eval(&env, &[]).as_chunks::<2>().0 {
                assert_eq!(pair[0], pair[1], "x={x} y={high}<<3");
            }
        }
    }
    Ok(())
}

#[test]
fn cancellation_requires_matching_offsets_signs_and_carries() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let mut roots = Vec::new();
    let pre = "let r = rotl(x, 4); let u = x >>u 4; \
               let a = (r | u) * 5 - (r ^ u) * 2 + (r & u) * 4; \
               let b = u * 9; let p = a >>u 1; let q = extract<1,3>(b); \
               let v = trunc<3>(y);";
    // a and b agree through bit 3. Their higher bits can differ.
    for (lhs, rhs, cancels) in [
        ("(z + p) & 7", "zext<8>(v + q)", true),
        ("(z - p) & 7", "zext<8>(v - q)", true),
        ("(p - z) & 7", "zext<8>(q - v)", true),
        ("(p - z) & 7", "zext<8>(v - q)", false),
        ("(z + p) & 7", "zext<8>(v + extract<2,3>(b))", false),
        ("(z + p) & 7", "zext<8>(v + extract<1,3>(b + 1))", false),
        ("(z + p) & 5", "zext<8>(v + q)", false),
        ("(z + p) & 15", "zext<8>(v + q)", false),
    ] {
        for op in ["==", "!="] {
            let src = format!("{pre} {lhs} {op} {rhs}");
            let goal = cx.parse(&src, &opts)?;
            let out = pass.simplify(&mut cx, goal)?.expr;
            if cancels {
                let expected = cx.parse(&format!("trunc<3>(z) {op} trunc<3>(y)"), &opts)?;
                let expected = pass.simplify(&mut cx, expected)?.expr;
                assert_eq!(out, expected, "{src} -> {}", cx.display(out));
            }
            roots.extend([goal, out]);
        }
    }
    let reference = Canonical::new(&mut cx, &roots);
    for x in 0..=255 {
        for y in 0..8 {
            for z in [y, (y + 3) & 7, y + 8] {
                let env = [
                    ("x".into(), BitVec::from_u64(Width::W8, x)?),
                    ("y".into(), BitVec::from_u64(Width::W8, y)?),
                    ("z".into(), BitVec::from_u64(Width::W8, z)?),
                ];
                for pair in reference.eval(&env, &[]).as_chunks::<2>().0 {
                    assert_eq!(pair[0], pair[1], "x={x} y={y} z={z}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn wide_sources_clip_rotations_to_the_observed_limb() -> Result<(), Error> {
    let pass = compares();
    let mut rng = Rng(0x75ee_daa8);
    for bits in [17u16, 63, 64, 65, 128, 257, 512] {
        let w = Width::new(bits)?;
        let opts = ParseOptions::width(w);
        let mut cx = Context::new();
        let mut roots = Vec::new();
        let mut sources = vec![
            (format!("rotr(x, {})", bits + 4), "x >>u 4".to_owned(), true),
            (
                "rotr(x, 4)".to_owned(),
                format!("x >>u {}", bits + 4),
                false,
            ),
        ];
        if bits > 64 {
            sources.extend([
                (
                    "rotr(x, 4)".into(),
                    "x >>u 0x10000000000000004".into(),
                    false,
                ),
                (
                    "rotr(x, 0x10000000000000004)".into(),
                    "x >>u 4".into(),
                    false,
                ),
                ("rotl(x, 64)".into(), "x << 64".into(), false),
            ]);
        }
        for (rotation, shift, same_low_bits) in sources {
            for d in [1, 61, 62] {
                if d + 3 > bits {
                    continue;
                }
                // Only rotations reduce their counts modulo the width.
                // The true identity uses the unwrapped bits of r.
                let src = format!(
                    "let r = {rotation}; let u = {shift}; \
                     let a = (r | u) * 5 - (r ^ u) * 2 + (r & u) * 4; \
                     (z + (a >>u {d})) & 7 == zext<{bits}>(trunc<3>(y) + extract<{d},3>(u * 9))"
                );
                let goal = cx.parse(&src, &opts)?;
                let out = pass.simplify(&mut cx, goal)?.expr;
                if same_low_bits && d + 3 <= 64 && d + 3 <= bits - 4 {
                    let expected = cx.parse("trunc<3>(z) == trunc<3>(y)", &opts)?;
                    let expected = pass.simplify(&mut cx, expected)?.expr;
                    assert_eq!(out, expected, "{src} at {bits} -> {}", cx.display(out));
                }
                roots.extend([goal, out]);
            }
        }
        let reference = Canonical::new(&mut cx, &roots);
        for i in 0..64 {
            let x = rng.biased(w);
            let y = rng.biased(w);
            let z = if i % 2 == 0 { y } else { rng.biased(w) };
            let env = [("x".into(), x), ("y".into(), y), ("z".into(), z)];
            for pair in reference.eval(&env, &[]).as_chunks::<2>().0 {
                assert_eq!(pair[0], pair[1], "width {bits}, input {i}");
            }
        }
    }
    Ok(())
}
