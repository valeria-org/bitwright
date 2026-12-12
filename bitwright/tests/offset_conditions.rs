//! Weighted sums of overflow flags for different offsets of the same word.

mod common;

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BitVec, Context, ParseOptions, Width};
use common::Canonical;

fn linear() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("linear", vec![Phase::Linear]))
        .build()
        .unwrap()
}

/// Check all inputs, including the endpoints of every cyclic interval, with
/// the bit-serial evaluator. A wrong threshold may differ at just one point.
fn check(engine: &Engine, src: &str, constant: Option<u64>) {
    let mut cx = Context::new();
    let e = cx.parse(src, &ParseOptions::width(Width::W8)).unwrap();
    let out = engine.simplify(&mut cx, e).unwrap().expr;
    let evaluator = Canonical::new(&mut cx, &[e, out]);
    for x in 0..256 {
        let value = BitVec::wrapping_from_u64(Width::W8, x);
        let v = evaluator.eval(&[("x".into(), value)], &[]);
        assert_eq!(v[0], v[1], "{src} at {x} became {}", cx.display(out));
    }
    if let Some(k) = constant {
        assert_eq!(
            out,
            cx.constant(&BitVec::wrapping_from_u64(cx.width(out).unwrap(), k))
                .unwrap(),
            "{src} became {}",
            cx.display(out)
        );
    } else {
        assert!(cx.post_order(&[out]).unwrap().len() > 1, "{src}");
    }
}

#[test]
fn weighted_offsets_cancel() {
    for engine in [linear(), Engine::standard()] {
        for src in [
            "zext<8>(x + 23 <u x + 71) + zext<8>(x + 71 <u 23) + zext<8>(x <u 233) - zext<8>(x <u 208)",
            "zext<8>(x + 23 <s x + 71) + zext<8>(x + 71 <s 151) + zext<8>(x <u 105) - zext<8>(x <u 80)",
            "zext<8>(x + 23 <u x + 71) - sext<8>(x + 71 <u 23) + zext<8>(x <u 233) - zext<8>(x <u 208)",
            "zext<8>(x <u 63) + zext<8>(x == 63) + zext<8>(64 <=u x)",
            "zext<8>(~(x + 71 <=s x + 23)) + zext<8>(~(151 <=s x + 71)) + zext<8>(~(104 <u x)) - zext<8>(~(79 <u x))",
            "zext<8>(x <=u 62) + zext<8>(~(x != 63)) + zext<8>(63 <u x)",
        ] {
            check(&engine, src, Some(1));
        }
        check(
            &engine,
            "select(x + 23 <u x + 71, 13:16, 6:16) + zext<16>(x + 71 <u 23) * 7 + zext<16>(x <u 233) * 7 - zext<16>(x <u 208) * 7",
            Some(13),
        );
    }
}

#[test]
fn distinct_thresholds_do_not_cancel() {
    for src in [
        "zext<8>(x + 23 <u x + 71) + zext<8>(x + 71 <u 23) + zext<8>(x <u 233) - zext<8>(x <u 209)",
        "zext<8>(x + 23 <s x + 71) + zext<8>(x + 71 <u 23) + zext<8>(x <u 233) - zext<8>(x <u 208)",
        "zext<8>(x + 23 <u x + 71) + zext<8>(x + 71 <u 23) + zext<8>(x <u 233) - zext<8>(x <u 208) * 2",
    ] {
        check(&linear(), src, None);
    }
}

#[test]
fn wide_offsets_in_narrow_sums_preserve_distinct_bases() {
    let engine = linear();
    for bits in [129, 257, 512] {
        let w = Width::new(bits).unwrap();
        let mut cx = Context::new();
        for last in ["x", "y"] {
            let src = format!(
                "zext<13>(x + 23 <u x + 71) + zext<13>(x + 71 <u 23) + \
                 zext<13>(x <u -23) - zext<13>({last} <u -48)"
            );
            let e = cx.parse(&src, &ParseOptions::width(w)).unwrap();
            let out = engine.simplify(&mut cx, e).unwrap().expr;
            let one = cx.one(Width::new(13).unwrap()).unwrap();
            assert_eq!(out == one, last == "x", "{bits}: {}", cx.display(out));
            let reference = Canonical::new(&mut cx, &[e, out, one]);
            for (x, y) in [
                (BitVec::zero(w), BitVec::ones(w)),
                (BitVec::ones(w), BitVec::zero(w)),
            ] {
                let v = reference.eval(&[("x".into(), x), ("y".into(), y)], &[]);
                assert_eq!(v[0], v[1]);
                assert_eq!(v[0] == v[2], last == "x");
            }
        }
    }
}
