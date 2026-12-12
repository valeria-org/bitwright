//! SWAR zero-byte queries and the distinction between an existence test
//! and the individual flags of a subtraction that borrows between bytes.

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BitVec, Context, Error, ParseOptions, SymbolKey, Width};

fn compares() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("zero-byte tests", vec![Phase::Compares]))
        .build()
        .unwrap()
}

#[test]
fn borrowed_flag_is_a_prefix_test_not_a_byte_test() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W16);
    let mut roots = vec![];
    for (test, expected) in [
        ("extract<15,1>(f)", "x <u 257"),
        ("f & 0x8000 == 0", "257 <=u x"),
        ("f & 0x8080 == 0x8080", "x & 0xfeff == 0"),
        ("f & 0x8080 != 0x8080", "x & 0xfeff != 0"),
    ] {
        let expr = format!("let f = (x:16 - 257) & ~x; {test}");
        let root = cx.parse(&expr, &opts)?;
        let reduced = pass.simplify(&mut cx, root)?.expr;
        assert_ne!(root, reduced, "{test}");
        roots.extend([root, reduced, cx.parse(expected, &opts)?]);
    }
    // At 0x0100 both flags are set despite the nonzero high byte.
    for value in 0..=u16::MAX {
        let env = [(
            SymbolKey::from("x"),
            BitVec::from_u64(Width::W16, u64::from(value))?,
        )];
        let vals = cx.eval(&roots, &env[..])?;
        for triple in vals.as_chunks::<3>().0 {
            assert_eq!(triple[0], triple[1], "{value:04x}");
            assert_eq!(triple[0], triple[2], "{value:04x}");
        }
    }
    Ok(())
}

#[test]
fn complete_search_and_complement_fold_at_every_limb() -> Result<(), Error> {
    let pass = compares();
    for bits in [32, 64, 128, 512] {
        let w = Width::new(bits)?;
        let opts = ParseOptions::width(w);
        for (cmp, join, byte) in [("==", " | ", 0u8), ("!=", " & ", 0x5a)] {
            let mut cx = Context::new();
            let expression = (0..bits / 8)
                .map(|i| format!("(extract<{},8>(x:{bits}) {cmp} {byte})", i * 8))
                .collect::<Vec<_>>()
                .join(join);
            let root = cx.parse(&expression, &opts)?;
            let reduced = pass.simplify(&mut cx, root)?.expr;
            assert!(
                cx.post_order(&[reduced])?.len() < cx.post_order(&[root])?.len(),
                "{bits} bits: {}",
                cx.display(reduced)
            );
            for lane in 0..=bits / 8 {
                let mut words = [0x0101_0101_0101_0101; 8];
                if lane < bits / 8 {
                    let at = usize::from(lane / 8);
                    words[at] ^= u64::from(1 ^ byte) << (lane % 8 * 8);
                }
                let env = [(SymbolKey::from("x"), BitVec::wrapping_from_limbs(w, &words))];
                let vals = cx.eval(&[root, reduced], &env[..])?;
                assert_eq!(vals[0], vals[1], "{bits} bits, byte {lane}");
                assert_eq!(vals[0].is_zero(), (lane == bits / 8) == (byte == 0));
            }
        }
    }
    Ok(())
}

#[test]
fn any_zero_uses_only_the_undecided_byte() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    for (word, answer) in [
        ("v:64 & 0x00ffffffffffffff", Some(true)),
        ("v:64 | 0x0101010101010101", Some(false)),
        ("v:64 | 0x0101010101000101", None),
    ] {
        let expr =
            format!("let x = {word}; (x - 0x0101010101010101) & ~x & 0x8080808080808080 != 0");
        let root = cx.parse(&expr, &opts)?;
        let reduced = pass.simplify(&mut cx, root)?.expr;
        assert_ne!(root, reduced);
        if let Some(value) = answer {
            assert_eq!(reduced, cx.bool(value)?);
        }
        for val in [0, 1, 0x010000, 0xff0000, u64::MAX] {
            let env = [(SymbolKey::from("v"), BitVec::from_u64(Width::W64, val)?)];
            let vals = cx.eval(&[root, reduced], &env[..])?;
            assert_eq!(vals[0], vals[1]);
        }
    }
    Ok(())
}

#[test]
fn broadcast_and_nonbroadcast_sources() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let pattern = |v| {
        format!(
            "let x = {v} * 0x0101010101010101; (x - 0x0101010101010101) & ~x & 0x8080808080808080 != 0"
        )
    };
    let broadcast = cx.parse(&pattern("zext<64>(b:8)"), &opts)?;
    let reduced = pass.simplify(&mut cx, broadcast)?.expr;
    assert_eq!(reduced, cx.parse("b:8 == 0", &opts)?);
    let product = cx.parse(&pattern("v:64"), &opts)?;
    let out = pass.simplify(&mut cx, product)?.expr;
    for v in [0, 1, 255, 256, 511, u64::MAX] {
        let env = [(SymbolKey::from("v"), BitVec::from_u64(Width::W64, v)?)];
        let vals = cx.eval(&[product, out], &env[..])?;
        assert_eq!(vals[0], vals[1], "{v}");
        if v == 256 {
            assert!(vals[1].is_ones());
        }
    }
    Ok(())
}
