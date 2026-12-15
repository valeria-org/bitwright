//! Count identities checked against the separate bit-serial evaluator.
mod common;

use bitwright::engine::{End, Engine, Phase, Strategy};
use bitwright::{BitVec, Context, Error, ParseOptions, SymbolKey, Width};
use common::Canonical;

fn compares() -> Engine {
    Engine::builder()
        .strategy(Strategy::new("count pairing", vec![Phase::Compares]))
        .build()
        .unwrap()
}

fn reduces(e: &Engine, bits: u16, src: &str, target: &str) -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::new(bits)?);
    let input = cx.parse(src, &opts)?;
    let result = e.simplify(&mut cx, input)?;
    assert_eq!(result.end, End::Completed);
    assert!(result.relies_on.is_none());
    let expected = cx.parse(target, &opts)?;
    assert_eq!(
        result.expr,
        expected,
        "W={bits} {src} -> {}, expected {target}",
        cx.display(result.expr)
    );
    Ok(())
}

#[test]
fn count_parity_at_arbitrary_widths() -> Result<(), Error> {
    let e = compares();
    for w in [
        1, 2, 3, 7, 8, 11, 16, 31, 32, 63, 64, 65, 127, 255, 256, 511, 512,
    ] {
        reduces(&e, w, "popcnt(x ^ rotl(x,y)) & 1", "0")?;
        reduces(&e, w, "trunc<1>(popcnt(rotr(x,x+y) ^ x))", "0:1")?;
        if w > 1 {
            reduces(&e, w, "popcnt(~x ^ rotl(~x,y)) & 1", "0")?;
            reduces(
                &e,
                w,
                "popcnt(~x ^ rotl(x,x^y)) & 1",
                if w % 2 == 0 { "0" } else { "1" },
            )?;
        }
    }
    for e in [Engine::standard(), Engine::deobfuscate()] {
        for w in [7, 32, 64, 127] {
            reduces(&e, w, "popcnt(x ^ rotl(x,y)) & 1", "0")?;
        }
    }
    Ok(())
}

#[test]
fn partial_moves_and_their_transposes() -> Result<(), Error> {
    let e = compares();
    for w in [3, 8, 17, 64, 127, 512] {
        for src in [
            "popcnt(rotl(x,x^y)&y) == popcnt(x & rotr(y,x^y))",
            "popcnt(x&rotr(y,1)) == popcnt(y&rotl(x,1))",
            "popcnt((x << z)&y) <=s popcnt((y >>u z)&x)",
            "popcnt(pext(x,x^y)&y) == popcnt(x&pdep(y,x^y))",
            "popcnt(pdep(x,x|y)&y) == popcnt(x&pext(y,x|y))",
            "popcnt(x&bitrev(y)) == popcnt(bitrev(x)&y)",
        ] {
            reduces(&e, w, src, "1:1")?;
        }
        reduces(&e, w, "popcnt((rotl(x,z)&y) ^ (x&rotr(y,z))) & 1", "0")?;
        reduces(
            &e,
            w,
            "trunc<1>(popcnt((pext(x,z)&y) ^ (x&pdep(y,z))))",
            "0:1",
        )?;
    }
    reduces(
        &e,
        2,
        "popcnt(rotl(x,z)&y) <=s popcnt(x & rotr(y,z))",
        "1:1",
    )?;
    reduces(
        &e,
        64,
        "zext<64>(popcnt(trunc<9>(x)&y:9))==popcnt(x&zext<64>(y:9))",
        "1:1",
    )?;
    reduces(&e, 64, "popcnt(x&bswap(y)) != popcnt(y&bswap(x))", "0:1")?;
    reduces(
        &e,
        64,
        "zext<64>(popcnt(extract<7,9>(x)&y:9))==popcnt(x&(zext<64>(y:9)<<7))",
        "1:1",
    )?;
    reduces(
        &e,
        64,
        "popcnt(zext<64>(extract<55,9>(x)&y:9)^(x&concat(y:9,0:55)))&1",
        "0",
    )?;
    Ok(())
}

#[test]
fn count_balance_requires_exact_operands() -> Result<(), Error> {
    let e = compares();
    for w in [2, 3, 7, 16, 64, 127, 512] {
        for (src, target) in [
            ("popcnt(x+y)==popcnt(x)+popcnt(y)", "(x&y)==0"),
            ("popcnt(y)!=popcnt(x+y)-popcnt(x)", "(x&y)!=0"),
            ("popcnt(x)==popcnt(y)+popcnt(x-y)", "(x&y)==y"),
            ("popcnt(x-y)!=popcnt(x)-popcnt(y)", "(x&y)!=y"),
        ] {
            reduces(&e, w, src, target)?;
        }
    }
    reduces(
        &e,
        8,
        "zext<16>(popcnt(x+y))==sext<16>(popcnt(x))+zext<16>(popcnt(y))",
        "(x&y)==0",
    )?;
    Ok(())
}

#[test]
fn check_pairings_and_near_misses_bit_by_bit() -> Result<(), Error> {
    let e = compares();
    for bits in 1..=4 {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let mut roots = vec![];
        let cases = [
            "popcnt(x^rotl(x,z)) & 1",
            "popcnt(~x ^ rotl(~x,y)) & 1",
            "popcnt(~(x^rotr(x,x+y))) & 1",
            "popcnt((rotl(x,z)&y)^(x&rotr(y,z))) & 1",
            "popcnt((x<<z)&y)==popcnt(x&(y>>u z))",
            "popcnt(pext(x,x^y)&y)==popcnt(x&pdep(y,x^y))",
            "popcnt(x+y)==popcnt(x)+popcnt(y)",
            "popcnt(y)!=popcnt(x)-popcnt(x-y)",
            "popcnt(x^(x<<z)) & 1",
            "popcnt(rotl(x,z)&y)==popcnt(x&rotl(y,z))",
            "popcnt((x<<z)&y)==popcnt(x&(y>>s z))",
            "popcnt(pext(x,z)&y)==popcnt(x&pdep(y,z^1))",
            "popcnt(x+y)==popcnt(x)+popcnt(z)",
            "popcnt(x)==popcnt(y-x)+popcnt(y)",
            "popcnt(x)-popcnt(y)<u popcnt(x-y)",
            "trunc<1>(popcnt(x+y))==trunc<1>(popcnt(x)+popcnt(y))",
            "sext<8>(popcnt(x+y))==sext<8>(popcnt(x))+sext<8>(popcnt(y))",
        ];
        for src in cases {
            let input = cx.parse(src, &opts)?;
            let result = e.simplify(&mut cx, input)?;
            assert!(result.relies_on.is_none());
            roots.extend([input, result.expr]);
        }
        let oracle = Canonical::new(&mut cx, &roots);
        let values = (0..1 << bits)
            .map(|v| BitVec::from_u64(w, v))
            .collect::<Result<Vec<_>, _>>()?;
        for x in &values {
            for y in &values {
                for z in &values {
                    let env = [
                        (SymbolKey::from("x"), *x),
                        (SymbolKey::from("y"), *y),
                        (SymbolKey::from("z"), *z),
                    ];
                    for (src, pair) in cases.iter().zip(oracle.eval(&env, &[]).as_chunks::<2>().0) {
                        assert_eq!(pair[0], pair[1], "W={bits} {src} at {env:?}");
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn parity_and_placement_do_not_erase_extra_bits() -> Result<(), Error> {
    let e = compares();
    for (src, x, y, ybits) in [
        ("popcnt(x^rotl(x,1))&3", 1, 1, 8),
        ("popcnt((extract<1,2>(x)&y:2)^trunc<2>(x))&1", 1, 3, 2),
        (
            "popcnt(zext<8>(extract<1,2>(x)&y:2) ^ (x&(zext<8>(y:2)<<2)))&1",
            2,
            1,
            2,
        ),
        (
            "popcnt(zext<8>(trunc<2>(x)&y:2) ^ (x&sext<8>(y:2)))&1",
            128,
            2,
            2,
        ),
    ] {
        let mut cx = Context::new();
        let a = cx.parse(src, &ParseOptions::width(Width::W8))?;
        let out = e.simplify(&mut cx, a)?.expr;
        let yw = Width::new(ybits)?;
        let env = [
            (SymbolKey::from("x"), BitVec::from_u64(Width::W8, x)?),
            (SymbolKey::from("y"), BitVec::from_u64(yw, y)?),
        ];
        let values = Canonical::new(&mut cx, &[a, out]).eval(&env, &[]);
        assert!(values[0].to_limbs().iter().any(|&v| v != 0), "{src}");
        assert_eq!(values[0], values[1], "{src}");
    }
    Ok(())
}

#[test]
fn count_folds_respect_host_vetoes() -> Result<(), Error> {
    use bitwright::Expr;
    use bitwright::engine::{Hooks, Run};
    struct Veto;
    impl Hooks for Veto {
        fn fold_known(&self, _: &Context, _: Expr) -> bool {
            false
        }
    }
    let e = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    for src in [
        "popcnt(x^rotl(x,y)) & 1",
        "popcnt(pext(x,z)&y)==popcnt(x&pdep(y,z))",
    ] {
        let a = cx.parse(src, &opts)?;
        let answer = e.run(&mut cx, &[a], Run::default().with_hooks(&Veto))?;
        assert_eq!(answer.roots[0].expr, a);
        assert_ne!(e.simplify(&mut cx, a)?.expr, a);
    }
    Ok(())
}

#[test]
fn opaque_readers_retain_parity_after_a_memo_hit() -> Result<(), Error> {
    let registry = common::registry();
    let mix = registry.id(common::ExtKind::Mix.name()).unwrap();
    let e = compares();
    for (width, src) in [
        (Width::W8, "popcnt(x^rotl(x,z))&1"),
        (Width::W8, "trunc<1>(popcnt(x^rotl(x,z)))"),
    ] {
        let mut cx = common::ext_context(&registry);
        let p = cx.parse(src, &ParseOptions::width(width))?;
        let reader = cx.ext_output(mix, 0, &[p])?;
        assert!(e.simplify(&mut cx, p)?.changed);
        let out = e.run(&mut cx, &[p, reader], bitwright::engine::Run::default())?;
        assert_eq!(out.roots[0].expr, p);
        assert_eq!(out.roots[1].expr, reader);
    }
    Ok(())
}
