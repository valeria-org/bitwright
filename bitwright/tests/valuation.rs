//! Exact trailing-zero observations. Check against the independent bit-serial evaluator.
mod common;

use bitwright::engine::{End, Engine, Phase, Run, Strategy};
use bitwright::{BitVec, Bounded, Context, Error, ParseOptions, SymbolKey, Width};
use common::Canonical;

fn compares() -> Engine {
    Engine::builder()
        .strategy(Strategy::new("valuation", vec![Phase::Compares]))
        .build()
        .unwrap()
}

fn reduces(e: &Engine, bits: u16, src: &str, dst: &str) -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::new(bits)?);
    let src = src.replace('W', &bits.to_string());
    let p = cx.parse(&src, &opts)?;
    let q = cx.parse(dst, &opts)?;
    let out = e.simplify(&mut cx, p)?;
    assert_eq!(out.end, End::Completed);
    assert!(out.relies_on.is_none());
    assert_eq!(
        out.expr,
        q,
        "W={bits} {src} -> {}, expected {dst}",
        cx.display(out.expr)
    );
    Ok(())
}

#[test]
fn first_differing_bit_and_joint_zero_prefix() -> Result<(), Error> {
    let e = compares();
    for w in [1, 2, 3, 8, 63, 64, 65, 127, 256, 512] {
        for (src, dst) in [
            ("ctz((x+z)^(z+y))", "ctz(x^y)"),
            ("ctz((z-x)-(z-y))", "ctz(x^y)"),
            ("ctz((x-z)^(y-z))", "ctz(x^y)"),
            ("ctz((x^z)-(z^y))", "ctz(x^y)"),
            ("ctz((~x)^(~y))", "ctz(x^y)"),
            ("ctz((-x)^(-y))", "ctz(x^y)"),
            ("ctz((x*(z|1))^(y*(z|1)))", "ctz(x^y)"),
            ("ctz(-x)", "ctz(x)"),
            ("ctz((x+z*y)|y)", "ctz(x|y)"),
            ("ctz(((y<<z)-x)|y)", "ctz(x|y)"),
            ("ctz((x^y)|y)", "ctz(x|y)"),
            ("ctz(x-y)!=ctz(y^x)", "0:1"),
        ] {
            reduces(&e, w, src, dst)?;
        }
    }
    Ok(())
}

#[test]
fn clipping_products_and_shift_amounts() -> Result<(), Error> {
    for e in [compares(), Engine::standard()] {
        for w in [3, 8, 31, 64, 127, 256, 512] {
            reduces(&e, w, "ctz((x+z)^(y+z))", "ctz(x^y)")?;
            reduces(&e, w, "ctz(x*y)==umin(ctz(x)+ctz(y),W)", "1:1")?;
        }
    }
    let e = compares();
    for w in [1, 2, 3, 7, 64, 65, 512] {
        reduces(&e, w, "ctz(x<<z)==ctz(x)+umin(z,W-ctz(x))", "1:1")?;
    }
    for w in [3, 4, 8, 63, 64, 128, 512] {
        for src in [
            "umin(W,ctz(-x)+ctz(y))!=ctz(-(x*y))",
            "umin(W,ctz(x)+ctz(x))!=ctz(x*x)",
            "ctz(x<<z)!=umin(W,ctz(x)+umin(W,z))",
            "ctz(x<<urem(z,W))!=umin(ctz(x)+urem(z,W),W)",
            "ctz(x<<(z&1))!=umin(ctz(x)+(z&1),W)",
            "ctz((x*y)*z)!=umin(ctz(y)+umin(W,ctz(x)+ctz(z)),W)",
        ] {
            reduces(&e, w, src, "0:1")?;
        }
    }
    Ok(())
}

#[test]
fn exhaustive_small_words_include_wrap_and_singular_maps() -> Result<(), Error> {
    let e = compares();
    for bits in 1..=4 {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let mut roots = vec![];
        let cases = [
            "ctz((x+z)^(y+z))",
            "ctz((x+z)^(y-z))",
            "ctz((x-z)^(z-y))",
            "ctz((x*(z|1))-(y*(z|1)))",
            "ctz((x*z)^(y*z))",
            "ctz((x<<z)^(y<<z))",
            "ctz((x+z*y)|y)",
            "ctz(((y<<z)-x)|y)",
            "ctz((x^y)|y)",
            "ctz((x^y)^(x+y))",
            "ctz((x^y)|(x+y))",
            "ctz(x*y)==umin(ctz(x)+ctz(y),W)",
            "ctz(x*y)==umax(ctz(x)+ctz(y),W)",
            "ctz(x*y)==smin(ctz(x)+ctz(y),W)",
            "ctz(x*y*z)==umin(ctz(x)+ctz(y)+ctz(z),W)",
            "ctz(x*x)==umin(ctz(x)+ctz(x),W)",
            "ctz(x<<z)==umin(ctz(x)+z,W)",
            "ctz(x<<z)==umin(ctz(x)+umin(z,W),W)",
            "ctz(x<<z)==ctz(x)+umin(z,W-ctz(x))",
            "ctz(x<<z)==ctz(x)+umin(z,W-ctz(y))",
            "ctz(x<<z)==umin(ctz(x)+ctz(z),W)",
            "ctz(x<<urem(z,W))==umin(ctz(x)+urem(z,W),W)",
        ];
        for src in cases {
            let p = cx.parse(&src.replace('W', &bits.to_string()), &opts)?;
            roots.extend([p, e.simplify(&mut cx, p)?.expr]);
        }
        let oracle = Canonical::new(&mut cx, &roots);
        let values = (0..1 << bits)
            .map(|k| BitVec::from_u64(w, k))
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
fn retaining_the_xor_rechecks_shared_cost_after_a_memo_hit() -> Result<(), Error> {
    for e in [compares(), Engine::standard()] {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W64);
        let diff = cx.parse("(x+z)^(y+z)", &opts)?;
        let count = cx.ctz(diff)?;
        let solo = cx.parse("ctz(x^y)", &opts)?;
        assert_eq!(e.simplify(&mut cx, count)?.expr, solo);
        for roots in [[count, diff], [diff, count]] {
            let Bounded::Exact(before) = cx.dag_size(&roots, u32::MAX)? else {
                unreachable!()
            };
            let run = e.run(&mut cx, &roots, Run::default())?;
            let after = run.roots.iter().map(|r| r.expr).collect::<Vec<_>>();
            let Bounded::Exact(after) = cx.dag_size(&after, u32::MAX)? else {
                unreachable!()
            };
            assert!(after <= before);
            assert_eq!(e.simplify(&mut cx, count)?.expr, solo);
        }
    }
    Ok(())
}

#[test]
fn opaque_readers_keep_the_observed_count() -> Result<(), Error> {
    let registry = common::registry();
    let mix = registry.id(common::ExtKind::Mix.name()).unwrap();
    let e = compares();
    let mut cx = common::ext_context(&registry);
    let p = cx.parse("ctz((x+z)^(y+z))", &ParseOptions::width(Width::W8))?;
    let reader = cx.ext_output(mix, 0, &[p])?;
    let packed = cx.concat(p, reader)?;
    assert!(e.simplify(&mut cx, p)?.changed);
    assert_eq!(e.simplify(&mut cx, packed)?.expr, packed);
    let out = e.run(&mut cx, &[p, reader], Run::default())?;
    assert_eq!(out.roots[0].expr, p);
    assert_eq!(out.roots[1].expr, reader);
    assert!(e.simplify(&mut cx, p)?.changed);
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn count_proofs_fit_the_small_predicate_trial() -> Result<(), Error> {
    use bitwright::engine::Budget;
    use bitwright::prove::{Config, Outcome, Question};

    let cfg = Config::default()
        .with_strict(true)
        .with_simplify_budget(Budget::fuel(4096))
        .with_max_nodes(1)
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_samples(0)
        .with_enumeration_work(0)
        .with_algebra_work(0)
        .with_escalation(false);
    for src in [
        "ctz((x+z)^(y+z))==ctz(x^y)",
        "ctz(x*y)==umin(ctz(x)+ctz(y),64)",
        "ctz(x<<z)==ctz(x)+umin(z,64-ctz(x))",
        "ctz((x^y)|y)==ctz(x|y)",
    ] {
        let mut cx = Context::new();
        let p = cx.parse(src, &ParseOptions::width(Width::W64))?;
        let mut q = Question::valid(&mut cx, p, &cfg)?;
        assert!(matches!(
            q.solve(&mut cx, cfg.limits())?,
            Outcome::Proved(None)
        ));
        assert!(q.stats().simplification.decided, "{src}");
    }
    Ok(())
}
