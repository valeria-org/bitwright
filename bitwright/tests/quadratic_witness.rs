//! A second predicate can supply factors or low roots of a quadratic.
//! None of these proofs should require expanding a search circuit.
#![cfg(feature = "prove")]

use bitwright::engine::Budget;
use bitwright::prove::{Config, Outcome, Question};
use bitwright::{BitVec, Context, Error, Expr, ParseOptions, SymbolKey, Width};

fn limited() -> Config {
    Config::default()
        .with_strict(true)
        .with_max_nodes(1)
        .with_samples(0)
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_enumeration_work(0)
        .with_algebra_work(0)
        .with_escalation(false)
}

fn prove(cx: &mut Context, a: Expr, b: Expr) -> Result<(), Error> {
    let cfg = limited().with_simplify_budget(Budget::default().with_new_nodes(0));
    let mut q = Question::equal(cx, a, b, &cfg)?;
    let result = q.solve(cx, cfg.limits())?;
    assert!(
        matches!(result, Outcome::Proved(None)),
        "{} versus {}: {result:?}",
        cx.display(a),
        cx.display(b)
    );
    let s = q.stats();
    assert!(s.simplification.decided);
    assert_eq!((s.nodes, s.searches, s.propagations), (0, 0, 0));
    assert_eq!(s.simplification.spent.new_nodes, 0);
    Ok(())
}

#[test]
fn scaled_products_roots_and_correlated_inputs() -> Result<(), Error> {
    for bits in [8, 17, 64, 65, 127, 257, 512] {
        let w = Width::new(bits)?;
        let p = bits.div_ceil(2);
        let k = bits - 2;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        // (x-2*y+5)*(3*x+y-7).
        let poly = "3*x*x-5*x*y-2*y*y+8*x+19*y-35";
        let sum = "ctz(x-2*y+5)+ctz(3*x+y-7)";
        let pair = format!("(trunc<{k}>(3*x-6*y)==3)|(trunc<{k}>(x-2*y)==5)");
        for (lhs, rhs) in [
            (format!("6*({poly})==0"), format!("{sum}>u{k}")),
            (
                format!("3*({poly})!=1<<{}", bits - 1),
                format!("{sum}!={}", bits - 1),
            ),
            ("x*x-4*x*y+4*y*y-6*x+12*y!= -5".into(), format!("~({pair})")),
            (
                format!("let z=x-3*y-5; z*z+(z<<{p})==0"),
                format!("trunc<{p}>(x-3*y)==5"),
            ),
            (
                "x*x-rotl(x,1)*rotl(x,1)!=0".into(),
                format!("ctz(x-rotl(x,1))+ctz(x+rotl(x,1))<u{bits}"),
            ),
            ("2*x*y==0".into(), format!("ctz(2*x)+ctz(y)>=u{bits}")),
            (
                format!("trunc<{p}>(x*y)==1<<{}", p - 1),
                format!("ctz(x)+ctz(y)=={}", p - 1),
            ),
        ] {
            let a = cx.parse(&lhs, &opts)?;
            let b = cx.parse(&rhs, &opts)?;
            prove(&mut cx, a, b)?;
        }
    }
    Ok(())
}

fn reject(cx: &mut Context, a: Expr, b: Expr, w: Width, x: u64, y: u64) -> Result<(), Error> {
    let env = [
        (SymbolKey::from("x"), BitVec::from_u64(w, x)?),
        (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
    ];
    let values = cx.eval(&[a, b], &env[..])?;
    assert_ne!(
        values[0],
        values[1],
        "{} versus {}",
        cx.display(a),
        cx.display(b)
    );
    let cfg = limited();
    let mut q = Question::equal(cx, a, b, &cfg)?;
    assert!(!matches!(q.solve(cx, cfg.limits())?, Outcome::Proved(_)));
    Ok(())
}

#[test]
fn top_bit_changes_can_preserve_only_the_zero_set() -> Result<(), Error> {
    for bits in [3, 8, 17, 64, 65, 129, 512] {
        let w = Width::new(bits)?;
        let opts = ParseOptions::width(w);
        let mut cx = Context::new();
        let h = bits - 1;
        // After removing the factor two, the product has parity x.
        // The extra top bit can only change odd residues, including
        // when the tested residue is the top bit instead of zero.
        let sum = "ctz(x-2*y)+ctz(x+2*y)";
        for term in ["x", "x*y"] {
            let f = format!("6*(x*x-4*y*y)+(({term})<<{h})");
            let a = cx.parse(&format!("{f}==0"), &opts)?;
            let b = cx.parse(&format!("{sum}>=u{h}"), &opts)?;
            prove(&mut cx, a, b)?;
            let a = cx.parse(&format!("{f}!=1<<{h}"), &opts)?;
            let b = cx.parse(&format!("{sum}!={}", h - 1), &opts)?;
            prove(&mut cx, a, b)?;
        }
        // A correction active only at the even/even input pair, where
        // the translated product is odd. All four coefficients matter.
        let a = cx.parse(&format!("x*x+2*x+1-y*y+(((x+1)*(y+1))<<{h})==0"), &opts)?;
        let b = cx.parse(&format!("ctz(x+y+1)+ctz(x-y+1)>=u{bits}"), &opts)?;
        prove(&mut cx, a, b)?;
    }
    Ok(())
}

#[test]
fn two_high_bits_can_preserve_a_product_test() -> Result<(), Error> {
    for bits in [4, 5, 16, 63, 64, 65, 66, 129, 257, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let h = bits - 2;
        // x odd stays odd. At x = 2 mod 4, both values are 4 or 12
        // mod 16. At x = 0 mod 4, the entire correction disappears.
        let sum = "ctz(x-4*y)+ctz(x+4*y)";
        let f = format!("3*(x*x-(4*y)*(4*y))-(x<<{h})");
        for (lhs, rhs) in [
            (format!("{f}==0"), format!("{sum}>=u{bits}")),
            (
                format!("{f}!=1<<{}", bits - 1),
                format!("{sum}!={}", bits - 1),
            ),
            // After stripping a common factor both forms have m=2.
            (
                format!("((x*x+1)<<{h})==0"),
                "ctz(2*x+1)+ctz(2*x+3)>=u2".into(),
            ),
        ] {
            let a = cx.parse(&lhs, &opts)?;
            let b = cx.parse(&rhs, &opts)?;
            prove(&mut cx, a, b)?;
        }
    }
    Ok(())
}

#[test]
fn residue_representatives_alone_cannot_exclude_roots() -> Result<(), Error> {
    let w = Width::W8;
    let mut cx = Context::new();
    let opts = ParseOptions::width(w);
    for (lhs, rhs, x, y) in [
        // At (0,0) both are nonzero mod 16. The odd x derivative
        // permits a root at (4,0), in the same class mod 4.
        (
            "(x-4)*(2*y+1)+((x*y+2)<<6)==0",
            "ctz(x-4)+ctz(2*y+1)>=u8",
            4,
            0,
        ),
        // Only three bits remain. At x=2 the lifted representative of
        // 3*x²+4*x+4 is 8 mod 16, hence zero at actual precision.
        ("32*(3*x*x+6*x+4)==0", "ctz(3*x-6)+ctz(x-2)>=u3", 2, 0),
        // A still lower change vanishes at the representative x=0
        // but can destroy a root in that class.
        ("x*x-16*y*y+(x<<5)==0", "ctz(x-4*y)+ctz(x+4*y)>=u8", 4, 1),
    ] {
        let a = cx.parse(lhs, &opts)?;
        let b = cx.parse(rhs, &opts)?;
        reject(&mut cx, a, b, w, x, y)?;
    }
    Ok(())
}

#[test]
fn preserve_zero_sentinels_precision_and_root_order() -> Result<(), Error> {
    for (bits, lhs, rhs, x, y) in [
        // The two zero sentinels wrap in the sum at W=2.
        (2, "x*y==0", "ctz(x)+ctz(y)>=u2", 0, 0),
        (8, "x*y==0", "ctz(x)+ctz(y)>=u7", 128, 1),
        (8, "x*y==0", "ctz(x)+ctz(y)==8", 0, 0),
        (8, "x*y+128*y==0", "ctz(x)+ctz(y)>=u8", 0, 1),
        // A top-bit correction on an even residue can introduce a root.
        (8, "x*y+(x<<7)==128", "ctz(x)+ctz(y)==7", 1, 0),
        // Even when the parity test passes, a lower correction can
        // destroy a root. At x=2 it contributes exactly the top bit.
        (8, "x*x-4*y*y+(x<<6)==0", "ctz(x-2*y)+ctz(x+2*y)>=u8", 2, 1),
        (8, "x*y==0", "ctz(x)+ctz(y)>=u9", 0, 1),
        (3, "x*y==0", "ctz(x)+ctz(y)>=s3", 0, 0),
        // The gap has order one at y=0 but order two at y=1.
        (
            8,
            "x*(x-2-2*y)==0",
            "(trunc<7>(x)==0)|(trunc<7>(x-2*y)==2)",
            64,
            1,
        ),
        // At odd width the derivative needs the ceiling half.
        (9, "x*(x+16)==0", "trunc<5>(x)==0", 16, 1),
        (8, "x*x==0", "extract<1,4>(x)==0", 1, 1),
    ] {
        let w = Width::new(bits)?;
        let opts = ParseOptions::width(w);
        let mut cx = Context::new();
        let a = cx.parse(lhs, &opts)?;
        let b = cx.parse(rhs, &opts)?;
        reject(&mut cx, a, b, w, x, y)?;
    }
    Ok(())
}

#[test]
fn large_shift_counts_and_narrow_products_keep_their_precision() -> Result<(), Error> {
    let w = Width::new(65)?;
    let opts = ParseOptions::width(w);
    let mut cx = Context::new();
    // The full count 2^64 + 1 shifts every bit out. Reading only its low
    // limb would add 2*y to x before taking the product.
    let a = cx.parse("trunc<11>((x+(y<<18446744073709551617))*y)==0", &opts)?;
    let correct = cx.parse("ctz(x)+ctz(y)>=u11", &opts)?;
    prove(&mut cx, a, correct)?;
    let wrong = cx.parse("ctz(x+2*y)+ctz(y)>=u11", &opts)?;
    reject(&mut cx, a, wrong, w, 0, 1)?;

    // At full width this shift survives construction. It disappears
    // only when projected to 67 bits. A shift capped at 64 would remain.
    let w = Width::new(129)?;
    let opts = ParseOptions::width(w);
    let mut cx = Context::new();
    let a = cx.parse("trunc<67>(x*y+(y*y<<68))==0", &opts)?;
    let correct = cx.parse("ctz(x)+ctz(y)>=u67", &opts)?;
    prove(&mut cx, a, correct)?;
    let wrong = cx.parse("ctz(x+(y<<64))+ctz(y)>=u67", &opts)?;
    reject(&mut cx, a, wrong, w, 0, 1)?;

    // Extending the seven-bit result cannot restore bit seven of x*y.
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let a = cx.parse("zext<8>(trunc<7>(x*y))==0", &opts)?;
    let b = cx.parse("ctz(x)+ctz(y)>=u8", &opts)?;
    reject(&mut cx, a, b, Width::W8, 128, 1)
}

#[test]
fn a_clipped_zero_path_is_not_a_full_count() -> Result<(), Error> {
    let w = Width::W8;
    let mut cx = Context::new();
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let mut bad = cx.constant_u64(w, 7)?;
    for bit in (0..8u16).rev() {
        let condition = cx.extract(x, bit, Width::W1)?;
        let rank = cx.constant_u64(w, bit.into())?;
        bad = cx.select(condition, rank, bad)?;
    }
    let count = cx.ctz(y)?;
    let sum = cx.add(bad, count)?;
    let product = cx.mul(x, y)?;
    for top in [false, true] {
        let value = cx.constant_u64(w, if top { 128 } else { 0 })?;
        let limit = cx.constant_u64(w, if top { 7 } else { 8 })?;
        let a = cx.eq(product, value)?;
        let b = if top {
            cx.eq(sum, limit)?
        } else {
            cx.ule(limit, sum)?
        };
        reject(&mut cx, a, b, w, 0, 1)?;
    }
    Ok(())
}

#[cfg(feature = "smtlib")]
#[test]
fn lowered_counts_use_the_same_proof_and_respect_budget_cuts() -> Result<(), Error> {
    use bitwright::{smtlib, solve};
    let mut cx = Context::new();
    let options = ParseOptions::width(Width::W64);
    let a = cx.parse("3*x*x-5*x*y-2*y*y+8*x+19*y==35", &options)?;
    let b = cx.parse("ctz(x-2*y+5)+ctz(3*x+y-7)>=u64", &options)?;
    let script = smtlib::equivalence_query(&mut cx, a, b)?;
    let mut cx = Context::new();
    let t = smtlib::import(&mut cx, &script)?;
    let (a, b) = (
        t.definition("root0").unwrap(),
        t.definition("root1").unwrap(),
    );
    for cfg in [
        limited().with_simplify(false),
        limited().with_certificate(true),
        limited().with_simplify_budget(Budget::ZERO),
        limited().with_simplify_budget(Budget::default().with_pass_work(128)),
        limited().with_simplify_budget(Budget::default().with_rewrites(0)),
    ] {
        let mut q = Question::equal(&mut cx, a, b, &cfg)?;
        assert!(matches!(
            q.solve(&mut cx, cfg.limits())?,
            Outcome::Unknown(_)
        ));
        let spent = q.stats().simplification.spent;
        assert_eq!(spent.min(&cfg.simplify_budget), spent);
    }
    prove(&mut cx, a, b)?;
    let cfg = solve::Config::default()
        .with_prove(limited())
        .with_probes(0);
    let mut cx = Context::new();
    let mut session = smtlib::Session::new(&mut cx, &cfg);
    let mut text = String::new();
    session.feed(&script, &mut text)?;
    session.feed("(get-info :tier)", &mut text)?;
    assert_eq!(text, "unsat\n(:tier \"simplifier\")\n");
    Ok(())
}
