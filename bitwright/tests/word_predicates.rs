//! Word-level comparisons, checked against the separate bit-serial evaluator.
mod common;

use bitwright::engine::{Budget, End, Engine, Phase, Run, Strategy};
use bitwright::{
    Assumptions, BitVec, Bounded, Context, Error, Expr, ParseOptions, SymbolKey, Width,
};
use common::Canonical;

fn compares() -> Engine {
    Engine::builder()
        .strategy(Strategy::new("word predicates", vec![Phase::Compares]))
        .build()
        .unwrap()
}

fn size(cx: &mut Context, roots: &[Expr]) -> u32 {
    let Bounded::Exact(n) = cx.dag_size(roots, u32::MAX).unwrap() else {
        unreachable!()
    };
    n
}

fn reduces(e: &Engine, w: u16, src: &str, dst: &str) -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::new(w)?);
    let a = cx.parse(src, &opts)?;
    let b = cx.parse(dst, &opts)?;
    let out = e.simplify(&mut cx, a)?;
    assert_eq!(out.end, End::Completed);
    assert!(out.relies_on.is_none());
    // Compares alone can associate a three-way union in discovery order.
    // Normalize only the Boolean operations, independently of Compares.
    if out.expr != b {
        let normalize = Engine::builder()
            .strategy(Strategy::new("association", vec![Phase::Bitwise]))
            .build()
            .unwrap();
        assert_eq!(
            normalize.simplify(&mut cx, out.expr)?.expr,
            normalize.simplify(&mut cx, b)?.expr,
            "W={w} {src} -> {}, expected {dst}",
            cx.display(out.expr)
        );
    }
    Ok(())
}

#[test]
fn full_observations_determine_the_dividend() -> Result<(), Error> {
    for engine in [compares(), Engine::standard()] {
        for w in [3, 8, 31, 64, 127, 256, 512] {
            for (p, q) in [
                ("(udiv(x,z)==udiv(y,z)) & (urem(y,z)==urem(x,z))", "x==y"),
                ("(sdiv(y,z)!=sdiv(x,z)) | (srem(y,z)!=srem(x,z))", "x!=y"),
                ("(sdiv(x,z)==sdiv(y,z)) & (srem(x,-z)==srem(y,-z))", "x==y"),
                (
                    "((udiv(x,z)^udiv(y,z)) | (urem(x,z)-urem(y,z))) == 0",
                    "x==y",
                ),
            ] {
                reduces(&engine, w, p, q)?;
            }
            if w <= 256 {
                reduces(
                    &engine,
                    w,
                    "sext<512>(sdiv(x,z)-sdiv(y,z)) | zext<512>(srem(y,z)^srem(x,z)) == 0:512",
                    "x==y",
                )?;
                reduces(
                    &engine,
                    w,
                    "concat(srem(x,z),sdiv(y,z)) != concat(srem(y,z),sdiv(x,z))",
                    "x!=y",
                )?;
            }
        }
    }
    Ok(())
}

#[test]
fn odd_quadratics_and_set_inclusion() -> Result<(), Error> {
    let engine = compares();
    reduces(&engine, 8, "popcnt((x^5)&(y^8)) <=u popcnt(x|y|17)", "1:1")?;
    reduces(&engine, 2, "(x-1)*x==y*(y-1)", "(x^y)<=u 1")?;
    for w in [3, 8, 16, 32, 63, 64, 65, 128, 255, 512] {
        for (src, dst) in [
            ("x*x+x==y*y+y", "-(x^y) <=u 1"),
            ("x*(5*x+5)==y*(5*y+5)", "-(x^y) <=u 1"),
            ("x*((z|1)*x+(z|1))==y*((z|1)*y+(z|1))", "-(x^y) <=u 1"),
            ("x*(6*x+(z|1))!=y*(6*y+(z|1))", "x!=y"),
            ("x*(a*x+(z|1))==y*(a*y+(z|1))", "(x==y)|(a*(x+y)==-(z|1))"),
            ("a*x*x-3*x!=a*y*y-3*y", "(x!=y)&(a*(x+y)!=3)"),
            ("x*(a*x+1)==y*(a*y+1)", "(x==y)|(a*(x+y)==-1)"),
            ("x*(x-(z|1)) != y*(y-(z|1))", "(x!=y) & ((x+y)!=(z|1))"),
            ("x*x+(z|1)*x == y*(y+(z|1))", "(x==y) | ((x+y)==-(z|1))"),
            ("popcnt(x&y)==popcnt(x|y)", "x==y"),
            ("popcnt(x^y)!=popcnt(x|y)", "x&y!=0"),
            ("popcnt(x&y)<=s popcnt(x)", "1:1"),
            ("popcnt(x|y)<u popcnt(x)", "0:1"),
            ("popcnt((x&y)&z) <s popcnt(x&y)", "((x&y)&z)!=(x&y)"),
            ("popcnt(x|y)<=u popcnt(x^y)", "x&y==0"),
        ] {
            reduces(&engine, w, src, dst)?;
        }
    }
    reduces(
        &engine,
        8,
        "zext<16>(popcnt(x&y))==sext<16>(popcnt(x|y))",
        "x==y",
    )?;
    Ok(())
}

#[test]
fn common_shifts_and_odd_rotations() -> Result<(), Error> {
    let engine = compares();
    for w in [4, 8, 16, 32, 64, 128, 256, 512] {
        for (p, q) in [
            ("(x ^ rotl(x,x)) == rotr(x,y)", "x==0"),
            ("(~x==y)==(x==~y)", "1:1"),
            ("(~x==y)==(x!=~y)", "0:1"),
            ("x^rotl(x ^ rotl(x,a),b) == 0", "x==0"),
            ("~rotl(x^rotl(x,a),b) != x", "x!=~0"),
            ("rotl(x^rotl(x^rotl(x^rotl(x,a),b),c),d)==x", "x==0"),
            ("let u=x^rotr(x,y); rotr(u^rotr(u,y),x)==rotr(x,y)", "x==0"),
            (
                "let t=x^rotl(y,x); (~rotr(rotr(~t,x^y)^t,rotr(y,x))^t)==0",
                "x^rotl(y,x)==0",
            ),
            ("x^rotl(x,a)^rotr(x,b) == y^rotr(y,b)^rotl(y,a)", "x==y"),
            ("x^rotl(x,-a)^rotl(x,b) == y^rotr(y,a)^rotr(y,-b)", "x==y"),
            (
                "x^rotl(x,a)^rotr(x,b)^rotl(x,c)^rotr(x,d) == rotr(y,d)^y^rotr(y,b)^rotl(y,a)^rotl(y,c)",
                "x==y",
            ),
            ("(~x ^ rotl(x,y) ^ rotr(x,z)) != 0", "x!=~0"),
            ("(x^y) ^ rotl(x^y,z) ^ rotr(x^y,x) == 0", "(x^y)==0"),
        ] {
            reduces(&engine, w, p, q)?;
        }
        // Operand ordering can put the single complement on either side.
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::new(w)?);
        let p = cx.parse("~x^rotl(x,z)^rotr(x,x+y) != y^rotl(y,z)^rotr(y,x+y)", &opts)?;
        let out = engine.simplify(&mut cx, p)?.expr;
        assert!(out == cx.parse("x!=~y", &opts)? || out == cx.parse("~x!=y", &opts)?);
        for (p, leaves, degree) in [
            ("x*x + x*y + y*y == 0", "x|y", 2),
            ("(x+1)*(x+1)+(y-1)*(y-1)==0", "(x+1)|(y-1)", 2),
            ("(x^7)*(x^7)+(x^7)*(y+1)+(y+1)*(y+1)==0", "(x^7)|(y+1)", 2),
            ("x*x + y*y + z*z == 0", "x|y|z", 2),
            ("x*x == 3*y*y", "x|y", 2),
            ("x*x*x*x + y*y*y*y == 0", "x|y", 4),
            ("((x+y)*(x+y))*((x+y)*(x+y)) == 0", "x+y", 4),
        ] {
            reduces(
                &engine,
                w,
                p,
                &format!("trunc<{}>({leaves})==0", w / degree),
            )?;
        }
    }
    // A nonzero value modulo 2 already suffices for this form at odd widths.
    for w in [7u16, 31, 65, 127, 255] {
        reduces(
            &engine,
            w,
            "x*x+x*y+y*y!=0",
            &format!("trunc<{}>(x|y)!=0", w.div_ceil(2)),
        )?;
    }
    Ok(())
}

#[test]
fn expanded_square_distances_and_centers() -> Result<(), Error> {
    for e in [compares(), Engine::standard()] {
        for bits in [3u16, 8, 15, 16, 32, 63, 64, 127, 128, 255, 512] {
            let k = bits.div_ceil(2);
            reduces(&e, bits, "x*x+y*y==2*x*y", &format!("trunc<{k}>(x^y)==0"))?;
            reduces(&e, bits, "x*x-2*x*y+y*y!=0", &format!("trunc<{k}>(x^y)!=0"))?;
            if bits >= 8 {
                reduces(
                    &e,
                    bits,
                    "6*x*x+6*y*y==12*x*y",
                    &format!("trunc<{}>(x^y)==0", bits / 2),
                )?;
            }
        }
        reduces(&e, 64, "(x*x+y*y==2*x*y)==((x^y)&0xffffffff==0)", "1:1")?;
        reduces(&e, 64, "x*x-6*x == -9", "trunc<32>(x)==3")?;
        reduces(
            &e,
            64,
            "trunc<15>(x*x+y*y)==trunc<15>(2*x*y)",
            "trunc<8>(x^y)==0",
        )?;
        reduces(&e, 64, "(x*x-2*x*y+y*y)&32767==0", "trunc<8>(x^y)==0")?;
        reduces(&e, 128, "(x*x-2*x*y+y*y)<<70==0", "trunc<29>(x^y)==0")?;
    }
    let e = compares();
    let w = Width::W64;
    let opts = ParseOptions::width(w);
    for (src, expected) in [
        (
            "x*x+x*y+y*y-12*x-15*y+63==0",
            "(trunc<32>(x)==3) & (trunc<32>(y)==6)",
        ),
        ("3*x*x+27*y*y==18*x*y", "trunc<32>(x)==3*trunc<32>(y)"),
    ] {
        let mut cx = Context::new();
        let p = cx.parse(src, &opts)?;
        let out = e.simplify(&mut cx, p)?.expr;
        assert!(size(&mut cx, &[out]) < size(&mut cx, &[p]));
        let target = cx.parse(expected, &opts)?;
        let oracle = Canonical::new(&mut cx, &[p, out, target]);
        for (x, y) in [
            (0, 0),
            (3, 1),
            (3, 6),
            (4, 6),
            (3, 7),
            (3 + (1 << 32), 6),
            (3, 6 + (1 << 31)),
        ] {
            let env = [
                (SymbolKey::from("x"), BitVec::from_u64(w, x)?),
                (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
            ];
            let v = oracle.eval(&env, &[]);
            assert_eq!(v[0], v[1], "{src} at {env:?}");
            assert_eq!(v[1], v[2], "{src} at {env:?}");
        }
    }
    reduces(
        &e,
        64,
        "6*x*x+24*y*y==24*x*y",
        "trunc<32>(x) == 2*trunc<32>(y)",
    )?;
    reduces(
        &e,
        64,
        "x*x+4*y*y==0",
        "concat(trunc<32>(x),trunc<31>(y))==0",
    )?;
    Ok(())
}

#[test]
fn expanded_quadratic_near_misses_and_translations() -> Result<(), Error> {
    let e = compares();
    for bits in 3..=5 {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let mut roots = Vec::new();
        for src in [
            "x*x+y*y==2*x*y",
            "x*x+y*y==2*x*y+1",
            "x*x+4*y*y==4*x*y",
            "x*x+4*y*y==2*x*y",
            "x*x+2*x*y+4*y*y!=0",
            "3*x*x+3*y*y==6*x*y",
            "x*x+2*x+1==0",
            "x*x+2*x+2==0",
            "x*x+x*y+y*y-3*x-3*y+3==0",
            "x*x+x*y+y*y-3*x-3*y+4==0",
            "(x^1)*(x^1)+y*y==2*(x^1)*y",
            "(x^1)*(x^1)+y*y==2*x*y",
            "(x*x+y*y-2*x*y)&5==0",
            "extract<1,2>(x*x+y*y-2*x*y)==0:2",
            "x*x+3*y*y==0",
            "x*x+7*y*y==0",
            "x*x+y*y==x*y",
        ] {
            let p = cx.parse(src, &opts)?;
            let out = e.simplify(&mut cx, p)?;
            assert_eq!(out.end, End::Completed);
            assert!(out.relies_on.is_none());
            roots.extend([p, out.expr]);
        }
        let oracle = Canonical::new(&mut cx, &roots);
        for x in 0..1 << bits {
            for y in 0..1 << bits {
                let env = [
                    (SymbolKey::from("x"), BitVec::from_u64(w, x)?),
                    (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
                ];
                for pair in oracle.eval(&env, &[]).as_chunks::<2>().0 {
                    assert_eq!(pair[0], pair[1], "width={bits} x={x} y={y}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn specialize_the_branch_before_narrowing_its_zero_test() -> Result<(), Error> {
    for e in [Engine::compile(), Engine::standard(), Engine::deobfuscate()] {
        reduces(
            &e,
            64,
            "select(x*x==0,~(x*x),y)",
            "select(trunc<32>(x)==0,-1,y)",
        )?;
        reduces(
            &e,
            64,
            "select(x*x!=0,y,~(x*x))",
            "select(trunc<32>(x)!=0,y,-1)",
        )?;
        reduces(
            &e,
            64,
            "select(x*x+y*y==0,~(x*x+y*y),z)",
            "select(trunc<32>(x|y)==0,-1,z)",
        )?;
    }
    Ok(())
}

#[test]
fn low_observations_and_failed_rotation_preconditions() -> Result<(), Error> {
    let e = compares();
    reduces(&e, 64, "trunc<18>(x*x+y*y)==0", "trunc<9>(x|y)==0")?;
    reduces(&e, 8, "(x*x+x*y+y*y)<<2 == 0", "trunc<3>(x|y)==0")?;
    reduces(&e, 64, "trunc<15>(12*(x*x+x*y+y*y))!=0", "trunc<7>(x|y)!=0")?;
    reduces(&e, 64, "trunc<5>((x*x)<<6) == 0", "1:1")?;
    reduces(&e, 64, "(x*x+x*y+y*y)<<63 == 0", "trunc<1>(x|y)==0")?;
    reduces(
        &e,
        64,
        "let a=x*x*x*x; let b=y*y*y*y; (a*a+a*b+b*b)<<6 == 0",
        "trunc<8>(x|y)==0",
    )?;
    reduces(
        &e,
        64,
        "trunc<17>(x*x+x)==trunc<17>(y*y+y)",
        "-(trunc<17>(x)^trunc<17>(y))<=u 1",
    )?;
    for (bits, src, x, y) in [
        // At width six this three-term rotation sum has a nonzero kernel.
        (6, "x^rotl(x,1)^rotl(x,2)==0", 27, 0),
        // Input-dependent rotations can collide on two different payloads.
        (8, "x^rotl(x,x)^rotl(x,1)==y^rotl(y,y)^rotl(y,1)", 13, 44),
        // Testing the high half does not constrain the low bits to zero.
        (8, "extract<4,4>(x*x+y*y)==0", 1, 0),
    ] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let p = cx.parse(src, &ParseOptions::width(w))?;
        let out = e.simplify(&mut cx, p)?.expr;
        let env = [
            (SymbolKey::from("x"), BitVec::from_u64(w, x)?),
            (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
        ];
        let v = Canonical::new(&mut cx, &[p, out]).eval(&env, &[]);
        assert!(v[0].bit(0), "{src}");
        assert_eq!(v[0], v[1], "{src}");
    }
    Ok(())
}

// Exhaustive over x,y,z, including division by zero, signed overflow, the
// narrow count sign bit, and examples where the proposed identity is false.
#[test]
fn translating_an_order_requires_both_wrap_flags() -> Result<(), Error> {
    let e = compares();
    for w in [3, 8, 63, 64, 127, 512] {
        for (src, dst) in [
            (
                "((x+z)<s(y+z)) ^ sadd_overflow(x,z) ^ sadd_overflow(y,z)",
                "x<s y",
            ),
            (
                "sadd_overflow(x,z) ^ (((z+x)<=s(y+z)) ^ sadd_overflow(z,y))",
                "x<=s y",
            ),
            (
                "((x-z)<s(y-z)) ^ ssub_overflow(x,z) ^ ssub_overflow(y,z)",
                "x<s y",
            ),
            (
                "((z-x)<=s(z-y)) ^ ssub_overflow(z,y) ^ ssub_overflow(z,x)",
                "y<=s x",
            ),
            ("((x+z)<u(y+z)) ^ add_carry(z,x) ^ add_carry(y,z)", "x<u y"),
            (
                "((z-x)<=u(z-y)) ^ sub_borrow(z,y) ^ sub_borrow(z,x)",
                "y<=u x",
            ),
        ] {
            reduces(&e, w, src, dst)?;
        }
    }
    Ok(())
}

#[test]
fn small_words_including_near_misses() -> Result<(), Error> {
    let e = compares();
    for bits in 1..=4 {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let mut roots = vec![];
        let mut inputs = vec![];
        for src in [
            "(sdiv(x,z)==sdiv(y,z)) & (srem(y,z)==srem(x,z))",
            "(udiv(x,z)==udiv(y,z)) & (urem(y,z+1)==urem(x,z+1))",
            "(sdiv(x,z)==sdiv(y,z)) & (urem(x,z)==urem(y,z))",
            "(sext<8>(sdiv(x,z)-sdiv(y,z))==0:8) & (srem(x,z)==srem(y,z))",
            "(zext<8>(sdiv(x,z)-sdiv(y,z))==1:8) & (srem(x,z)==srem(y,z))",
            "(trunc<1>(sdiv(x,z)-sdiv(y,z))==0:1) & (srem(x,z)==srem(y,z))",
            "(sdiv(x,z)!=sdiv(y,z)) | (srem(x,z)!=srem(y,z))",
            "x*(x+z)==y*(y+z)",
            "x*(z*x+1)==y*(z*y+1)",
            "x*(z*x+z)==y*(z*y+z)",
            "x*((z|1)*x+(z|1))==y*((z|1)*y+(z|1))",
            "x*((1+1)*x+(z|1))!=y*((1+1)*y+(z|1))",
            "x*(z*x+1)!=y*((z+1)*y+1)",
            "x*(x-(z|1))!=y*(y-(z|1))",
            "x*x+x==y*y+y",
            "x*x-x==y*y-y",
            "popcnt(x&y)<=s popcnt(x|y)",
            "popcnt(x|y)<s popcnt(x)",
            "sext<8>(popcnt(x&y)) <=u zext<8>(popcnt(x|y))",
            "trunc<1>(popcnt(x&y)) <=u trunc<1>(popcnt(x|y))",
            "popcnt((x^y)&z)!=popcnt((x|y)&z)",
            "popcnt(x)==popcnt(y)",
            "((x+z)<s(y+z)) ^ sadd_overflow(x,z) ^ sadd_overflow(y,z)",
            "((x+z)<s(y+z)) ^ sadd_overflow(x,z) ^ sadd_overflow(y,x)",
            "((x+z)<u(y+z)) ^ sadd_overflow(x,z) ^ sadd_overflow(y,z)",
            "((x+z)<u(y+z)) ^ add_carry(z,x) ^ add_carry(y,z)",
            "((x-z)<s(y-z)) ^ ssub_overflow(x,z) ^ ssub_overflow(y,z)",
            "((z-x)<=u(z-y)) ^ sub_borrow(z,y) ^ sub_borrow(z,x)",
            "((z-x)<=s(z-y)) ^ ssub_overflow(z,y) ^ ssub_overflow(z,x)",
            "x^rotl(x,x)^rotr(x,y)==0",
            "x^rotl(x,z)==0",
            "(~x==y)==(x==y)",
            "x^rotl(x,z)^rotr(x,y)==y^rotl(y,z)^rotr(y,y)",
            "x^rotl(x,z)^rotr(x,y)==y^rotr(y,z)^rotr(y,y)",
            "x^rotl(x,-z)^rotr(x,y)==y^rotr(y,z)^rotl(y,-y)",
            "x^rotl(x^rotr(x,y),z)==0",
            "x*x + y*y + z*z == 0",
            "x*x + x*y + y*y == 0",
            "((x*x+x*y+y*y)<<1)==0",
            "((x*x+x*y+y*y)*(1+1))==0",
            "(x*x ^ y*y)==0",
            "x*x + y*y + x*x*y == 0",
            "x*x + y*y + x*x*~y == 0",
            "(x+1)*(x+1)+(y-1)*(y-1)==0",
            "(x+1)*(x+1)+(y-1)*(y-1)+x*y==0",
        ] {
            let input = cx.parse(src, &opts)?;
            let out = e.simplify(&mut cx, input)?;
            assert!(out.relies_on.is_none());
            roots.extend([input, out.expr]);
            inputs.push(src);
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
                    for (src, pair) in inputs.iter().zip(oracle.eval(&env, &[]).as_chunks::<2>().0)
                    {
                        assert_eq!(pair[0], pair[1], "W={bits} {src} at {env:?}");
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn remainder_identities() -> Result<(), Error> {
    for engine in [
        Engine::standard(),
        Engine::compile(),
        Engine::decompile(),
        Engine::deobfuscate(),
    ] {
        for w in [8, 16, 32, 64, 127, 512] {
            for (src, dst) in [
                ("urem(x-urem(x,y),y)", "0"),
                ("srem(x-srem(x,-y),y)", "0"),
                ("udiv(urem(x,y|1),y|1)", "0"),
                ("urem(x,y|8) <u (y|8)", "1:1"),
                ("(y|8) <=u urem(x,y|8)", "0:1"),
                ("sdiv(srem(x,-(y|8)),y|8)", "0"),
                ("urem(urem(x,21),7)", "urem(x,7)"),
                ("srem(srem(x,-21),7)", "srem(x,7)"),
                ("srem(srem(x,21),-7)", "srem(x,-7)"),
            ] {
                reduces(&engine, w, src, dst)?;
            }
        }
    }
    Ok(())
}

#[test]
fn dividing_a_remainder_requires_a_nonzero_divisor() -> Result<(), Error> {
    let e = Engine::standard();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let mut path = Assumptions::new();
    let nonzero = cx.parse("y!=0", &opts)?;
    let id = path.assume_true(&mut cx, nonzero)?;
    let zero = cx.zero(Width::W8)?;
    for src in ["udiv(urem(x,y),y)", "sdiv(srem(x,y),y)"] {
        let p = cx.parse(src, &opts)?;
        let guarded = e
            .run(&mut cx, &[p], Run::default().with_assumptions(&path))?
            .roots[0];
        assert_eq!(guarded.expr, zero);
        assert!(guarded.relies_on.may_use(id));
        let out = e.simplify(&mut cx, p)?;
        assert_ne!(out.expr, zero);
        assert!(out.relies_on.is_none());
    }
    Ok(())
}

#[test]
fn remainder_near_misses_keep_their_counterexamples() -> Result<(), Error> {
    let e = Engine::standard();
    let w = Width::W8;
    let mut cx = Context::new();
    let opts = ParseOptions::width(w);
    for (src, wrong, x, y) in [
        ("urem(x-urem(x,y+1),y)", "0", 3, 2),
        ("srem(x-srem(y,x),x)", "0", 3, 2),
        ("udiv(urem(x,y),y)", "0", 1, 0),
        ("urem(x,y) <u y", "1:1", 1, 0),
        ("y <=u urem(x,y)", "0:1", 1, 0),
        ("urem(x,y+1) <u (y|1)", "1:1", 7, 7),
        ("sdiv(srem(x,y),y)", "0", 255, 0),
        ("udiv(srem(x,y|1),y|1)", "0", 255, 7),
        ("sdiv(urem(x,y|1),y|1)", "0", 1, 255),
        ("urem(urem(x,22),7)", "urem(x,7)", 22, 0),
        ("srem(srem(x,-22),7)", "srem(x,7)", 22, 0),
    ] {
        let p = cx.parse(src, &opts)?;
        let q = cx.parse(wrong, &opts)?;
        let out = e.simplify(&mut cx, p)?.expr;
        let env = [
            (SymbolKey::from("x"), BitVec::from_u64(w, x)?),
            (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
        ];
        let vals = Canonical::new(&mut cx, &[p, q, out]).eval(&env, &[]);
        assert_ne!(vals[0], vals[1], "{src}");
        assert_eq!(vals[0], vals[2], "{src}");
    }
    Ok(())
}

#[test]
fn oddness_is_conditional_and_retries_recheck_it() -> Result<(), Error> {
    let e = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let p = cx.parse("x*(x+z)==y*(y+z)", &opts)?;
    let target = cx.parse("(x==y)|((x+y)==-z)", &opts)?;
    let odd = cx.parse("trunc<1>(z)", &opts)?;
    let mut path = Assumptions::new();
    let id = path.assume_true(&mut cx, odd)?;
    let o = e
        .run(&mut cx, &[p], Run::default().with_assumptions(&path))?
        .roots[0];
    assert_eq!(o.expr, target);
    assert!(o.relies_on.may_use(id));
    let out = e.simplify(&mut cx, p)?;
    assert_ne!(out.expr, target);
    assert!(out.relies_on.is_none());
    Ok(())
}

#[test]
fn shared_outputs_and_memo_hits_preserve_the_cost_check() -> Result<(), Error> {
    for e in [compares(), Engine::standard()] {
        for (p, aux) in [
            ("urem(x-urem(x,y),y)", vec!["x-urem(x,y)", "y"]),
            ("udiv(urem(x,y|1),y|1)", vec!["urem(x,y|1)", "y|1"]),
            ("srem(srem(x,-21),7)", vec!["srem(x,-21)", "7"]),
            ("x*(x+3)==y*(y+3)", vec!["x*(x+3)"]),
            ("x*(x+3)==y*(y+3)", vec!["x*(x+3)+z"]),
            ("z*x*x+(t|1)*x == y*(z*y+(t|1))", vec!["z*x*x+(t|1)*x"]),
            ("z*x*x+(t|1)*x == y*(z*y+(t|1))", vec!["(z*x*x+(t|1)*x)^u"]),
            ("x*x+x*y+y*y==0", vec!["x*x+x*y+y*y"]),
            (
                "let f=x+x+x; popcnt(f^u)<u popcnt(f|u)",
                vec!["let f=x+x+x; concat(popcnt(f^u),popcnt(f|u))"],
            ),
            (
                "let l=x*x*z+(t|1)*x; let r=y*y*z+(t|1)*y; (l<=u r)&(r<=u l)",
                vec!["x*x*z+(t|1)*x", "y*y*z+(t|1)*y"],
            ),
            (
                "popcnt(x^y)==popcnt(x|y)",
                vec!["popcnt(x^y)", "popcnt(x|y)"],
            ),
            ("x*x+y*y==0", vec!["x*x", "y*y"]),
            ("x*x+y*y==2*x*y", vec!["x*x", "y*y", "2*x*y"]),
            ("x*x+4*y*y==0", vec!["4", "0"]),
            ("x*x+y*y==0", vec!["x*x", "0"]),
            ("x*x+y*y==0", vec!["x*x", "z==0"]),
            ("x*x==3*y*y", vec!["x*x", "3"]),
            ("x*x==3*y*y", vec!["x*x", "z==3"]),
            (
                "(x*(x+3))*(x*(x+3))==3*(y*(y+3))*(y*(y+3))",
                vec!["(x*(x+3))*(x*(x+3))"],
            ),
            ("rotl(x,y)^x==rotr(x,z)", vec!["(rotl(x,y)^x)+rotr(x,z)"]),
        ] {
            for warm in [false, true] {
                let mut cx = Context::new();
                let opts = ParseOptions::width(Width::W8);
                let mut roots = vec![cx.parse(p, &opts)?];
                for src in &aux {
                    roots.push(cx.parse(src, &opts)?);
                }
                if warm {
                    e.simplify(&mut cx, roots[0])?;
                }
                let before = size(&mut cx, &roots);
                for _ in 0..2 {
                    let run = e.run(&mut cx, &roots, Run::default())?;
                    let after = run.roots.iter().map(|o| o.expr).collect::<Vec<_>>();
                    assert!(size(&mut cx, &after) <= before, "{p} {aux:?}, warm={warm}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn shared_values_rewritten_before_compares() -> Result<(), Error> {
    let e = Engine::standard();
    let opts = ParseOptions::width(Width::W64);
    let check = |src: &[String]| -> Result<(), Error> {
        for warm in [false, true] {
            let mut cx = Context::new();
            let roots = src
                .iter()
                .map(|s| cx.parse(s, &opts))
                .collect::<Result<Vec<_>, _>>()?;
            if warm {
                e.simplify(&mut cx, roots[0])?;
            }
            let before = size(&mut cx, &roots);
            for _ in 0..2 {
                let out = e.run(&mut cx, &roots, Run::default())?;
                assert!(out.roots.iter().all(|r| r.end == End::Completed));
                let after = out.roots.iter().map(|r| r.expr).collect::<Vec<_>>();
                assert!(size(&mut cx, &after) <= before, "{src:?}, warm={warm}");
            }
        }
        Ok(())
    };
    for shape in [
        "zext<64>(trunc<8>(X))",
        "(~(-X))",
        "((X<<8)>>u8)",
        "rotl(rotl(X,1),2)",
    ] {
        let [a, b, c] = ["x", "y", "z"].map(|v| {
            let x = shape.replace('X', v);
            format!("({x}*{x}-{x})")
        });
        check(&[
            format!("{a}!={b}"),
            format!("{b}=={c}"),
            format!("concat({a},{b})"),
        ])?;
    }
    let a = "let s=sext<64>(trunc<8>(x)); trunc<63>(s*s-s)";
    check(&[format!("{a} == trunc<63>(y*(y-1))"), a.into()])?;
    let x = "zext<64>(trunc<8>(x))";
    check(&[
        format!("popcnt({x}^u) == popcnt({x}|u)"),
        format!("concat(popcnt({x}^u),popcnt({x}|u))"),
    ])
}

#[test]
fn opaque_readers_keep_the_original_predicate() -> Result<(), Error> {
    let registry = common::registry();
    let mix = registry.id(common::ExtKind::Mix.name()).unwrap();
    let e = compares();
    for src in [
        "x*x+x*y+y*y==0",
        "popcnt(x^9)==popcnt(x|43)",
        "(x^rotl(x,y)^rotr(x,z))==0",
        "(udiv(x,z)==udiv(y,z))&(urem(x,z)==urem(y,z))",
    ] {
        let mut cx = common::ext_context(&registry);
        let p = cx.parse(src, &ParseOptions::width(Width::W8))?;
        let reader = cx.ext_output(mix, 0, &[p])?;
        let packed = cx.concat(p, reader)?;
        assert!(e.simplify(&mut cx, p)?.changed);
        assert_eq!(e.simplify(&mut cx, packed)?.expr, packed);
        let out = e.run(&mut cx, &[p, reader], Run::default())?;
        assert_eq!(out.roots[0].expr, p);
        assert_eq!(out.roots[1].expr, reader);
    }
    Ok(())
}

#[test]
fn unrelated_opaque_reader_does_not_scan_every_root_per_predicate() -> Result<(), Error> {
    let mut cx = common::ext_context(&common::registry());
    let opts = ParseOptions::width(Width::W8);
    let mut inputs = vec![];
    for i in 0..128 {
        inputs.push(cx.parse(&format!("popcnt(x{i}&y{i}) <=u popcnt(x{i}|y{i})"), &opts)?);
    }
    let mix = cx
        .registry()
        .unwrap()
        .id(common::ExtKind::Mix.name())
        .unwrap();
    let z = cx.symbol("z", Width::W8)?;
    let unrelated = cx.ext_output(mix, 0, &[z])?;
    inputs.push(unrelated);
    let run = Run::default().with_per_call(Budget::default().with_pass_work(20_000));
    let out = compares().run(&mut cx, &inputs, run)?;
    let yes = cx.bool(true)?;
    assert_eq!(out.roots.last().unwrap().expr, unrelated);
    for o in &out.roots[..128] {
        assert_eq!(o.end, End::Completed);
        assert_eq!(o.expr, yes);
    }
    Ok(())
}

#[test]
fn a_cut_does_not_finalize_a_failed_residue_test() -> Result<(), Error> {
    let e = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let p = cx.parse("x*x+y*y==0", &opts)?;
    let target = cx.parse("trunc<32>(x|y)==0", &opts)?;
    let small = Run::default().with_per_call(Budget::default().with_pass_work(1));
    let cut = e.run(&mut cx, &[p], small)?.roots[0];
    assert!(matches!(cut.end, End::BudgetTerminated(_)));
    assert_eq!(e.simplify(&mut cx, p)?.expr, target);
    Ok(())
}

#[test]
fn unmatched_product_groups_keep_their_coefficient_once() -> Result<(), Error> {
    for e in [compares(), Engine::standard(), Engine::deobfuscate()] {
        for (w, src, y) in [
            (2, "x*y + (-x)*~y == -x", 0),
            (8, "((x<<7)*y) + ((z<<7)*q) == 0", 1),
            (64, "((x<<63)*y) + ((z<<63)*q) == 0", 1),
            (64, "trunc<6>(x*y + (-x)*~y) == trunc<6>(-x)", 0),
        ] {
            let mut cx = Context::new();
            let w = Width::new(w)?;
            let a = cx.parse(src, &ParseOptions::width(w))?;
            let b = e.simplify(&mut cx, a)?.expr;
            let env = [
                (SymbolKey::from("x"), BitVec::one(w)),
                (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
                (SymbolKey::from("z"), BitVec::zero(w)),
                (SymbolKey::from("q"), BitVec::zero(w)),
            ];
            let result = Canonical::new(&mut cx, &[a, b]).eval(&env, &[]);
            assert!(!result[0].bit(0));
            assert_eq!(result[0], result[1], "{src} -> {}", cx.display(b));
        }
    }
    Ok(())
}

#[test]
fn shifted_squares_use_the_observed_prefix() -> Result<(), Error> {
    let e = compares();
    reduces(
        &e,
        8,
        "let t=concat(trunc<5>(x),trunc<3>(y)+1:3)<<1; t*t==0",
        "trunc<3>(y)==-1:3",
    )?;
    reduces(&e, 4, "let t=(x<<1)<<1; t*t==0", "1:1")?;
    reduces(
        &e,
        8,
        "let t=concat(trunc<4>(x),trunc<4>(y))<<1; t*t==0",
        "trunc<3>(y)==0",
    )?;
    for w in [2u16, 3, 8, 128, 129, 512] {
        let s = w.div_ceil(2);
        let t = format!("(x<<{s})");
        reduces(&e, w, &format!("{t}*{t}!=0"), "0:1")?;
        reduces(
            &e,
            w,
            &format!("{t}*{t}+{t}*y+y*y==0"),
            &format!("trunc<{s}>(y)==0"),
        )?;
        let t = format!("(x<<{})", s - 1);
        reduces(&e, w, &format!("{t}*{t}==0"), "trunc<1>(x)==0")?;
    }
    reduces(&e, 8, "trunc<2>((x<<1)*(x<<1)+(y<<1)*(y<<1))==0:2", "1:1")?;
    Ok(())
}

#[test]
fn repeated_squaring_respects_the_region_bound() -> Result<(), Error> {
    let engine = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::new(512)?);
    let mut terms = [
        cx.parse("x", &opts)?,
        cx.parse("y", &opts)?,
        cx.parse("z", &opts)?,
    ];
    let zero = cx.zero(Width::new(512)?)?;
    let target = cx.parse("trunc<1>(x|y|z)==0", &opts)?;
    for level in 1..=17 {
        for t in &mut terms {
            *t = cx.mul(*t, *t)?;
        }
        if level == 9 || level == 17 {
            let pair = cx.add(terms[0], terms[1])?;
            let sum = cx.add(pair, terms[2])?;
            let p = cx.eq(sum, zero)?;
            let out = engine.simplify(&mut cx, p)?;
            assert_eq!(out.end, End::Completed);
            // The first has exactly 32 nodes below the comparison.
            // The second exceeds the compiler's cap. Successive local
            // reductions can work inward from its outer repeated words.
            assert_eq!(size(&mut cx, &[out.expr]), size(&mut cx, &[target]));
            assert!(
                out.expr == target
                    || out.expr == cx.parse("trunc<1>(x|z|y)==0", &opts)?
                    || out.expr == cx.parse("trunc<1>(y|z|x)==0", &opts)?
            );
            for values in [[0, 0, 0], [2, 4, 6], [1, 1, 0], [0, 2, 3], [3, 5, 7]] {
                let env: Vec<_> = ["x", "y", "z"]
                    .into_iter()
                    .zip(values)
                    .map(|(key, value)| {
                        (
                            SymbolKey::from(key),
                            BitVec::wrapping_from_u64(Width::new(512).unwrap(), value),
                        )
                    })
                    .collect();
                let result = cx.eval(&[p, out.expr, target], &env[..])?;
                assert_eq!(result[0], result[1]);
                assert_eq!(result[0], result[2]);
            }
        }
    }
    // Only 18 nodes, but the degree 65536 + 2 would wrap to two.
    // The true zero set contains 2, which has only one low bit clear.
    let x = cx.parse("x", &opts)?;
    let square = cx.mul(x, x)?;
    let mut power = square;
    for _ in 1..16 {
        power = cx.mul(power, power)?;
    }
    let product = cx.mul(power, square)?;
    let p = cx.eq(product, zero)?;
    assert_eq!(
        engine.simplify(&mut cx, p)?.expr,
        cx.parse("trunc<1>(x)==0", &opts)?
    );
    Ok(())
}

#[cfg(feature = "prove")]
mod proofs {
    use super::*;
    use bitwright::prove::{self, Config, Outcome, Question};
    use bitwright::solve::{self, CoreItem, Solver, Status, Tier};

    fn minimal() -> Config {
        Config::default()
            .with_strict(true)
            .with_max_nodes(1)
            .with_max_conflicts(0)
            .with_max_propagations(0)
            .with_samples(0)
            .with_enumeration_work(0)
            .with_algebra_work(0)
            .with_escalation(false)
    }

    #[test]
    fn word_proofs_and_certified_proofs_agree() -> Result<(), Error> {
        for (lhs, rhs) in [
            ("urem(x-urem(x,y),y)", "0"),
            ("srem(x-srem(x,-y),y)", "0"),
            ("udiv(urem(x,y|1),y|1)", "0"),
            ("sdiv(srem(x,y|1),y|1)", "0"),
            ("urem(urem(x,15),5)", "urem(x,5)"),
            ("srem(srem(x,-6),3)", "srem(x,3)"),
            ("(udiv(x,z)==udiv(y,z)) & (urem(x,z)==urem(y,z))", "x==y"),
            ("(sdiv(y,z)!=sdiv(x,z)) | (srem(y,z)!=srem(x,z))", "x!=y"),
            ("x*(x+(z|1))==y*(y+(z|1))", "(x==y)|((x+y)==-(z|1))"),
            ("x*x+x==y*y+y", "(x^y)+1<=u 1"),
            ("popcnt(x^y)==popcnt(x|y)", "(x&y)==0"),
            ("x^rotl(x,z)^rotr(x,x)==0", "x==0"),
            ("x*x+y*y+z*z==0", "(x|y|z)&MASK==0"),
        ] {
            for (w, mask) in [(4, "3"), (64, "0xffffffff")] {
                let mut cx = Context::new();
                let opts = ParseOptions::width(Width::new(w)?);
                let a = cx.parse(lhs, &opts)?;
                let b = cx.parse(&rhs.replace("MASK", mask), &opts)?;
                let p = cx.eq(a, b)?;
                if w == 64 {
                    let cfg = minimal();
                    let mut q = Question::valid(&mut cx, p, &cfg)?;
                    assert!(
                        matches!(q.solve(&mut cx, cfg.limits())?, Outcome::Proved(None)),
                        "{lhs}"
                    );
                    let stats = q.stats().simplification;
                    assert!(stats.decided && stats.spent.pass_work > 0, "{lhs}");
                } else {
                    // A certificate must be for the original assertion.
                    let cfg = Config::default()
                        .with_certificate(true)
                        .with_early_enumeration_bits(0);
                    let Outcome::Proved(Some(proof)) = prove::valid(&mut cx, p, &cfg)? else {
                        panic!("missing certificate for {lhs}");
                    };
                    proof.check().unwrap();
                    prove::lrat::check(&proof.clauses, &proof.lrat().unwrap()).unwrap();
                }
            }
        }
        Ok(())
    }

    #[test]
    fn split_projection_premises_keep_their_scope() -> Result<(), Error> {
        for signed in ["u", "s"] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::W64);
            let div = cx.parse(&format!("{signed}div(x,z)=={signed}div(y,z)"), &opts)?;
            let rem = cx.parse(&format!("{signed}rem(y,z)=={signed}rem(x,z)"), &opts)?;
            let eq = cx.parse("x==y", &opts)?;
            let mut path = Assumptions::new();
            path.assume_true(&mut cx, div)?;
            path.assume_true(&mut cx, rem)?;
            let cfg = minimal();
            let mut q = Question::valid_under(&mut cx, eq, Some(&path), &cfg)?;
            assert!(matches!(
                q.solve(&mut cx, cfg.limits())?,
                Outcome::Proved(None)
            ));
            assert!(q.stats().simplification.decided);
            let mut grouped = Assumptions::new();
            let opposed = cx.parse(&format!("({signed}div(x,z)<=s {signed}div(y,z)) & ({signed}div(y,z)<=s {signed}div(x,z))"), &opts)?;
            grouped.assume_true(&mut cx, opposed)?;
            grouped.assume_true(&mut cx, rem)?;
            assert!(matches!(
                prove::valid_under(&mut cx, eq, Some(&grouped), &cfg)?,
                Outcome::Proved(None)
            ));
            // Without the quotient premise, a common remainder does not suffice.
            let mut weaker = Assumptions::new();
            weaker.assume_true(&mut cx, rem)?;
            assert!(matches!(
                prove::valid_under(&mut cx, eq, Some(&weaker), &Config::default())?,
                Outcome::Refuted(_)
            ));
        }
        Ok(())
    }

    #[test]
    fn elimination_keeps_both_guards_and_their_original_indices() -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W64);
        let a = cx.parse("a*x==y*y", &opts)?;
        let b = cx.parse("c*x==z*z", &opts)?;
        let t = cx.parse("a*z*z==c*y*y", &opts)?;
        let other = cx.parse("unused==constant", &opts)?;
        let bad = cx.not(t)?;
        let mut scope = Assumptions::new();
        scope.assume_true(&mut cx, a)?;
        scope.assume_true(&mut cx, b)?;
        assert!(matches!(
            prove::valid_under(&mut cx, t, Some(&scope), &minimal())?,
            Outcome::Proved(None)
        ));
        let cfg = solve::Config::default()
            .with_prove(minimal())
            .with_slice(false)
            .with_minimize_cores(false)
            .with_probes(0);
        let mut solver = Solver::new(cfg);
        assert_eq!(
            solver.check_assuming(&mut cx, &[b, other, bad, a])?,
            Status::Unsat
        );
        let mut core = solver.unsat_core(&mut cx)?.unwrap();
        core.sort();
        assert_eq!(core, [0, 2, 3].map(CoreItem::Assumption));
        let mut weaker = Assumptions::new();
        weaker.assume_true(&mut cx, a)?;
        let Outcome::Refuted(model) =
            prove::valid_under(&mut cx, t, Some(&weaker), &Config::default())?
        else {
            panic!("missing counterexample when a premise is removed")
        };
        let check = cx.eval(&[a, t], &model[..])?;
        assert!(check[0].is_ones() && check[1].is_zero());
        Ok(())
    }

    #[test]
    fn split_core_keeps_both_order_bounds_and_ignores_unrelated_inputs() -> Result<(), Error> {
        let cfg = solve::Config::default()
            .with_prove(minimal())
            .with_slice(false)
            .with_minimize_cores(false)
            .with_probes(0);
        for (x, y) in [("x", "y"), ("sext<64>(x:32)", "sext<64>(y:32)")] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::W64);
            let mut solver = Solver::new(cfg.clone());
            let warm = cx.parse("w*w+w==110", &opts)?;
            assert_eq!(solver.check_assuming(&mut cx, &[warm])?, Status::Sat);
            let q = format!("sdiv({x},d)");
            let r = format!("sdiv({y},d)");
            let a = cx.parse(&format!("{q} <=u {r}"), &opts)?;
            let b = cx.parse(&format!("{r} <=u {q}"), &opts)?;
            let rem = cx.parse(&format!("(srem({x},d)^srem({y},d))==0"), &opts)?;
            for comparison in ["!=", "<u", "<s"] {
                let ne = cx.parse(&format!("{x}{comparison}{y}"), &opts)?;
                assert_eq!(
                    solver.check_assuming(&mut cx, &[ne, warm, rem, a, b])?,
                    Status::Unsat
                );
                let mut core = solver.unsat_core(&mut cx)?.unwrap();
                core.sort();
                assert_eq!(core, [0, 2, 3, 4].map(CoreItem::Assumption));
            }
        }
        Ok(())
    }

    fn check_deadlines(
        width: Width,
        terms: &[&str],
        proof: Config,
        expected: Status,
    ) -> Result<(), Error> {
        use bitwright::engine::{Clock, Deadline};
        use std::cell::Cell;
        struct Ticks(Cell<u64>);
        impl Clock for Ticks {
            fn now_ticks(&self) -> u64 {
                let tick = self.0.get();
                self.0.set(tick + 1);
                tick
            }
        }
        for limit in 0..16 {
            let mut cx = Context::new();
            let opts = ParseOptions::width(width);
            let assertions = terms
                .iter()
                .map(|s| cx.parse(s, &opts))
                .collect::<Result<Vec<_>, _>>()?;
            let cfg = solve::Config::default()
                .with_probes(0)
                .with_halves(false)
                .with_hensel(false)
                .with_affine_bits(false)
                .with_solve_equations(false)
                .with_minimize_cores(false)
                .with_slice(false)
                .with_quick(None)
                .with_prove(proof);
            let mut solver = Solver::new(cfg).with_answers(solve::Answers::new());
            let ticks = Ticks(Cell::new(0));
            let deadline = Deadline::new(&ticks, limit);
            let status = solver.check_within(&mut cx, &assertions, Some(deadline))?;
            if ticks.0.get() > limit {
                assert_eq!(status, Status::Unknown(prove::Unknown::Deadline));
                assert!(solver.answers().unwrap().is_empty());
            }
            assert_eq!(solver.check_assuming(&mut cx, &assertions)?, expected);
        }
        Ok(())
    }

    #[test]
    fn projection_conflict_never_caches_a_proof_after_timeout() -> Result<(), Error> {
        check_deadlines(
            Width::W32,
            &["udiv(x,z)==udiv(y,z)", "urem(y,z)==urem(x,z)", "x!=y"],
            minimal().with_respell(true),
            Status::Unsat,
        )
    }

    #[test]
    fn packed_predicates_respect_parent_search_limits() -> Result<(), Error> {
        let proof = minimal()
            .with_max_nodes(100_000)
            .with_max_conflicts(10_000)
            .with_simplify(false)
            .with_sweeping(false)
            .with_case_splits(0)
            .with_exhaustive_inputs(0)
            .with_early_enumeration_bits(0)
            .with_opaque_checks(false);
        let packed = "let a=trunc<8>(x); concat(a*a,a*a)";
        let mut cx = Context::new();
        let goal = cx.parse(
            &format!("{packed}!=0x505"),
            &ParseOptions::width(Width::W16),
        )?;
        // A lane proof must not silently turn zero propagations into 16K.
        assert!(matches!(
            prove::valid(&mut cx, goal, &proof)?,
            Outcome::Unknown(_)
        ));
        for (relation, expected) in [("==0x505", Status::Unsat), ("!=0x909", Status::Sat)] {
            check_deadlines(
                Width::W16,
                &[&format!("{packed}{relation}")],
                proof.with_max_propagations(16_384),
                expected,
            )?;
        }
        Ok(())
    }

    #[test]
    fn grouped_zero_bounds_use_the_original_core_indices() -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W32);
        let q = cx.parse("sdiv(x,d)==sdiv(y,d)", &opts)?;
        let delta = cx.parse("srem(x,d)-srem(y,d)", &opts)?;
        let zero = cx.zero(Width::W32)?;
        let lo = cx.sle(zero, delta)?;
        let hi = cx.sle(delta, zero)?;
        let r = cx.and(lo, hi)?;
        let ne = cx.parse("x!=y", &opts)?;
        let unused = cx.parse("x!=z", &opts)?;
        let mut solver = Solver::new(
            solve::Config::default()
                .with_prove(minimal())
                .with_quick(Some(solve::Config::quick_default().with_max_nodes(1)))
                .with_minimize_cores(false)
                .with_probes(0),
        );
        solver.assert(&cx, unused)?;
        assert_eq!(solver.check_assuming(&mut cx, &[q, r, ne])?, Status::Unsat);
        let mut core = solver.unsat_core(&mut cx)?.unwrap();
        core.sort();
        assert_eq!(core, [0, 1, 2].map(CoreItem::Assumption));
        let mut scope = Assumptions::new();
        scope.assume_true(&mut cx, r)?;
        let bad = cx.and(q, ne)?;
        let goal = cx.not(bad)?;
        let result = prove::valid_under(&mut cx, goal, Some(&scope), &minimal())?;
        assert!(matches!(result, Outcome::Proved(None)));
        // A widening of a difference also preserves its zero test.
        // Only this one observation is supplied as an external premise.
        let eq = cx.parse("sext<33>(sdiv(x,d)-sdiv(y,d))==0:33", &opts)?;
        let mut scope = Assumptions::new();
        scope.assume_true(&mut cx, eq)?;
        let goal = cx.parse("~((srem(x,d)==srem(y,d)) & (x!=y))", &opts)?;
        let result = prove::valid_under(&mut cx, goal, Some(&scope), &minimal())?;
        assert!(matches!(result, Outcome::Proved(None)));
        Ok(())
    }

    #[test]
    fn incompatible_projection_bounds_have_real_models() -> Result<(), Error> {
        for rem in ["urem(x,z)==urem(y,z)", "srem(x,z)==srem(y,z)"] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::new(4)?);
            let mut solver = Solver::new(solve::Config::default().with_probes(0));
            let assertions = [
                "x!=y",
                rem,
                "udiv(x,z)<=u udiv(y,z)",
                "udiv(y,z)<=s udiv(x,z)",
            ];
            for src in assertions {
                let p = cx.parse(src, &opts)?;
                solver.assert(&cx, p)?;
            }
            assert_eq!(solver.check(&mut cx)?, Status::Sat);
        }
        Ok(())
    }

    #[test]
    fn word_proofs_remember_answers_without_training_search() -> Result<(), Error> {
        use solve::{Answers, DecidedBy};
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W8);
        let cfg = solve::Config::default()
            .with_prove(minimal())
            .with_probes(0);
        let quick = solve::Config::quick_default();
        for training in [
            cfg.clone(),
            cfg.clone().with_quick(None),
            cfg.clone().with_quick(Some(quick.with_max_nodes(0))),
            cfg.clone().with_quick(Some(quick.with_max_conflicts(0))),
            cfg.clone().with_quick(Some(quick.with_max_propagations(0))),
        ] {
            let mut s = Solver::new(training).with_answers(Answers::new());
            let mut examples = vec![];
            for i in 0..4 {
                let p = cx.parse(
                    &format!("(popcnt(x{i}&y)==popcnt(x{i}|y))!=(x{i}==y)"),
                    &opts,
                )?;
                assert_eq!(s.check_assuming(&mut cx, &[p])?, Status::Unsat);
                examples.push(p);
            }
            let saved = Answers::from_text(&s.answers().unwrap().to_text()).unwrap();
            let mut other = Solver::new(cfg.clone()).with_answers(saved);
            for p in examples {
                assert_eq!(other.check_assuming(&mut cx, &[p])?, Status::Unsat);
                assert_eq!(other.decided_by(), Some(DecidedBy::Remembered));
            }
            // The same shape with another operand needs the quick search.
            let near = cx.parse("(popcnt(x&y)==popcnt(x|z))!=(x==y)", &opts)?;
            assert_eq!(other.check_assuming(&mut cx, &[near])?, Status::Sat);
            assert!(!other.value(&mut cx, near)?.unwrap().is_zero());
        }
        Ok(())
    }

    #[test]
    fn fast_proof_preserves_core_indices_and_opt_out() -> Result<(), Error> {
        let mut cx = Context::new();
        let bad = cx.parse(
            "(x*x+y*y==0)!=((x|y)&0xffffffff==0)",
            &ParseOptions::width(Width::W64),
        )?;
        let cfg = solve::Config::default()
            .with_prove(minimal())
            .with_quick(Some(solve::Config::quick_default().with_max_nodes(1)))
            .with_probes(0);
        let mut s = Solver::new(cfg.clone());
        assert_eq!(s.check_assuming(&mut cx, &[bad])?, Status::Unsat);
        assert_eq!(s.tier(), Some(Tier::Simplifier));
        assert_eq!(s.unsat_core(&mut cx)?, Some(vec![CoreItem::Assumption(0)]));
        assert_eq!(s.check(&mut cx)?, Status::Sat);
        s.push();
        s.assert(&cx, bad)?;
        assert_eq!(s.check(&mut cx)?, Status::Unsat);
        assert_eq!(s.unsat_core(&mut cx)?, Some(vec![CoreItem::Assertion(0)]));
        s.pop(1)?;
        assert_eq!(s.check(&mut cx)?, Status::Sat);
        let mut off = Solver::new(cfg.with_prove(minimal().with_simplify(false)));
        assert!(matches!(
            off.check_assuming(&mut cx, &[bad])?,
            Status::Unknown(_)
        ));
        Ok(())
    }
}
