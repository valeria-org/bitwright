use bitwright::engine::{Engine, Run};
use bitwright::{BitVec, Context, ParseOptions, SymbolKey, Width};

// Return the signed integer represented by the low n bits.
fn signed(v: i64, n: u16) -> i64 {
    let sign = 1 << (n - 1);
    ((v & (2 * sign - 1)) ^ sign) - sign
}

// Cross-check the stock strategies and the coverage guarantees of both fact APIs.
fn small() {
    let engines = [
        Engine::standard(),
        Engine::deobfuscate(),
        Engine::compile(),
        Engine::decompile(),
    ];
    let mut expressions = 0;
    let mut assignments = 0;
    let mut bad = [0; 5];
    let mut wrong_facts = 0;
    let mut wrong_sets = 0;
    let mut covers = 0;
    for n in 1..=5u16 {
        for m in [n + 1, n + 4, 16] {
            let w = Width::new(n).unwrap();
            let mask = (1i64 << m) - 1;
            let extend = |v, s| if s { signed(v, n) & mask } else { v };
            let mut probe = |src: String, boolean: bool, f: &dyn Fn(i64, i64) -> i64| {
                let mut cx = Context::new();
                let input = cx
                    .parse(&src, &ParseOptions::width(Width::new(m).unwrap()))
                    .unwrap();
                let mut roots = vec![input];
                for engine in &engines {
                    roots.push(engine.simplify(&mut cx, input).unwrap().expr);
                }
                let facts = cx.facts(input).unwrap();
                let cover = cx.enumerate_values(input, 32).unwrap();
                covers += usize::from(cover.is_some());
                let mut first = [true; 5];
                expressions += 1;
                let mut env = [
                    (SymbolKey::from("x"), BitVec::zero(w)),
                    (SymbolKey::from("y"), BitVec::zero(w)),
                ];
                for x in 0..1 << n {
                    env[0].1 = BitVec::wrapping_from_u64(w, x as u64);
                    for y in 0..if src.contains('y') { 1 << n } else { 1 } {
                        env[1].1 = BitVec::wrapping_from_u64(w, y as u64);
                        let want = BitVec::wrapping_from_u64(
                            if boolean {
                                Width::W1
                            } else {
                                Width::new(m).unwrap()
                            },
                            (f(x, y) & mask) as u64,
                        );
                        let values = cx.eval(&roots, &env[..]).unwrap();
                        assignments += 1;
                        wrong_facts += usize::from(!facts.contains(&want));
                        wrong_sets +=
                            usize::from(cover.as_ref().is_some_and(|set| !set.contains(&want)));
                        for (i, &v) in values.iter().enumerate() {
                            if v != want {
                                bad[i] += 1;
                                if first[i] && bad[i] < 30 {
                                    println!(
                                        "mismatch {i} {src} -> {} x={x} y={y} got {v} expected {want}",
                                        cx.display(roots[i])
                                    );
                                }
                                first[i] = false;
                            }
                        }
                    }
                }
            };
            for a in [false, true] {
                let ca = if a { "sext" } else { "zext" };
                let left = format!("{ca}<{m}>(x:{n})");
                probe(left.clone(), false, &|x, _| extend(x, a));
                probe(format!("{ca}<{m}>(popcnt(x:{n})) == {n}"), true, &|x, _| {
                    i64::from(extend(x.count_ones() as i64, a) == i64::from(n))
                });
                probe(format!("{ca}<{m}>(popcnt(x:{n})) != {n}"), true, &|x, _| {
                    i64::from(extend(x.count_ones() as i64, a) != i64::from(n))
                });
                for b in [false, true] {
                    let cb = if b { "sext" } else { "zext" };
                    let right = format!("{cb}<{m}>(y:{n})");
                    for op in [
                        "&", "|", "^", "+", "-", "*", "<<", ">>u", ">>s", "udiv", "urem", "sdiv",
                        "srem", "==", "!=", "<u", "<=u", "<s", "<=s",
                    ] {
                        let expr = if op.ends_with("div") || op.ends_with("rem") {
                            format!("{op}({left}, {right})")
                        } else {
                            format!("{left} {op} {right}")
                        };
                        let boolean = matches!(op, "==" | "!=" | "<u" | "<s" | "<=u" | "<=s");
                        probe(expr, boolean, &|x, y| {
                            let (u, v) = (extend(x, a), extend(y, b));
                            let (s, t) = (signed(u, m), signed(v, m));
                            match op {
                                "&" => u & v,
                                "|" => u | v,
                                "^" => u ^ v,
                                "+" => u + v,
                                "-" => u - v,
                                "*" => u * v,
                                "<<" => u << v.min(m.into()),
                                ">>u" => u >> v.min(m.into()),
                                ">>s" => s >> v.min(m.into()),
                                "udiv" => {
                                    if v == 0 {
                                        mask
                                    } else {
                                        u / v
                                    }
                                }
                                "urem" => {
                                    if v == 0 {
                                        u
                                    } else {
                                        u % v
                                    }
                                }
                                "sdiv" => {
                                    if t != 0 {
                                        s / t
                                    } else if s < 0 {
                                        1
                                    } else {
                                        -1
                                    }
                                }
                                "srem" => {
                                    if t == 0 {
                                        s
                                    } else {
                                        s % t
                                    }
                                }
                                "==" => i64::from(u == v),
                                "!=" => i64::from(u != v),
                                "<u" => i64::from(u < v),
                                "<s" => i64::from(s < t),
                                "<=u" => i64::from(u <= v),
                                "<=s" => i64::from(s <= t),
                                _ => unreachable!(),
                            }
                        });
                    }
                }
            }
        }
    }
    println!(
        "expressions {expressions}, inputs {assignments}, mismatches [input,standard,deobfuscate,compile,decompile] {bad:?}, wrong facts {wrong_facts}, covers {covers}, wrong cover members omitted {wrong_sets}"
    );
    assert_eq!((bad, wrong_facts, wrong_sets), ([0; 5], 0, 0));
}

// Predict every requested output bit directly from the source limbs and sign.
fn wide() {
    let mut total = 0;
    let mut bad = 0;
    let mut missed = 0;
    let engine = Engine::standard();
    for n in [
        1, 2, 7, 8, 31, 32, 63, 64, 65, 127, 128, 129, 255, 256, 257, 511,
    ] {
        for m in [8, 16, 32, 64, 65, 128, 129, 256, 512]
            .into_iter()
            .filter(|&m| m > n)
        {
            for sign in [false, true] {
                let mut c = Context::new();
                let src = Width::new(n).unwrap();
                let dst = Width::new(m).unwrap();
                let x = c.symbol("x", src).unwrap();
                let a = if sign { c.sext(x, dst) } else { c.zext(x, dst) }.unwrap();
                let mut cases = vec![(a, 0, m)];
                for lo in [0, n / 2, n - 1, n, m - 1] {
                    for size in [1, (m - lo).div_ceil(2), m - lo] {
                        let e = c.extract(a, lo, Width::new(size).unwrap()).unwrap();
                        if !cases.contains(&(e, lo, size)) {
                            cases.push((e, lo, size));
                        }
                    }
                }
                for (e, lo, size) in cases {
                    let y = engine.simplify(&mut c, e).unwrap().expr;
                    let f = c.facts(e).unwrap();
                    for fill in [0, u64::MAX, 0x55aa55aa55aa55aa, 0xaa55aa55aa55aa55] {
                        for top in [false, true] {
                            let mut bits = [fill; 8];
                            let limb = &mut bits[usize::from((n - 1) / 64)];
                            let bit = 1 << ((n - 1) % 64);
                            if top {
                                *limb |= bit
                            } else {
                                *limb &= !bit
                            }
                            let v = BitVec::wrapping_from_limbs(src, &bits);
                            let mut expected = [0u64; 8];
                            for i in 0..size {
                                let j = lo + i;
                                let set = if j < n {
                                    bits[usize::from(j / 64)] >> (j % 64) & 1 != 0
                                } else {
                                    sign && top
                                };
                                if set {
                                    expected[usize::from(i / 64)] |= 1 << (i % 64);
                                }
                            }
                            let want =
                                BitVec::wrapping_from_limbs(Width::new(size).unwrap(), &expected);
                            let env = [(SymbolKey::from("x"), v)];
                            let got = c.eval(&[e, y], &env[..]).unwrap();
                            bad += usize::from(got != [want, want]);
                            missed += usize::from(!f.contains(&want));
                            total += 1;
                        }
                    }
                }
            }
        }
    }
    println!("boundary cases {total}, wrong expression pairs {bad}, wrong facts {missed}");
    assert_eq!((bad, missed), (0, 0));
}

fn reliance() -> crate::Result {
    use bitwright::Assumptions;
    use bitwright::engine::{Phase, Strategy};
    let mut c = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let guard = c.parse("(y:8 & 15) == 0", &opts)?;
    let input = c.parse(
        "extract<4,8>(zext<16>(concat(x:4,0:4))*zext<16>(y:8))",
        &opts,
    )?;
    let mut a = Assumptions::new();
    let id = a.assume_true(&mut c, guard)?;
    let env = [
        (SymbolKey::from("x"), BitVec::one(Width::new(4)?)),
        (SymbolKey::from("y"), BitVec::one(Width::W8)),
    ];
    for engine in [
        Engine::standard(),
        Engine::deobfuscate(),
        Engine::compile(),
        Engine::decompile(),
    ] {
        let out = engine
            .run(&mut c, &[input], Run::default().with_assumptions(&a))?
            .roots[0];
        let values = c.eval(&[input, out.expr], &env[..])?;
        println!(
            "{}  {}  guard reported {}  off-path original/result {values:?}",
            engine.strategy().name,
            c.display(out.expr),
            out.relies_on.may_use(id)
        );
    }
    let compares = Engine::builder()
        .builtin()
        .strategy(Strategy::new("compare", vec![Phase::Compares]))
        .build()?;
    let mut c = Context::new();
    let e = c.parse("sext<8>(popcnt(x:2)) == 2", &opts)?;
    let env = [(SymbolKey::from("x"), BitVec::ones(Width::new(2)?))];
    for engine in [compares, Engine::standard()] {
        let y = engine.simplify(&mut c, e)?.expr;
        let values = c.eval(&[e, y], &env[..])?;
        println!("{} -> {}  x=3 {values:?}", c.display(e), c.display(y));
    }
    Ok(())
}

fn reuse() -> crate::Result {
    use bitwright::engine::{Phase, Strategy};
    let casts = Engine::builder()
        .builtin()
        .strategy(Strategy::new("casts", vec![Phase::Casts]))
        .build()?;
    for (n, pad) in [(256, 0), (512, 0), (1024, 0), (1024, 5000), (2048, 0)] {
        let mut cx = Context::new();
        let wide = cx.symbol("x", Width::W32)?;
        let narrow = cx.trunc(wide, Width::W16)?;
        let mut roots = vec![];
        for i in 0..n {
            let k = cx.constant_u64(Width::W16, 0x8001 + i)?;
            roots.push(cx.add(narrow, k)?);
        }
        for i in 0..pad {
            cx.constant_u64(Width::W64, 0x100000 + i)?;
        }
        let before = cx.len();
        let out = casts.run(&mut cx, &roots, Run::default())?;
        let changed = out.roots.iter().filter(|o| o.changed).count();
        println!(
            "roots {n} padding {pad} arena {before} -> {} pass_work {} changed {changed}",
            cx.len(),
            out.stats.pass_work
        );
    }
    for size in [4095, 4096] {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W32);
        let a = cx.parse("(x + 0x12340055) ^ z", &o)?;
        let b = cx.parse("trunc<8>(x) + 85", &o)?;
        for i in cx.len()..size {
            cx.constant_u64(Width::W64, 0x100000 + i as u64)?;
        }
        let out = casts.run(&mut cx, &[a, b], Run::default())?;
        println!(
            "arena {size}  {} -> {}",
            cx.display(b),
            cx.display(out.roots[1].expr)
        );
    }
    Ok(())
}
pub fn run() -> crate::Result {
    small();
    wide();
    reliance()?;
    reuse()
}
