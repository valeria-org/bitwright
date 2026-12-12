use bitwright::engine::{Engine, Remembered, Rewrite, Run, Site, Strategy};
use bitwright::ext::{ExtInverse, ExtOp, ExtSig, ExtTraits, InverseArg, Invertible, Registry};
use bitwright::{BinOp, BitVec, Context, ContextConfig, Expr, KnownBits, SymbolKey, View, Width};
use std::sync::Arc;
// The builder swaps only the first two operands of equal width. This fixture
// is commutative under exactly that convention. In the mixed signatures,
// the source widths determine whether the third operand is complemented.
struct Triple;
fn apply(a: Width, b: Width, c: BitVec) -> BitVec {
    if a.bits() <= b.bits() {
        c
    } else {
        BitVec::apply_bin(BinOp::Xor, &c, &BitVec::ones(c.width())).unwrap()
    }
}
impl ExtOp for Triple {
    fn name(&self) -> &str {
        "audit.op"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [a, b, c]
                if [*a, *b, *c]
                    .into_iter()
                    .all(|w| w == Width::W8 || w == Width::W16) =>
            {
                Ok(ExtSig::new(&[("out", *c)]))
            }
            _ => Err("8 or 16-bit triple".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = apply(args[0].width(), args[1].width(), args[2]);
    }
    fn traits(&self) -> ExtTraits {
        ExtTraits::default().with_commutative(true)
    }
    fn invertible(&self, _: u8, arg: u8, _: &[KnownBits]) -> Invertible {
        if arg == 2 {
            Invertible::Bijective
        } else {
            Invertible::No
        }
    }
    fn invert(&self, _: u8, arg: u8, args: &[BitVec], v: &BitVec) -> Option<BitVec> {
        (arg == 2).then(|| apply(args[0].width(), args[1].width(), *v))
    }
}
struct Opaque;
impl ExtOp for Opaque {
    fn name(&self) -> &str {
        "audit.opaque"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [a] => Ok(ExtSig::new(&[("out", *a)])),
            _ => Err("one".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = args[0]
    }
    fn traits(&self) -> ExtTraits {
        ExtTraits::default().with_opaque(true)
    }
}
// XOR with a declared left inverse whose argument order differs from
// the builder's canonical order for X(m, X(a, m)).
struct Cxor;
impl ExtOp for Cxor {
    fn name(&self) -> &str {
        "audit.xor"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [a, b] if a == b => Ok(ExtSig::new(&[("out", *a)])),
            _ => Err("two equal width".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::apply_bin(BinOp::Xor, &args[0], &args[1]).unwrap();
    }
    fn traits(&self) -> ExtTraits {
        ExtTraits::default().with_commutative(true)
    }
    fn invertible(&self, _: u8, _: u8, _: &[KnownBits]) -> Invertible {
        Invertible::Bijective
    }
    fn invert(&self, _: u8, arg: u8, args: &[BitVec], v: &BitVec) -> Option<BitVec> {
        BitVec::apply_bin(BinOp::Xor, &args[1 - arg as usize], v).ok()
    }
    fn inverse(&self, output: u8, arg: u8) -> Option<ExtInverse> {
        (output == 0 && arg == 0)
            .then(|| ExtInverse::new("audit.xor", 0, &[InverseArg::Arg(1), InverseArg::Output]))
    }
}

struct Flag;
impl ExtOp for Flag {
    fn name(&self) -> &str {
        "audit.flag"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [a, b] if a == b => Ok(ExtSig::new(&[("out", Width::W1)])),
            _ => Err("same width pair".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::from_bool(args[0] == args[1]);
    }
}
pub fn run() -> crate::Result {
    let reg = Arc::new(
        Registry::builder()
            .register(Triple)?
            .register(Opaque)?
            .register(Cxor)?
            .register(Flag)?
            .build(),
    );
    let mut cx = Context::with_registry(ContextConfig::default(), reg.clone());
    let eng = Engine::standard();
    let opts = bitwright::ParseOptions::width(Width::W8);
    let src = "@audit.op(a:8,b:16,x:8) == @audit.op(b,a,y:8)";
    {
        let mut f = Context::with_registry(ContextConfig::default(), reg.clone());
        let a = f.parse(src, &opts)?;
        let b = f.parse("x == y", &opts)?;
        let eq = f.cmp(bitwright::CmpOpExt::Eq, a, b)?;
        let control = bitwright::prove::valid(
            &mut f,
            eq,
            &bitwright::prove::Config::default().with_simplify(false),
        )?;
        println!("no simplification control {:?}", control);
        let valid = bitwright::prove::valid(&mut f, eq, &Default::default())?;
        let equal = bitwright::prove::equal(&mut f, a, b, &Default::default())?;
        println!("prove::valid = {:?}, prove::equal = {:?}", valid, equal);
    }
    let e = cx.parse(src, &opts)?;
    let v = eng.simplify(&mut cx, e)?.expr;
    let env = [
        ("a", Width::W8),
        ("b", Width::W16),
        ("x", Width::W8),
        ("y", Width::W8),
    ]
    .map(|(k, w)| (SymbolKey::from(k), BitVec::zero(w)));
    let ans = cx.eval(&[e, v], &env[..])?;
    println!(
        "{} -> {}. all zero: {:?}",
        cx.display(e),
        cx.display(v),
        ans
    );
    let mut mem = Remembered::new().with_min_tree(2);
    let n = cx.parse("x + y - y", &opts)?;
    let opaque = cx.ext_output(reg.id("audit.opaque").unwrap(), 0, &[n])?;
    let stdout = eng.simplify(&mut cx, opaque)?.expr;
    let r = eng
        .run_remembering(&mut cx, &[n], Run::default(), &mut mem)?
        .roots[0]
        .expr;
    let mut mem = Remembered::from_text(&mem.to_text())?.with_min_tree(2);
    let rr = eng
        .run_remembering(&mut cx, &[opaque], Run::default(), &mut mem)?
        .roots[0]
        .expr;
    println!(
        "cache {} -> {}. {} -> std {} vs remembered {} hits {}",
        cx.display(n),
        cx.display(r),
        cx.display(opaque),
        cx.display(stdout),
        cx.display(rr),
        mem.hits()
    );
    for src in [
        "select(x == 1, @audit.opaque(x), y)",
        "select(x == 1, @audit.opaque(x + y), y)",
        "@audit.xor(m,x) == @audit.xor(a,m)",
        "@audit.xor(x,m) == @audit.xor(y,m)",
        "@audit.xor(m,@audit.xor(a,m))",
        "@audit.xor(m,@audit.xor(x,m))",
        "select(t:1,@audit.xor(x,m),@audit.xor(y,m))",
    ] {
        let n = cx.parse(src, &opts)?;
        let r = eng.simplify(&mut cx, n)?.expr;
        println!(
            "src {} -> built {} -> std {}",
            src,
            cx.display(n),
            cx.display(r)
        );
    }
    for k in [1, 3] {
        let n = cx.parse(&format!("@audit.xor(x+{k},x+y)"), &opts)?;
        let h = cx.shape_hashes(&[n])?[0];
        println!("{} -> {h:016x}", cx.display(n));
    }
    for s in [
        "select(t:1,85:8,170:8)^1",
        "@audit.xor(select(t:1,85:8,170:8),1)",
        "@audit.xor(select(t:1,85:8,170:8),select(t:1,170:8,85:8))",
    ] {
        let n = cx.parse(s, &opts)?;
        let r = eng.simplify(&mut cx, n)?.expr;
        let en = cx.enumerate_values(n, 2)?;
        println!("{} -> {}. enum2: {:?}", cx.display(n), cx.display(r), en);
    }
    for s in [
        "@audit.flag(p,q) ^ 1",
        "@audit.opaque(@audit.flag(p,q) ^ 1)",
        "@audit.opaque(@audit.flag(p,q) ^ 1:1)",
        "@audit.opaque(@audit.flag(p:8,q:8) ^ 1)",
    ] {
        let mut f = Context::with_registry(ContextConfig::default(), reg.clone());
        println!("{} result {:?}", s, f.parse(s, &opts));
    }
    struct Distinct;
    impl ExtOp for Distinct {
        fn name(&self) -> &str {
            "audit.distinct"
        }
        fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
            match args {
                [a, b, c] if *a == Width::W64 && *b == Width::W8 && *c == Width::W1 => {
                    Ok(ExtSig::new(&[("out", *a)]))
                }
                _ => Err("64,8,1".into()),
            }
        }
        fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
            out[0] = args[0]
        }
    }
    println!(
        "distinct 64/8/1: {:?}",
        Registry::builder().register(Distinct)
    );
    selectors(reg)
}

// Trial only. A shared guard permits two concrete tuples for any total,
// nonopaque host operation, even when it supplies no expansion.
struct ConstantArms;
impl Rewrite for ConstantArms {
    fn name(&self) -> &str {
        "audit.constant_arms"
    }

    fn rewrite(&self, site: &mut Site<'_>, e: Expr) -> Option<Expr> {
        let View::Ext { op, output, args } = site.view(e)? else {
            return None;
        };
        if site.context().registry()?.op(op)?.traits().opaque {
            return None;
        }
        let mut yes = args.as_slice().to_vec();
        let mut no = yes.clone();
        let mut guard = None;
        for (i, &arg) in args.as_slice().iter().enumerate() {
            match site.view(arg)? {
                View::Const(_) => continue,
                View::Select { cond, then, els } if guard.is_none_or(|g| g == cond) => {
                    site.as_const(then)?;
                    site.as_const(els)?;
                    guard = Some(cond);
                    yes[i] = then;
                    no[i] = els;
                }
                _ => return None,
            }
        }
        let guard = guard?;
        let t = site.ext(op, output.into(), &yes)?;
        let f = site.ext(op, output.into(), &no)?;
        site.select(guard, t, f)
    }
}

fn selectors(reg: Arc<Registry>) -> crate::Result {
    let trial = Engine::builder()
        .builtin()
        .strategy(Strategy::standard().with_rule_groups(&["host"]))
        .allow_unproven(true)
        .rewrite(Arc::new(ConstantArms))
        .build()?;
    for src in [
        "@audit.xor(select(t:1,85:8,170:8),1)",
        "@audit.xor(select(t:1,85:8,170:8),select(t,170:8,85:8))",
        "@audit.xor(select(t:1,85:8,170:8),select(u:1,170:8,85:8))",
        "@audit.opaque(select(t:1,85:8,170:8))",
    ] {
        let mut c = Context::with_registry(ContextConfig::default(), reg.clone());
        let e = c.parse(src, &bitwright::ParseOptions::width(Width::W8))?;
        let out = trial.run(&mut c, &[e], Run::default())?;
        let r = out.roots[0].expr;
        for i in 0..4 {
            let env = [
                (SymbolKey::from("t"), BitVec::from_bool(i & 1 != 0)),
                (SymbolKey::from("u"), BitVec::from_bool(i & 2 != 0)),
            ];
            let v = c.eval(&[e, r], &env[..])?;
            assert_eq!(v[0], v[1]);
        }
        let cover = c.enumerate_values(r, 2)?;
        println!(
            "host trial {src} -> {}  hits {}  cover {cover:?}",
            c.display(r),
            out.stats.host.changed
        );
    }
    Ok(())
}
