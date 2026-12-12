//! Commutativity is a property of a particular signature's first two operands.

use std::sync::Arc;

use bitwright::engine::Engine;
use bitwright::ext::{ExtInverse, ExtOp, ExtSig, ExtTraits, InverseArg, Invertible, Registry};
use bitwright::{
    BinOp, BitVec, Context, ContextConfig, Expr, KnownBits, ParseOptions, Query, SymbolKey, Truth,
    Width,
};

fn context(op: impl ExtOp) -> Context {
    let registry = Registry::builder().register(op).unwrap().build();
    Context::with_registry(ContextConfig::default(), Arc::new(registry))
}

fn parse(cx: &mut Context, src: &str) -> Expr {
    cx.parse(src, &ParseOptions::width(Width::W8)).unwrap()
}

/// Symmetric for equal widths, bijective in the third argument. Exchanging unequal
/// widths changes the function from identity to complement or vice versa.
struct Mixed;

impl Mixed {
    fn apply(args: &[BitVec], z: BitVec) -> BitVec {
        if args[0].width() <= args[1].width() {
            z
        } else {
            BitVec::apply_bin(BinOp::Xor, &z, &BitVec::ones(z.width())).unwrap()
        }
    }
}

impl ExtOp for Mixed {
    fn name(&self) -> &str {
        "sym.mixed"
    }

    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [_, _, z] if args.iter().all(|w| matches!(*w, Width::W8 | Width::W16)) => {
                Ok(ExtSig::new(&[("out", *z)]))
            }
            _ => Err("three 8- or 16-bit operands".into()),
        }
    }

    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = Self::apply(args, args[2]);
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
        (arg == 2).then(|| Self::apply(args, *v))
    }

    fn inverse(&self, output: u8, arg: u8) -> Option<ExtInverse> {
        (output == 0 && arg == 2).then(|| {
            ExtInverse::new(
                "sym.mixed",
                0,
                &[InverseArg::Arg(0), InverseArg::Arg(1), InverseArg::Output],
            )
        })
    }
}

#[test]
fn mixed_widths_cannot_trade_places_in_equality_or_inverse_matching() {
    let mut cx = context(Mixed);
    let p = parse(&mut cx, "@sym.mixed(a:8,b:16,x) == @sym.mixed(b,a,y)");
    let q = parse(&mut cx, "x == y");
    let simplified = Engine::standard().simplify(&mut cx, p).unwrap().expr;
    let wrong = parse(&mut cx, "@sym.mixed(a,b,@sym.mixed(b,a,x))");
    let right = parse(&mut cx, "@sym.mixed(a,b,@sym.mixed(a,b,x))");
    assert_eq!(right, parse(&mut cx, "x"));
    let env = [
        ("a", Width::W8),
        ("b", Width::W16),
        ("x", Width::W8),
        ("y", Width::W8),
    ]
    .map(|(key, w)| (SymbolKey::from(key), BitVec::zero(w)));
    let values = cx.eval(&[p, simplified, q, wrong], &env[..]).unwrap();
    assert_eq!(
        values,
        [
            BitVec::from_bool(false),
            BitVec::from_bool(false),
            BitVec::from_bool(true),
            BitVec::ones(Width::W8)
        ]
    );

    #[cfg(feature = "prove")]
    {
        use bitwright::prove::{self, Outcome};
        let outcome = prove::equal(&mut cx, p, q, &Default::default()).unwrap();
        assert!(matches!(outcome, Outcome::Refuted(_)), "{outcome:?}");
    }
}

/// Slot one declares injectivity, slot zero a round trip. Canonicalization can put
/// the common argument in either slot of the inner and outer calls independently.
struct Xor;

impl ExtOp for Xor {
    fn name(&self) -> &str {
        "sym.xor"
    }

    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [a, b] if a == b => Ok(ExtSig::new(&[("out", *a)])),
            _ => Err("two equal width operands".into()),
        }
    }

    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::apply_bin(BinOp::Xor, &args[0], &args[1]).unwrap();
    }

    fn traits(&self) -> ExtTraits {
        ExtTraits::default().with_commutative(true)
    }

    fn invertible(&self, _: u8, arg: u8, _: &[KnownBits]) -> Invertible {
        if arg == 1 {
            Invertible::Bijective
        } else {
            Invertible::No
        }
    }

    fn invert(&self, _: u8, arg: u8, args: &[BitVec], v: &BitVec) -> Option<BitVec> {
        (arg == 1).then(|| BitVec::apply_bin(BinOp::Xor, &args[0], v).unwrap())
    }

    fn inverse(&self, output: u8, arg: u8) -> Option<ExtInverse> {
        (output == 0 && arg == 0)
            .then(|| ExtInverse::new("sym.xor", 0, &[InverseArg::Arg(1), InverseArg::Output]))
    }
}

#[test]
fn equal_widths_cancel_in_either_order_with_the_same_parameter() {
    let mut cx = context(Xor);
    let p = parse(&mut cx, "@sym.xor(m,x) == @sym.xor(a,m)");
    let q = parse(&mut cx, "a == x");
    assert_eq!(Engine::standard().simplify(&mut cx, p).unwrap().expr, q);
    let a = parse(&mut cx, "a");
    let x = parse(&mut cx, "x");
    assert_eq!(parse(&mut cx, "@sym.xor(m,@sym.xor(a,m))"), a);
    assert_eq!(parse(&mut cx, "@sym.xor(m,@sym.xor(x,m))"), x);
    assert_ne!(parse(&mut cx, "@sym.xor(n,@sym.xor(x,m))"), x);
}

#[test]
fn a_declaration_in_the_other_slot_retains_its_fixed_argument() {
    let mut cx = context(Xor);
    let e = parse(&mut cx, "@sym.xor(a,m)");
    let a = parse(&mut cx, "a");
    assert_eq!(
        cx.prove(Query::Bijective { e, of: a }).unwrap(),
        Truth::True
    );
    for (source, expected) in [
        ("@sym.xor(a,m) == @sym.xor(b,m)", "a == b"),
        ("@sym.xor(a,7) == 3", "a == 4"),
    ] {
        let p = parse(&mut cx, source);
        let q = parse(&mut cx, expected);
        assert_eq!(Engine::standard().simplify(&mut cx, p).unwrap().expr, q);
    }
}

#[test]
fn shapes_sort_only_swappable_children_and_keep_the_third() {
    let mut cx = context(Mixed);
    let roots = [
        "@sym.mixed(x+1,x+y,z)",
        "@sym.mixed(x+3,x+y,z)",
        "@sym.mixed(x+1,x+y,z+1)",
        "@sym.mixed(x,b:16,z)",
        "@sym.mixed(b,x,z)",
    ]
    .map(|src| parse(&mut cx, src));
    let h = cx.shape_hashes(&roots).unwrap();
    assert_eq!(h[0], h[1]);
    assert_ne!(h[0], h[2]);
    assert_ne!(h[3], h[4]);
}

#[test]
fn checked_registration_exercises_distinct_widths_and_their_inverse() {
    struct Distinct;
    impl ExtOp for Distinct {
        fn name(&self) -> &str {
            "sym.distinct"
        }
        fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
            match args {
                [Width::W64, Width::W8, Width::W1] => Ok(ExtSig::new(&[("out", Width::W64)])),
                _ => Err("64, 8, 1".into()),
            }
        }
        fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
            out[0] = args[0];
        }
        fn inverse(&self, output: u8, arg: u8) -> Option<ExtInverse> {
            (output == 0 && arg == 0).then(|| {
                ExtInverse::new(
                    "sym.distinct",
                    0,
                    &[InverseArg::Output, InverseArg::Arg(1), InverseArg::Arg(2)],
                )
            })
        }
    }
    let mut cx = context(Distinct);
    let e = parse(&mut cx, "@sym.distinct(@sym.distinct(a:64,b:8,c:1),b,c)");
    assert_eq!(e, cx.symbol("a", Width::W64).unwrap());
}
