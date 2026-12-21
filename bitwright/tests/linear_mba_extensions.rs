//! A zero extension may need an arithmetic correction. Such a correction
//! cannot be used as an operand of a bitwise function in a linear signature.
use bitwright::engine::Engine;
use bitwright::{BitVec, Context, ParseOptions, SymbolKey, Width};

#[test]
fn masked_complements_partition_only_the_low_bits() {
    // At the region boundary, the masked word is an atom. Exercise every
    // nonuniform mask, including cases with a complement above the boundary.
    for engine in [Engine::deobfuscate(), Engine::standard()] {
        for (n, w) in [(2, 3), (3, 4), (4, 5)] {
            let low = (1_u64 << n) - 1;
            let width = Width::new(w).unwrap();
            for mask in 1..low {
                for op in ["|", "&", "^"] {
                    for neg in ["", "~"] {
                        let src = format!(
                            "let %0 = {neg}a:{n} {op} {mask}; \
                             (zext<{w}>(~%0) & b:{w}) + {low}*b + (zext<{w}>(%0) & b)"
                        );
                        let mut cx = Context::new();
                        let e = cx.parse(&src, &ParseOptions::width(width)).unwrap();
                        let z = cx.constant(&BitVec::zero(width)).unwrap();
                        let p = cx.eq(e, z).unwrap();
                        let term = engine.simplify(&mut cx, e).unwrap().expr;
                        cx.forget_results();
                        let pred = engine.simplify(&mut cx, p).unwrap().expr;
                        for a in 0..=low {
                            for b in 0..1_u64 << w {
                                let env = [
                                    (
                                        SymbolKey::from("a"),
                                        BitVec::from_u64(Width::new(n).unwrap(), a).unwrap(),
                                    ),
                                    (SymbolKey::from("b"), BitVec::from_u64(width, b).unwrap()),
                                ];
                                let v = cx.eval(&[term, pred], &env[..]).unwrap();
                                let expected = ((b & low) + low * b) & ((1 << w) - 1);
                                assert_eq!(v[0].to_u64(), Some(expected), "{src} at {a}, {b}");
                                assert_eq!(v[1].is_zero(), expected != 0, "{src} at {a}, {b}");
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn lifted_complements_in_word_and_wide_signatures() {
    let engine = Engine::deobfuscate();
    for w in [32, 64, 65, 128, 512] {
        let width = Width::new(w).unwrap();
        for (op, expected) in [("&", 1), ("|", 256), ("^", 256)] {
            let mut cx = Context::new();
            let src = format!("let %0 = ~x:8 | 7; 1 + (zext<{w}>(~%0) {op} zext<{w}>(%0))");
            let input = cx.parse(&src, &ParseOptions::width(width)).unwrap();
            let output = engine.simplify(&mut cx, input).unwrap().expr;
            for x in 0..=255 {
                let env = [(
                    SymbolKey::from("x"),
                    BitVec::from_u64(Width::W8, x).unwrap(),
                )];
                let v = cx.eval(&[output], &env[..]).unwrap();
                assert_eq!(v[0].to_u64(), Some(expected), "{src} at {x}");
            }
        }
    }
}

#[cfg(feature = "prove")]
#[test]
fn a_masked_zero_extension_cannot_prove_a_false_equality() {
    use bitwright::prove::{self, Config, Outcome};

    for w in [16, 32, 64, 65, 128, 512] {
        for simplify in [false, true] {
            let width = Width::new(w).unwrap();
            let mut cx = Context::new();
            let src = format!(
                "let %0 = ~a:8 | 1; (zext<{w}>(~%0) & b:{w}) + 255*b + (zext<{w}>(%0) & b)"
            );
            let term = cx.parse(&src, &ParseOptions::width(width)).unwrap();
            let zero = cx.constant(&BitVec::zero(width)).unwrap();
            let pred = cx.eq(term, zero).unwrap();
            let cfg = Config::default().with_simplify(simplify);
            let outcome = prove::valid(&mut cx, pred, &cfg).unwrap();
            let Outcome::Refuted(model) = outcome else {
                panic!("{src}, simplify={simplify}: {outcome:?}");
            };
            assert!(cx.eval(&[pred], &model[..]).unwrap()[0].is_zero());
        }
    }
}
