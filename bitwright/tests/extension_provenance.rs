use bitwright::engine::{Engine, Phase, Run, Strategy};
use bitwright::{Assumptions, BitVec, Context, ParseOptions, SymbolKey, Width};

#[test]
fn product_shift_uses_the_selected_factors_proof() {
    let opts = ParseOptions::width(Width::W8);
    for engine in [
        Engine::standard(),
        Engine::deobfuscate(),
        Engine::compile(),
        Engine::decompile(),
    ] {
        for product in [
            "zext<16>(concat(x:4,0:4))*zext<16>(y:8)",
            "zext<16>(y:8)*zext<16>(concat(x:4,0:4))",
        ] {
            let mut cx = Context::new();
            let guard = cx.parse("(y:8 & 15) == 0", &opts).unwrap();
            let input = cx
                .parse(&format!("extract<4,8>({product})"), &opts)
                .unwrap();
            let mut a = Assumptions::new();
            let id = a.assume_true(&mut cx, guard).unwrap();
            let out = engine
                .run(&mut cx, &[input], Run::default().with_assumptions(&a))
                .unwrap()
                .roots[0];
            for y in [0, 1, 16, 32, 255] {
                if y % 16 != 0 && out.relies_on.may_use(id) {
                    continue;
                }
                let env = [
                    (SymbolKey::from("x"), BitVec::one(Width::new(4).unwrap())),
                    (
                        SymbolKey::from("y"),
                        BitVec::wrapping_from_u64(Width::W8, y),
                    ),
                ];
                let values = cx.eval(&[input, out.expr], &env[..]).unwrap();
                assert_eq!(
                    values[0],
                    values[1],
                    "{product} -> {} at y={y}",
                    cx.display(out.expr)
                );
            }
        }
    }
}

#[test]
fn narrow_population_counts_can_set_the_sign_bit() {
    let engine = Engine::builder()
        .builtin()
        .strategy(Strategy::new("compare", vec![Phase::Compares]))
        .build()
        .unwrap();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    for lhs in ["sext<8>(popcnt(x:2))", "zext<16>(sext<8>(popcnt(x:2)))"] {
        for op in ["==", "!=", "<u"] {
            for target in [0, 2, 254] {
                let input = cx.parse(&format!("{lhs} {op} {target}"), &opts).unwrap();
                let result = engine.simplify(&mut cx, input).unwrap().expr;
                for x in 0..4 {
                    let env = [(
                        SymbolKey::from("x"),
                        BitVec::wrapping_from_u64(Width::new(2).unwrap(), x),
                    )];
                    let values = cx.eval(&[input, result], &env[..]).unwrap();
                    assert_eq!(
                        values[0],
                        values[1],
                        "{} -> {} at x={x}",
                        cx.display(input),
                        cx.display(result)
                    );
                }
            }
        }
    }
}
