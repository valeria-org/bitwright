//! A nested operation can determine widths elsewhere in its enclosing argument.

use std::sync::Arc;

use bitwright::ext::{ExtOp, ExtSig, Registry};
use bitwright::{BitVec, Context, ContextConfig, ParseOptions, Width};

enum Op {
    Id,
    Flag,
}

impl ExtOp for Op {
    fn name(&self) -> &str {
        match self {
            Self::Id => "test.id",
            Self::Flag => "test.flag",
        }
    }

    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match (self, args) {
            (Self::Id, [w]) => Ok(ExtSig::new(&[("out", *w)])),
            (Self::Flag, [a, b]) if a == b => Ok(ExtSig::new(&[("eq", Width::W1)])),
            _ => Err("unexpected arguments".into()),
        }
    }

    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = match self {
            Self::Id => args[0],
            Self::Flag => BitVec::from_bool(args[0] == args[1]),
        };
    }
}

fn context() -> Context {
    let registry = Registry::builder()
        .register(Op::Id)
        .unwrap()
        .register(Op::Flag)
        .unwrap()
        .build();
    Context::with_registry(ContextConfig::default(), Arc::new(registry))
}

#[test]
fn nested_outputs_determine_neighboring_literal_and_symbol_widths() {
    for (inferred, explicit) in [
        (
            "@test.id(@test.flag(p,q) ^ 1)",
            "@test.id(@test.flag(p:8,q:8) ^ 1:1)",
        ),
        (
            "@test.id(1 ^ @test.flag(3,5))",
            "@test.id(1:1 ^ @test.flag(3:8,5:8))",
        ),
        (
            "let f = @test.flag(p,q); @test.id(b ^ f)",
            "@test.id(b:1 ^ @test.flag(p:8,q:8))",
        ),
    ] {
        let mut cx = context();
        let parsed = cx.parse(inferred, &ParseOptions::width(Width::W8)).unwrap();
        assert_eq!(cx.width(parsed).unwrap(), Width::W1);
        assert_eq!(
            parsed,
            cx.parse(explicit, &ParseOptions::default()).unwrap()
        );
    }
}

#[test]
fn incompatible_or_missing_widths_fail_before_building() {
    let mut cx = context();
    let before = (cx.len(), cx.symbol_count());
    let opts = ParseOptions::width(Width::W8);
    for src in [
        "@test.id(@test.flag(p,q) ^ 1:8)",
        "@test.id(@test.flag(p,q) ^ 2)",
        "@test.id(@test.flag(p,q) ^ 1):8",
    ] {
        assert!(cx.parse(src, &opts).is_err(), "{src}");
    }
    assert!(
        cx.parse("@test.id(@test.flag(p,q) ^ 1)", &ParseOptions::default())
            .is_err()
    );
    assert_eq!((cx.len(), cx.symbol_count()), before);
}

#[test]
fn shared_width_classes_and_long_let_chains_resolve_without_recursing() {
    use std::fmt::Write;
    let mut cx = context();
    let opts = ParseOptions::width(Width::W8);
    let same = cx.parse("@test.id(x) ^ x", &opts).unwrap();
    assert_eq!(cx.width(same).unwrap(), Width::W8);
    let mut src = String::from("let %0 = @test.flag(p,q); ");
    for i in 1..=256 {
        write!(&mut src, "let %{i} = @test.id(%{} ^ 1); ", i - 1).unwrap();
    }
    src.push_str("%256");
    let result = cx.parse(&src, &opts).unwrap();
    assert_eq!(cx.width(result).unwrap(), Width::W1);
}
