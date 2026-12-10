#![cfg(feature = "prove")]

use bitwright::ext::{ExtOp, ExtSig, ExtTraits, Registry};
use bitwright::prove::{Incremental, IncrementalAnswer as Answer, Limits};
use bitwright::{BitVec, Context, ContextConfig, Error, Expr, ParseOptions, Width};

/// Membership in a two-element set, lowered to stores to a constant array.
struct SetMember;

impl ExtOp for SetMember {
    fn name(&self) -> &str {
        "test.mem"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [i, j, k] if i == j && j == k => Ok(ExtSig::new(&[("out", Width::W1)])),
            _ => Err("three equal widths".into()),
        }
    }
    fn traits(&self) -> ExtTraits {
        ExtTraits::default().with_opaque(true)
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::from_bool(args[2] == args[0] || args[2] == args[1]);
    }
    fn expand(&self, cx: &mut Context, args: &[Expr]) -> Option<Result<Vec<Expr>, Error>> {
        Some((|| {
            let w = cx.width(args[0])?;
            let zero = cx.bool(false)?;
            let one = cx.bool(true)?;
            let t = cx.array_const(w, zero)?;
            let t = cx.array_store(t, args[0], one)?;
            let t = cx.array_store(t, args[1], one)?;
            Ok(vec![cx.array_select(t, args[2])?])
        })())
    }
}

#[test]
fn arrays_introduced_by_an_extension_are_checked_after_reuse_and_rollback() -> Result<(), Error> {
    let reg = Registry::builder().register(SetMember).unwrap().build();
    let mut cx = Context::with_registry(ContextConfig::default(), std::sync::Arc::new(reg));
    let w = Width::new(2)?;
    let opt = ParseOptions::width(w);
    let member = cx.parse("@test.mem(i,j,k)", &opt)?;
    let nonmember = cx.un(bitwright::UnOp::Not, member)?;
    let i = cx.symbol("i", w)?;
    let j = cx.symbol("j", w)?;
    let k = cx.symbol("k", w)?;
    let mut bindings = Vec::new();
    for val in 0..4 {
        let v = cx.constant_u64(w, val)?;
        bindings.push([cx.eq(i, v)?, cx.eq(j, v)?, cx.eq(k, v)?]);
    }
    let cp = cx.checkpoint();
    let mut inc = Incremental::new(1 << 15);
    let limits = Limits::conflicts(10_000);
    for iv in 0..4 {
        for jv in 0..4 {
            for kv in 0..4 {
                for expect in [false, true] {
                    let p = [
                        bindings[iv][0],
                        bindings[jv][1],
                        bindings[kv][2],
                        if expect { member } else { nonmember },
                    ];
                    let result = inc.solve(&mut cx, &p, limits)?;
                    if expect == (iv == kv || jv == kv) {
                        let Answer::Sat(model) = result else {
                            panic!("no witness for {iv}, {jv}, {kv}, {expect}: {result:?}")
                        };
                        assert!(cx.eval(&p, &model[..])?.iter().all(|bit| !bit.is_zero()));
                    } else {
                        assert!(
                            matches!(result, Answer::Unsat(_)),
                            "{iv}, {jv}, {kv}, {expect}: {result:?}"
                        );
                    }
                }
            }
        }
        inc.forget_since(cp);
        cx.rollback(cp)?;
    }
    Ok(())
}

#[test]
fn checked_extensions_cannot_read_an_ambient_array() {
    struct AmbientRead;
    impl ExtOp for AmbientRead {
        fn name(&self) -> &str {
            "test.ambient"
        }
        fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
            match args {
                [_] => Ok(ExtSig::new(&[("out", Width::W1)])),
                _ => Err("expected one argument".into()),
            }
        }
        fn eval(&self, _: &[BitVec], out: &mut [BitVec]) {
            out[0] = BitVec::from_bool(false);
        }
        fn expand(&self, cx: &mut Context, args: &[Expr]) -> Option<Result<Vec<Expr>, Error>> {
            Some((|| {
                let w = cx.width(args[0])?;
                let array = cx.array_symbol("unbound", w, Width::W1)?;
                Ok(vec![cx.array_select(array, args[0])?])
            })())
        }
    }

    assert!(matches!(Registry::builder().register(AmbientRead),
        Err(bitwright::ext::ExtError::Contract(_, reason)) if reason.contains("array symbol")));
}
