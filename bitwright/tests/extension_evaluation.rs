//! Projecting several outputs of one host application shares work only within a single run.
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use bitwright::ext::{ExtId, ExtOp, ExtSig, Registry};
use bitwright::{
    BinOp, BitVec, ConcreteArray, Context, ContextConfig, Error, SymbolKey, UnOp, Width,
};

struct Parts {
    name: &'static str,
    calls: Arc<AtomicUsize>,
}

impl ExtOp for Parts {
    fn name(&self) -> &str {
        self.name
    }

    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [w] | [w, _] => Ok(ExtSig::new(&[
                ("first", *w),
                ("other", *args.last().unwrap()),
                ("wide", Width::W512),
            ])),
            _ => Err("one or two arguments".into()),
        }
    }

    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        self.calls.fetch_add(1, Ordering::Relaxed);
        out[0] = args[0];
        out[1] = args.get(1).copied().unwrap_or_else(|| inverted(args[0]));
        out[2] = args[0].sext(Width::W512).unwrap();
        if self.name == "test.bad" && args[0].is_zero() {
            // Deliberately break the contract on an output the caller might not read.
            out[2] = BitVec::zero(Width::W8);
        }
    }
}

fn inverted(x: BitVec) -> BitVec {
    BitVec::apply_un(UnOp::Not, &x).unwrap()
}

fn context() -> (Context, [ExtId; 3], Arc<AtomicUsize>) {
    let calls = Arc::new(AtomicUsize::new(0));
    let op = |name| Parts {
        name,
        calls: calls.clone(),
    };
    let registry = Registry::builder()
        .register(op("test.parts"))
        .unwrap()
        .register(op("test.other"))
        .unwrap()
        .register_unchecked(op("test.bad"))
        .unwrap()
        .build();
    let ids = ["test.parts", "test.other", "test.bad"].map(|name| registry.id(name).unwrap());
    calls.store(0, Ordering::Relaxed);
    (
        Context::with_registry(ContextConfig::default(), Arc::new(registry)),
        ids,
        calls,
    )
}

#[test]
fn mixed_and_wide_plans_refresh_interleaved_projections() -> Result<(), Error> {
    for w in [Width::W8, Width::W256] {
        let (mut cx, [op, _, _], calls) = context();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let a = cx.ext(op, &[x])?;
        let b = cx.ext(op, &[y])?;
        let sum = cx.add(a[0], b[1])?;
        let roots = [a[2], b[0], sum, a[1], b[2], a[2]];
        for (u, v) in [
            (BitVec::one(w), BitVec::ones(w)),
            (BitVec::smin(w), BitVec::zero(w)),
        ] {
            let env = [(SymbolKey::from("x"), u), (SymbolKey::from("y"), v)];
            let expected = [
                u.sext(Width::W512)?,
                v,
                BitVec::apply_bin(BinOp::Add, &u, &inverted(v))?,
                inverted(u),
                v.sext(Width::W512)?,
                u.sext(Width::W512)?,
            ];
            assert_eq!(cx.eval(&roots, &env[..])?, expected);
            assert_eq!(calls.swap(0, Ordering::Relaxed), 2);
        }
        let env = [(SymbolKey::from("x"), BitVec::ones(w))];
        assert_eq!(cx.eval(&[a[1]], &env[..])?, [BitVec::zero(w)]);
        assert_eq!(calls.swap(0, Ordering::Relaxed), 1);
        cx.clear();
        assert!(matches!(cx.eval(&[a[1]], &env[..]), Err(Error::StaleExpr)));
    }
    Ok(())
}

#[test]
fn distinct_operations_arities_and_ordered_arguments_stay_separate() -> Result<(), Error> {
    let (mut cx, [op, other, _], calls) = context();
    // The second operand of (y, x) has index zero, also the padding of (y).
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let f = cx.ext(op, &[y])?;
    let g = cx.ext(op, &[y, x])?;
    let h = cx.ext(op, &[x, y])?;
    let j = cx.ext(other, &[x, y])?;
    let u = BitVec::one(Width::W8);
    let v = BitVec::smin(Width::W8);
    let env = [(SymbolKey::from("x"), u), (SymbolKey::from("y"), v)];
    let roots = [f[1], g[1], h[1], j[0], f[0], g[0], h[0], j[1]];
    assert_eq!(
        cx.eval(&roots, &env[..])?,
        [inverted(v), u, v, u, v, v, u, v]
    );
    assert_eq!(calls.load(Ordering::Relaxed), 4);
    Ok(())
}

#[test]
fn array_reads_and_stores_share_projections_in_each_array_evaluation() -> Result<(), Error> {
    let (mut cx, [op, _, _], calls) = context();
    let w = Width::W8;
    let a = cx.array_symbol("a", w, w)?;
    let zero = cx.zero(w)?;
    let one = cx.one(w)?;
    let read = cx.array_select(a, zero)?;
    let parts = cx.ext(op, &[read])?;
    let written = cx.array_store(a, zero, parts[0])?;
    let written = cx.array_store(written, one, parts[1])?;
    for v in [BitVec::one(w), BitVec::smin(w)] {
        let arrays = [(SymbolKey::from("a"), ConcreteArray::constant(w, v))];
        assert_eq!(
            cx.eval_with_arrays(&[parts[1], parts[0]], &[][..], &arrays)?,
            [inverted(v), v]
        );
        assert_eq!(calls.swap(0, Ordering::Relaxed), 1);
        let out = cx.eval_array(written, &[][..], &arrays)?;
        assert_eq!(out.get(&BitVec::zero(w)), v);
        assert_eq!(out.get(&BitVec::one(w)), inverted(v));
        assert_eq!(calls.swap(0, Ordering::Relaxed), 1);
    }
    Ok(())
}

#[test]
fn bad_unrequested_output_rejects_the_call_and_retries_refresh_registers() -> Result<(), Error> {
    let (mut cx, [_, _, bad], calls) = context();
    let w = Width::W8;
    let x = cx.symbol("x", w)?;
    let p = cx.ext(bad, &[x])?;
    let roots = [p[1], p[0]];
    let env = |v| vec![(SymbolKey::from("x"), v)];
    for v in [BitVec::one(w), BitVec::ones(w)] {
        assert!(matches!(
            cx.eval(&roots, &env(BitVec::zero(w))[..]),
            Err(Error::Contract(_))
        ));
        assert_eq!(cx.eval(&roots, &env(v)[..])?, [inverted(v), v]);
        assert_eq!(calls.swap(0, Ordering::Relaxed), 2);
    }
    Ok(())
}
