//! Complete finite covers for deterministic host operations, including correlated inputs.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use bitwright::ext::{ExtId, ExtOp, ExtSig, ExtTraits, Registry};
use bitwright::{
    Assumptions, BinOp, BitVec, CmpOp, Context, ContextConfig, Error, Expr, Query, Truth, UnOp,
    Width,
};

// Neither known bits nor expansion help the search. Only concrete tuples do.
#[derive(Default)]
struct Fold {
    calls: Arc<AtomicUsize>,
    opaque: bool,
    bad_sibling: bool,
}

impl ExtOp for Fold {
    fn name(&self) -> &str {
        "finite.fold"
    }

    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        let w = args
            .iter()
            .copied()
            .max()
            .ok_or("missing input")?
            .max(Width::W8);
        Ok(ExtSig::new(&[("xor", w), ("inverse", w)]))
    }

    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        self.calls.fetch_add(1, Ordering::Relaxed);
        let w = out[0].width();
        let mut v = BitVec::zero(w);
        for arg in args {
            v = BitVec::apply_bin(BinOp::Xor, &v, &arg.zext(w).unwrap()).unwrap();
        }
        out[0] = v;
        out[1] = if self.bad_sibling && v.to_u64() == Some(170) {
            BitVec::zero(Width::W1)
        } else {
            BitVec::apply_un(UnOp::Not, &v).unwrap()
        };
    }

    fn traits(&self) -> ExtTraits {
        ExtTraits::default().with_opaque(self.opaque)
    }
}

fn setup(op: Fold, budget: u32) -> (Context, ExtId, Arc<AtomicUsize>) {
    let calls = Arc::clone(&op.calls);
    // Include a deliberately malformed host for checking rejection of a partial cover.
    let registry = Arc::new(Registry::builder().register_unchecked(op).unwrap().build());
    let id = registry.id("finite.fold").unwrap();
    let cx = Context::with_registry(ContextConfig::default().with_fact_work(budget), registry);
    (cx, id, calls)
}

fn choice(cx: &mut Context, g: Expr) -> Result<Expr, Error> {
    let a = cx.constant_u64(Width::W8, 85)?;
    let b = cx.constant_u64(Width::W8, 170)?;
    cx.select(g, a, b)
}

fn bytes(v: &[u64]) -> Option<Vec<BitVec>> {
    Some(
        v.iter()
            .map(|&x| BitVec::from_u64(Width::W8, x).unwrap())
            .collect(),
    )
}

#[test]
fn host_decoders_and_projections_keep_a_shared_guard() -> Result<(), Error> {
    let (mut cx, op, calls) = setup(Fold::default(), 4096);
    let g = cx.symbol("g", Width::W1)?;
    let a = choice(&mut cx, g)?;
    let one = cx.one(Width::W8)?;
    let pair = cx.ext(op, &[a, one])?;
    assert_eq!(cx.enumerate_values(pair[0], 2)?, bytes(&[84, 171]));
    assert_eq!(calls.swap(0, Ordering::Relaxed), 2);
    let sum = cx.add(pair[0], pair[1])?;
    assert_eq!(cx.enumerate_values(sum, 1)?, bytes(&[255]));
    assert_eq!(calls.swap(0, Ordering::Relaxed), 2);

    let ng = cx.not(g)?;
    let b = choice(&mut cx, ng)?;
    let paired = cx.ext_output(op, 0, &[a, b])?;
    assert_eq!(cx.enumerate_values(paired, 1)?, bytes(&[255]));
    assert_eq!(calls.load(Ordering::Relaxed), 2);
    assert_eq!(cx.prove(Query::IsNonZero(paired))?, Truth::True);
    Ok(())
}

#[test]
fn independent_and_repeated_choices_do_not_get_confused() -> Result<(), Error> {
    let (mut cx, op, calls) = setup(Fold::default(), 4096);
    let g = cx.symbol("g", Width::W1)?;
    let h = cx.symbol("h", Width::W1)?;
    let a = choice(&mut cx, g)?;
    let b = choice(&mut cx, h)?;
    let independent = cx.ext_output(op, 0, &[a, b])?;
    assert_eq!(cx.enumerate_values(independent, 1)?, None);
    assert_eq!(cx.enumerate_values(independent, 2)?, bytes(&[0, 255]));
    let x = cx.symbol("x", Width::W4)?;
    let diagonal = cx.ext_output(op, 0, &[x, x, g])?;
    calls.store(0, Ordering::Relaxed);
    assert_eq!(cx.enumerate_values(diagonal, 2)?, bytes(&[0, 1]));
    assert_eq!(calls.load(Ordering::Relaxed), 32);
    Ok(())
}

#[test]
fn guard_as_data_and_high_limbs_are_preserved() -> Result<(), Error> {
    let (mut cx, op, calls) = setup(Fold::default(), 4096);
    let g = cx.symbol("g", Width::W1)?;
    let high = BitVec::smin(Width::W512);
    let hi = cx.constant(&high)?;
    let zero = cx.zero(Width::W512)?;
    let a = cx.select(g, hi, zero)?;
    let b = cx.constant_u64(Width::W64, 1)?;
    let output = cx.ext_output(op, 0, &[g, a, b])?;
    assert_eq!(
        cx.enumerate_values(output, 2)?,
        Some(vec![BitVec::one(Width::W512), high])
    );
    assert_eq!(calls.load(Ordering::Relaxed), 2);
    Ok(())
}

#[test]
fn a_scoped_small_domain_is_local_to_its_question() -> Result<(), Error> {
    let (mut cx, op, _) = setup(Fold::default(), 4096);
    let x = cx.symbol("x", Width::W8)?;
    let three = cx.constant_u64(Width::W8, 3)?;
    let key = cx.constant_u64(Width::W8, 17)?;
    let call = cx.ext_output(op, 0, &[x, key])?;
    let result = cx.add(call, three)?;
    let guard = cx.cmp(CmpOp::Ult, x, three)?;
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, guard)?;
    assert_eq!(cx.enumerate_values(result, 3)?, None);
    assert_eq!(
        cx.enumerate_values_under(result, Some(&scope), 3)?,
        bytes(&[19, 20, 22])
    );
    assert_eq!(cx.enumerate_values_under(result, None, 3)?, None);
    Ok(())
}

#[test]
fn scoped_equality_uses_one_choice_only_while_the_equality_holds() -> Result<(), Error> {
    let (mut cx, op, calls) = setup(Fold::default(), 4096);
    let x = cx.symbol("x", Width::W4)?;
    let y = cx.symbol("y", Width::W4)?;
    let output = cx.ext_output(op, 0, &[x, y])?;
    let equal = cx.eq(x, y)?;
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, equal)?;
    assert_eq!(
        cx.enumerate_values_under(output, Some(&scope), 1)?,
        bytes(&[0])
    );
    assert_eq!(calls.swap(0, Ordering::Relaxed), 16);
    assert_eq!(
        cx.enumerate_values(output, 16)?,
        bytes(&(0..16).collect::<Vec<_>>())
    );
    assert_eq!(calls.load(Ordering::Relaxed), 256);
    Ok(())
}

#[test]
fn an_opaque_call_or_bad_sibling_never_produces_a_partial_cover() -> Result<(), Error> {
    for opaque in [true, false] {
        let (mut cx, op, calls) = setup(
            Fold {
                opaque,
                bad_sibling: !opaque,
                ..Fold::default()
            },
            4096,
        );
        let g = cx.symbol("g", Width::W1)?;
        let a = choice(&mut cx, g)?;
        let output = cx.ext_output(op, 0, &[a])?;
        assert_eq!(cx.enumerate_values(output, 2)?, None);
        assert_eq!(calls.load(Ordering::Relaxed), if opaque { 0 } else { 2 });
    }
    Ok(())
}

#[test]
fn over_budget_products_decline_before_evaluating_a_prefix() -> Result<(), Error> {
    let (mut cx, op, calls) = setup(Fold::default(), 4096);
    let x = cx.symbol("x", Width::W4)?;
    let y = cx.symbol("y", Width::W4)?;
    let z = cx.symbol("z", Width::W4)?;
    let output = cx.ext_output(op, 0, &[x, y, z])?;
    // 16^3 tuples alone would exhaust the budget. The input walks cost extra.
    assert_eq!(cx.enumerate_values(output, 16)?, None);
    assert_eq!(calls.load(Ordering::Relaxed), 0);

    for fuel in 0..=32 {
        let (mut cx, op, calls) = setup(Fold::default(), fuel);
        let g = cx.symbol("g", Width::W1)?;
        let a = choice(&mut cx, g)?;
        let output = cx.ext_output(op, 0, &[a])?;
        if let Some(cover) = cx.enumerate_values(output, 2)? {
            assert_eq!(Some(cover), bytes(&[85, 170]));
        }
        assert!(calls.load(Ordering::Relaxed) <= fuel as usize);
    }
    Ok(())
}
