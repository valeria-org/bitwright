//! A shared host tuple must preserve per-output facts and per-question solver state.
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use bitwright::ext::{ExtId, ExtOp, ExtSig, Registry};
use bitwright::{
    Assumptions, BinOp, BitVec, Context, ContextConfig, Error, Expr, Facts, KnownBits, Width,
};

#[derive(Default)]
struct Counts {
    known: AtomicUsize,
    eval: AtomicUsize,
    expand: AtomicUsize,
}

struct Step(&'static str, Arc<Counts>);

fn byte(v: u64) -> BitVec {
    BitVec::wrapping_from_u64(Width::W8, v)
}

fn parity(odd: bool) -> KnownBits {
    KnownBits::new(byte(u64::from(!odd)), byte(u64::from(odd))).unwrap()
}

impl ExtOp for Step {
    fn name(&self) -> &str {
        self.0
    }

    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [Width::W8] => Ok(ExtSig::new(&[("odd", Width::W1), ("next", Width::W8)])),
            _ => Err("expected one byte".into()),
        }
    }

    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        self.1.eval.fetch_add(1, Relaxed);
        out[0] = args[0].trunc(Width::W1).unwrap();
        out[1] = BitVec::apply_bin(BinOp::Add, &args[0], &byte(1)).unwrap();
    }

    fn known_bits(&self, args: &[KnownBits], out: &mut [KnownBits]) {
        self.1.known.fetch_add(1, Relaxed);
        if let Some(odd) = args[0].bit(0) {
            out[0] = KnownBits::constant(&BitVec::from_bool(odd));
            out[1] = parity(!odd);
        }
    }

    fn expand(&self, cx: &mut Context, args: &[Expr]) -> Option<Result<Vec<Expr>, Error>> {
        self.1.expand.fetch_add(1, Relaxed);
        if self.0 == "test.abstract" {
            return None;
        }
        let low = cx.extract(args[0], 0, Width::W1).unwrap();
        Some(match self.0 {
            "test.short" => Ok(vec![low]),
            "test.wrong" => Ok(vec![low, low]),
            _ => {
                let one = cx.one(Width::W8).unwrap();
                cx.add(args[0], one).map(|sum| vec![low, sum])
            }
        })
    }
}

fn setup(name: &'static str) -> (Context, ExtId, Arc<Counts>) {
    let counts = Arc::new(Counts::default());
    // Include intentionally broken definitions without invoking the registration checks.
    let registry = Registry::builder()
        .register_unchecked(Step(name, counts.clone()))
        .unwrap()
        .build();
    let op = registry.id(name).unwrap();
    (
        Context::with_registry(ContextConfig::default(), Arc::new(registry)),
        op,
        counts,
    )
}

#[test]
fn selected_increment_cancels_with_native_addition_without_expanding() -> Result<(), Error> {
    let (mut cx, op, count) = setup("test.abstract");
    let g = cx.symbol("g", Width::W1)?;
    let a = cx.constant_u64(Width::W8, 42)?;
    let b = cx.constant_u64(Width::W8, 255)?;
    let choice = cx.select(g, a, b)?;
    let next = cx.ext_output(op, 1, &[choice])?;
    let one = cx.one(Width::W8)?;
    let native = cx.add(choice, one)?;
    let difference = cx.sub(next, native)?;
    let result = bitwright::engine::Engine::standard().simplify(&mut cx, difference)?;
    assert_eq!(cx.as_const(result.expr)?, Some(byte(0)));
    assert_eq!(count.expand.load(Relaxed), 0);
    Ok(())
}

#[test]
fn interleaved_fact_transfers_follow_masks_and_declarations() -> Result<(), Error> {
    let (mut cx, op, count) = setup("test.abstract");
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let a = cx.ext(op, &[x])?;
    let b = cx.ext(op, &[y])?;
    for z in [a[1], b[0], a[0], b[1]] {
        assert_eq!(cx.facts(z)?.known().bit(0), None);
    }
    assert_eq!(count.known.swap(0, Relaxed), 2);
    for odd in [true, false] {
        let mut scope = Assumptions::new();
        let id = scope.assume(&mut cx, x, Facts::from_known(parity(odd)))?;
        for (z, expected) in [(a[0], odd), (a[1], !odd)] {
            let (f, rel) = cx.facts_under(z, &scope)?.unwrap();
            assert_eq!(f.known().bit(0), Some(expected));
            assert!(rel.may_use(id));
            assert_eq!(cx.facts(z)?.known().bit(0), None);
        }
        assert_eq!(count.known.swap(0, Relaxed), 1);
    }
    for v in [255, 0] {
        cx.declare_known(x, KnownBits::constant(&byte(v)))?;
        assert_eq!(cx.exact(a[1])?, Some(byte(v + 1)));
        assert_eq!(cx.exact(a[0])?, Some(BitVec::from_bool(v == 255)));
        assert_eq!(count.eval.swap(0, Relaxed), 1);
    }
    cx.declare_known(x, KnownBits::unknown(Width::W8))?;
    assert_eq!(cx.exact(a[1])?, None);
    assert_eq!(cx.exact(a[0])?, None);
    assert_eq!(count.known.load(Relaxed), 1);
    Ok(())
}

#[test]
fn each_projection_refines_the_shared_raw_tuple_with_its_own_constraints() -> Result<(), Error> {
    let (mut cx, op, _) = setup("test.abstract");
    let x = cx.symbol("x", Width::W8)?;
    let out = cx.ext(op, &[x])?;
    let mut scope = Assumptions::new();
    let input = scope.assume(&mut cx, x, Facts::from_known(parity(true)))?;
    let next = scope.assume(&mut cx, out[1], Facts::constant(&byte(4)))?;
    let (n, rn) = cx.facts_under(out[1], &scope)?.unwrap();
    assert_eq!(n.as_constant(), Some(byte(4)));
    assert!(rn.may_use(next));
    let (flag, rf) = cx.facts_under(out[0], &scope)?.unwrap();
    assert_eq!(flag.as_constant(), Some(BitVec::from_bool(true)));
    assert!(rf.may_use(input) && !rf.may_use(next));
    assert_eq!(cx.exact(out[1])?, None);
    Ok(())
}

#[cfg(feature = "prove")]
mod proof {
    use super::*;
    use bitwright::prove::{Incremental, IncrementalAnswer as Answer, Limits};

    #[test]
    fn incremental_questions_lower_only_the_requested_output() -> Result<(), Error> {
        let (mut cx, op, count) = setup("test.expanded");
        let x = cx.symbol("x", Width::W8)?;
        let y = cx.symbol("y", Width::W8)?;
        let low = cx.extract(x, 0, Width::W1)?;
        let a = cx.ext(op, &[x])?;
        let b = cx.ext(op, &[y])?;
        let next_odd = cx.extract(a[1], 0, Width::W1)?;
        let limits = Limits::conflicts(1000);
        let mut reference = Incremental::new(1024);
        assert!(matches!(
            reference.solve(&mut cx, &[low], limits)?,
            Answer::Sat(_)
        ));
        let mut inc = Incremental::new(1024);
        assert!(matches!(
            inc.solve(&mut cx, &[a[0]], limits)?,
            Answer::Sat(_)
        ));
        assert_eq!(inc.nodes(), reference.nodes(), "unused add consumed gates");
        assert!(matches!(
            inc.solve(&mut cx, &[b[0]], limits)?,
            Answer::Sat(_)
        ));
        assert!(matches!(
            inc.solve(&mut cx, &[a[0], next_odd], limits)?,
            Answer::Unsat(_)
        ));
        assert_eq!(count.expand.load(Relaxed), 2);
        Ok(())
    }

    #[test]
    fn one_point_evaluation_refines_both_outputs() -> Result<(), Error> {
        let (mut cx, op, count) = setup("test.abstract");
        let x = cx.symbol("x", Width::W8)?;
        let a = cx.ext(op, &[x])?;
        let next_even = cx.eq(a[1], x)?;
        let zero = cx.zero(Width::W8)?;
        let fixed = cx.eq(x, zero)?;
        let mut inc = Incremental::new(1024);
        assert!(matches!(
            inc.solve(&mut cx, &[fixed, a[0], next_even], Limits::conflicts(1000))?,
            Answer::Unsat(_)
        ));
        // Once for concrete replay, once for the SAT assignment. Both projections
        // are wrong, but the second one can read the validated tuple.
        assert_eq!(count.eval.load(Relaxed), 2);
        Ok(())
    }

    #[test]
    fn abstract_outputs_share_transfer_but_recheck_current_declarations() -> Result<(), Error> {
        let (mut cx, op, count) = setup("test.abstract");
        let x = cx.symbol("x", Width::W8)?;
        let a = cx.ext(op, &[x])?;
        let next_odd = cx.extract(a[1], 0, Width::W1)?;
        let limits = Limits::conflicts(1000);
        let mut inc = Incremental::new(1024);
        cx.declare_known(x, KnownBits::constant(&byte(1)))?;
        assert!(matches!(
            inc.solve(&mut cx, &[a[0]], limits)?,
            Answer::Sat(_)
        ));
        cx.declare_known(x, KnownBits::constant(&byte(0)))?;
        assert!(matches!(
            inc.solve(&mut cx, &[next_odd], limits)?,
            Answer::Sat(_)
        ));
        assert!(matches!(
            inc.solve(&mut cx, &[a[0]], limits)?,
            Answer::Unsat(_)
        ));
        assert_eq!(count.expand.load(Relaxed), 1);
        assert_eq!(count.known.load(Relaxed), 1);
        Ok(())
    }

    #[test]
    fn rollback_forgets_an_unrequested_sibling_body() -> Result<(), Error> {
        let (mut cx, op, count) = setup("test.expanded");
        let x = cx.symbol("x", Width::W8)?;
        let a = cx.ext(op, &[x])?;
        let next_odd = cx.extract(a[1], 0, Width::W1)?;
        // The flag body survives. Only the unused addition is new at the first check.
        let _ = cx.extract(x, 0, Width::W1)?;
        let _ = cx.one(Width::W8)?;
        let at = cx.checkpoint();
        let mut inc = Incremental::new(1024);
        let limits = Limits::conflicts(1000);
        assert!(matches!(
            inc.solve(&mut cx, &[a[0]], limits)?,
            Answer::Sat(_)
        ));
        inc.forget_since(at);
        cx.rollback(at)?;
        let _ = cx.zero(Width::W8)?; // Reuse the discarded addition's ID.
        assert!(matches!(
            inc.solve(&mut cx, &[next_odd], limits)?,
            Answer::Sat(_)
        ));
        assert_eq!(count.expand.load(Relaxed), 2);
        Ok(())
    }

    #[test]
    fn invalid_unused_expansion_output_rejects_the_whole_call() -> Result<(), Error> {
        for name in ["test.short", "test.wrong"] {
            let (mut cx, op, _) = setup(name);
            let x = cx.symbol("x", Width::W8)?;
            let p = cx.ext_output(op, 0, &[x])?;
            let mut inc = Incremental::new(1024);
            assert!(matches!(
                inc.solve(&mut cx, &[p], Limits::conflicts(1000)),
                Err(Error::Contract(_))
            ));
        }
        Ok(())
    }
}
