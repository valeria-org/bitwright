#![cfg(feature = "prove")]

use bitwright::ext::{ExtId, ExtOp, ExtSig, Invertible, Registry};
use bitwright::prove::{Incremental, IncrementalAnswer as Answer, Limits, Unknown};
use bitwright::{BitVec, Context, ContextConfig, Error, KnownBits, UnOp, Width};
use std::sync::Arc;

fn registered(op: impl ExtOp) -> (Context, ExtId) {
    let name = op.name().to_owned();
    let registry = Arc::new(Registry::builder().register(op).unwrap().build());
    let id = registry.id(&name).unwrap();
    (
        Context::with_registry(ContextConfig::default(), registry),
        id,
    )
}

struct Flag;
impl ExtOp for Flag {
    fn name(&self) -> &str {
        "test.flag"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [_] => Ok(ExtSig::new(&[("out", Width::W1)])),
            _ => Err("expected one argument".into()),
        }
    }
    fn eval(&self, _: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::from_bool(true);
    }
    fn invert(&self, _: u8, _: u8, _: &[BitVec], _: &BitVec) -> Option<BitVec> {
        panic!("no inverse was declared")
    }
}

#[test]
fn extension_inputs_obey_both_limits() -> Result<(), Error> {
    let (mut cx, op) = registered(Flag);
    let x = cx.symbol("x", Width::W64)?;
    let y = cx.symbol("y", Width::W64)?;
    let p = cx.ext_output(op, 0, &[x])?;
    let q = cx.ext_output(op, 0, &[y])?;
    let limits = Limits::conflicts(1000);
    let mut small = Incremental::new(65);
    assert!(matches!(
        small.solve(&mut cx, &[p], limits)?,
        Answer::Unknown(Unknown::TooLarge { nodes: 65 })
    ));
    assert_eq!(small.nodes(), 65);
    let low = cx.extract(x, 0, Width::W1)?;
    assert!(matches!(
        small.solve(&mut cx, &[low], limits)?,
        Answer::Sat(_)
    ));

    let mut inc = Incremental::new(4096);
    assert!(matches!(inc.solve(&mut cx, &[p], limits)?, Answer::Sat(_)));
    assert_eq!(inc.nodes(), 66);
    inc = inc.with_question_nodes(64);
    assert!(matches!(
        inc.solve(&mut cx, &[q], limits)?,
        Answer::Unknown(Unknown::TooLarge { .. })
    ));
    assert_eq!(inc.nodes(), 66 + 64);
    // The next attempt can allocate the output but cannot finish its congruence axiom.
    assert!(matches!(
        inc.solve(&mut cx, &[q], limits)?,
        Answer::Unknown(Unknown::TooLarge { .. })
    ));
    assert_eq!(inc.nodes(), 66 + 128);
    assert!(matches!(inc.solve(&mut cx, &[p], limits)?, Answer::Sat(_)));
    inc = inc.with_question_nodes(4096);
    assert!(matches!(inc.solve(&mut cx, &[q], limits)?, Answer::Sat(_)));
    let mut fresh = Incremental::new(4096);
    assert!(matches!(
        fresh.solve(&mut cx, &[p, q], limits)?,
        Answer::Sat(_)
    ));
    assert_eq!(inc.nodes(), fresh.nodes());
    assert_eq!(inc.nodes_of(&cx, &[p, q])?, inc.nodes() - 1);
    Ok(())
}

struct Identity;
impl ExtOp for Identity {
    fn name(&self) -> &str {
        "test.identity"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [w] => Ok(ExtSig::new(&[("out", *w)])),
            _ => Err("expected one argument".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = args[0];
    }
    fn invertible(&self, _: u8, _: u8, _: &[KnownBits]) -> Invertible {
        Invertible::Bijective
    }
    fn invert(&self, _: u8, _: u8, _: &[BitVec], target: &BitVec) -> Option<BitVec> {
        Some(*target)
    }
}

#[test]
fn retry_at_every_gate_preserves_completed_calls_and_only_complete_axioms() -> Result<(), Error> {
    let (mut cx, op) = registered(Identity);
    let x = cx.symbol("x", Width::W1)?;
    let y = cx.symbol("y", Width::W1)?;
    let p = cx.ext_output(op, 0, &[x])?;
    let q = cx.ext_output(op, 0, &[y])?;
    let nx = cx.un(UnOp::Not, x)?;
    let nq = cx.un(UnOp::Not, q)?;
    let limits = Limits::conflicts(1000);
    let mut fresh = Incremental::new(1024);
    assert!(matches!(
        fresh.solve(&mut cx, &[p, nq], limits)?,
        Answer::Sat(_)
    ));

    // Two new predicates allow two inputs, completing p before q is refused.
    let mut inc = Incremental::new(fresh.nodes()).with_question_nodes(1);
    assert!(matches!(
        inc.solve(&mut cx, &[p, nq], limits)?,
        Answer::Unknown(Unknown::TooLarge { .. })
    ));
    assert_eq!(inc.nodes(), 3);
    assert!(matches!(
        inc.solve(&mut cx, &[p, nx], limits)?,
        Answer::Unsat(_)
    ));
    for next in 4..=fresh.nodes() {
        let answer = inc.solve(&mut cx, &[p, nq], limits)?;
        assert_eq!(inc.nodes(), next);
        if next < fresh.nodes() {
            assert!(matches!(answer, Answer::Unknown(Unknown::TooLarge { .. })));
            assert!(matches!(inc.solve(&mut cx, &[p], limits)?, Answer::Sat(_)));
        } else {
            let Answer::Sat(model) = answer else {
                panic!("expected a completed retry")
            };
            assert_eq!(
                cx.eval(&[x, y], model.as_slice())?,
                [BitVec::from_bool(true), BitVec::from_bool(false)]
            );
        }
    }
    Ok(())
}

#[test]
fn rollback_discards_unfinished_output_inputs() -> Result<(), Error> {
    let (mut cx, op) = registered(Identity);
    let x = cx.symbol("x", Width::W8)?;
    let at = cx.checkpoint();
    let word = cx.ext_output(op, 0, &[x])?;
    let bit = cx.extract(word, 0, Width::W1)?;
    let mut inc = Incremental::new(1024).with_question_nodes(10);
    let limits = Limits::conflicts(1000);
    assert!(matches!(
        inc.solve(&mut cx, &[bit], limits)?,
        Answer::Unknown(Unknown::TooLarge { .. })
    ));
    assert_eq!(inc.nodes(), 11);
    inc.forget_since(at);
    cx.rollback(at)?;
    // The old extension's slot now names a single fresh input.
    let y = cx.symbol("y", Width::W1)?;
    assert!(matches!(inc.solve(&mut cx, &[y], limits)?, Answer::Sat(_)));
    assert_eq!(inc.nodes(), 12);
    Ok(())
}

#[test]
fn local_search_skips_an_undeclared_inverse() -> Result<(), Error> {
    use bitwright::solve::{Config, Solver, Status};
    let (mut cx, op) = registered(Flag);
    let x = cx.symbol("x", Width::new(4)?)?;
    let p = cx.ext_output(op, 0, &[x])?;
    let np = cx.un(UnOp::Not, p)?;
    let mut solver = Solver::new(Config::default().with_probes(0).with_local_search(4));
    solver.assert(&cx, np)?;
    assert_eq!(solver.check(&mut cx)?, Status::Unsat);
    Ok(())
}

#[test]
fn independent_questions_only_pay_for_new_inputs_after_the_initial_group() -> Result<(), Error> {
    let (mut cx, op) = registered(Flag);
    let mut inc = Incremental::new(6144);
    let mut outputs = Vec::new();
    for i in 0..64 {
        let x = cx.symbol(format!("x{i}"), Width::W64)?;
        let p = cx.ext_output(op, 0, &[x])?;
        let before = inc.nodes();
        let answer = inc.solve(&mut cx, &[p], Limits::conflicts(1000))?;
        assert!(matches!(answer, Answer::Sat(_)));
        if i >= 4 {
            assert_eq!(inc.nodes() - before, 65);
        }
        outputs.push(p);
    }
    assert_eq!(inc.nodes_of(&cx, &outputs)?, inc.nodes() - 1);
    Ok(())
}

fn warm_calls(cx: &mut Context, op: ExtId) -> Result<Incremental, Error> {
    let mut inc = Incremental::new(8192);
    for i in 0..4 {
        let x = cx.symbol(format!("warm{i}"), Width::W1)?;
        let p = cx.ext_output(op, 0, &[x])?;
        // A satisfiable equation for both Flag and Identity.
        let goal = cx.eq(p, x)?;
        assert!(matches!(
            inc.solve(cx, &[goal], Limits::conflicts(1000))?,
            Answer::Sat(_)
        ));
    }
    Ok(inc)
}

#[test]
fn deferred_congruence_can_be_refused_then_retried() -> Result<(), Error> {
    let (mut cx, op) = registered(Flag);
    let mut inc = warm_calls(&mut cx, op)?;
    let warm_nodes = inc.nodes();
    let x = cx.symbol("x", Width::W64)?;
    let y = cx.symbol("y", Width::W64)?;
    let p = cx.ext_output(op, 0, &[x])?;
    let q = cx.ext_output(op, 0, &[y])?;
    let nq = cx.un(UnOp::Not, q)?;
    let equal = cx.eq(x, y)?;
    let limits = Limits::conflicts(1000);
    let yes = [p, q, equal];
    let no = [p, nq, equal];
    assert!(matches!(inc.solve(&mut cx, &yes, limits)?, Answer::Sat(_)));
    let before = inc.nodes();
    inc = inc.with_question_nodes(1);
    assert!(matches!(
        inc.solve(&mut cx, &no, limits)?,
        Answer::Unknown(Unknown::TooLarge { .. })
    ));
    assert_eq!(inc.nodes(), before + 1);
    assert!(matches!(inc.solve(&mut cx, &yes, limits)?, Answer::Sat(_)));
    inc = inc.with_question_nodes(4096);
    assert!(matches!(inc.solve(&mut cx, &no, limits)?, Answer::Unsat(_)));
    assert!(matches!(inc.solve(&mut cx, &yes, limits)?, Answer::Sat(_)));
    assert_eq!(
        inc.nodes_of(&cx, &[p, q, nq, equal])?,
        inc.nodes() - warm_nodes
    );
    Ok(())
}

#[test]
fn deferred_injectivity_separates_distinct_inputs_at_word_width() -> Result<(), Error> {
    let (mut cx, op) = registered(Identity);
    let mut inc = warm_calls(&mut cx, op)?;
    let x = cx.symbol("x", Width::W64)?;
    let y = cx.symbol("y", Width::W64)?;
    let p = cx.ext_output(op, 0, &[x])?;
    let q = cx.ext_output(op, 0, &[y])?;
    let same_output = cx.eq(p, q)?;
    let same_input = cx.eq(x, y)?;
    let distinct = cx.un(UnOp::Not, same_input)?;
    let limits = Limits::conflicts(10000);
    assert!(matches!(
        inc.solve(&mut cx, &[same_output, distinct], limits)?,
        Answer::Unsat(_)
    ));
    assert!(matches!(
        inc.solve(&mut cx, &[same_output, same_input], limits)?,
        Answer::Sat(_)
    ));
    Ok(())
}

struct Gated;
impl ExtOp for Gated {
    fn name(&self) -> &str {
        "test.gated"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [w, Width::W1] => Ok(ExtSig::new(&[("out", *w)])),
            _ => Err("expected word and enable bit".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = if args[1].is_zero() {
            BitVec::zero(args[0].width())
        } else {
            args[0]
        };
    }
    fn invertible(&self, _: u8, arg: u8, args: &[KnownBits]) -> Invertible {
        if arg == 0 && args[1].bit(0) == Some(true) {
            Invertible::Bijective
        } else {
            Invertible::No
        }
    }
    fn invert(&self, _: u8, _: u8, _: &[BitVec], target: &BitVec) -> Option<BitVec> {
        Some(*target)
    }
}

#[test]
fn temporary_declarations_cannot_enable_permanent_injectivity() -> Result<(), Error> {
    let registry = Arc::new(
        Registry::builder()
            .register(Flag)
            .unwrap()
            .register(Gated)
            .unwrap()
            .build(),
    );
    let flag = registry.id("test.flag").unwrap();
    let gated = registry.id("test.gated").unwrap();
    let mut cx = Context::with_registry(ContextConfig::default(), registry);
    let mut inc = warm_calls(&mut cx, flag)?;
    let enable = cx.symbol("enable", Width::W1)?;
    let x = cx.symbol("x", Width::new(2)?)?;
    let y = cx.symbol("y", Width::new(2)?)?;
    let p = cx.ext_output(gated, 0, &[x, enable])?;
    let q = cx.ext_output(gated, 0, &[y, enable])?;
    let same_output = cx.eq(p, q)?;
    let same_input = cx.eq(x, y)?;
    let distinct = cx.not(same_input)?;
    for on in [true, false, true] {
        cx.declare_known(enable, KnownBits::constant(&BitVec::from_bool(on)))?;
        let answer = inc.solve(&mut cx, &[same_output, distinct], Limits::conflicts(10000))?;
        if on {
            assert!(matches!(answer, Answer::Unsat(_)));
        } else {
            assert!(matches!(answer, Answer::Sat(_)));
        }
    }
    Ok(())
}

// Each signature is injective, but two distinct input types can encode the same byte.
struct Encode;
impl ExtOp for Encode {
    fn name(&self) -> &str {
        "test.encode"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [Width::W4 | Width::W8] => Ok(ExtSig::new(&[("out", Width::W8)])),
            _ => Err("expected nibble or byte".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = if args[0].width() == Width::W4 {
            BitVec::wrapping_from_u64(Width::W8, !args[0].to_u64().unwrap())
        } else {
            args[0]
        };
    }
    fn invertible(&self, _: u8, _: u8, _: &[KnownBits]) -> Invertible {
        Invertible::Injective
    }
    fn invert(&self, _: u8, _: u8, args: &[BitVec], target: &BitVec) -> Option<BitVec> {
        if args[0].width() == Width::W4 {
            BitVec::from_u64(Width::W4, target.to_u64()? ^ 255).ok()
        } else {
            Some(*target)
        }
    }
}

#[test]
fn omitted_input_width_still_distinguishes_injective_signatures() -> Result<(), Error> {
    let registry = Arc::new(
        Registry::builder()
            .register(Flag)
            .unwrap()
            .register(Encode)
            .unwrap()
            .build(),
    );
    let flag = registry.id("test.flag").unwrap();
    let op = registry.id("test.encode").unwrap();
    let mut cx = Context::with_registry(ContextConfig::default(), registry);
    let mut inc = warm_calls(&mut cx, flag)?;
    let x = cx.symbol("nibble", Width::W4)?;
    let y = cx.symbol("byte", Width::W8)?;
    let p = cx.ext_output(op, 0, &[x])?;
    let q = cx.ext_output(op, 0, &[y])?;
    let zero = cx.zero(Width::W4)?;
    let byte = cx.constant_u64(Width::W8, 255)?;
    let fixed_x = cx.eq(x, zero)?;
    let fixed_y = cx.eq(y, byte)?;
    let equal = cx.eq(p, q)?;
    let correct = cx.eq(p, byte)?;
    let incorrect = cx.not(correct)?;
    let limits = Limits::conflicts(1000);
    // Force a failed replay. A comparison across the two signatures here would
    // permanently exclude the valid model in the next question.
    for (claim, sat) in [(incorrect, false), (correct, true)] {
        let answer = inc.solve(&mut cx, &[fixed_x, fixed_y, equal, claim], limits)?;
        assert!(matches!(
            (sat, answer),
            (true, Answer::Sat(_)) | (false, Answer::Unsat(_))
        ));
    }
    Ok(())
}
