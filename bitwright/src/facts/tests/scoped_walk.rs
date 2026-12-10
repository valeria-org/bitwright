use crate::facts::{Reliance, WALK_STEPS_PER_TRANSFER};
use crate::{Assumptions, BitVec, Context, ContextConfig, Error, Expr, Facts, KnownBits, Width};

fn query(cx: &mut Context, root: Expr, scope: &Assumptions) -> Result<(Facts, Reliance), Error> {
    let before = (cx.facts.walk_steps, cx.facts.work);
    let result = cx.facts_under(root, scope)?.expect("feasible scope");
    assert!(cx.facts.walk_steps - before.0 <= WALK_STEPS_PER_TRANSFER);
    assert!(cx.facts.work - before.1 <= 1);
    Ok(result)
}

fn finish(cx: &mut Context, root: Expr, scope: &Assumptions) -> Result<(BitVec, Reliance), Error> {
    for _ in 0..2 * cx.len() {
        let (f, rel) = query(cx, root, scope)?;
        if let Some(value) = f.as_constant() {
            return Ok((value, rel));
        }
    }
    panic!("scoped walk failed to resume")
}

#[test]
fn scoped_one_unit_queries_bound_discovery_and_resume() -> Result<(), Error> {
    let mut cx = Context::with_config(ContextConfig::default().with_fact_work(1));
    let w = Width::W32;
    let g = cx.symbol("g", Width::W1)?;
    let one = cx.one(w)?;
    let two = cx.constant_u64(w, 2)?;
    let mut target = cx.select(g, one, two)?;
    for _ in 0..16_384 {
        target = cx.add(target, one)?;
    }
    let other = cx.not(target)?;
    let mut scope = Assumptions::new();
    let guard = scope.assume_true(&mut cx, g)?;
    let start = cx.facts.walked;
    for _ in 0..32 {
        for root in [target, other] {
            assert_eq!(
                query(&mut cx, root, &scope)?,
                (Facts::top(w), Reliance::NONE)
            );
        }
    }
    let (a, rel) = finish(&mut cx, target, &scope)?;
    assert_eq!(a.to_u64(), Some(16_385));
    assert!(rel.may_use(guard));
    assert_eq!(
        finish(&mut cx, other, &scope)?.0.to_u64(),
        Some(u64::from(!16_385u32))
    );
    assert!(cx.facts.walked - start < 3 * 16_384);
    assert!(cx.facts.overlay.pending.is_empty());
    Ok(())
}

#[test]
fn scoped_and_base_discovery_share_the_same_step_limit() -> Result<(), Error> {
    let mut cx = Context::with_config(ContextConfig::default().with_fact_work(1));
    let w = Width::W32;
    let x = cx.symbol("x", w)?;
    cx.declare_known(x, KnownBits::constant(&BitVec::wrapping_from_u64(w, 6)))?;
    let one = cx.one(w)?;
    // This entire operand precedes g, so the scoped walk asks the base walker for it.
    let mut base = x;
    for _ in 0..1_000 {
        base = cx.add(base, one)?;
    }
    let g = cx.symbol("g", Width::W1)?;
    let mut target = cx.select(g, base, one)?;
    for _ in 0..30 {
        target = cx.add(target, one)?;
    }
    let mut scope = Assumptions::new();
    let guard = scope.assume_true(&mut cx, g)?;
    let (value, rel) = finish(&mut cx, target, &scope)?;
    assert_eq!(value.to_u64(), Some(1_036));
    assert!(rel.may_use(guard));
    Ok(())
}

#[test]
fn scoped_walks_follow_scope_declaration_and_rollback() -> Result<(), Error> {
    let mut cx = Context::with_config(ContextConfig::default().with_fact_work(1));
    let w = Width::W32;
    let g = cx.symbol("g", Width::W1)?;
    let x = cx.symbol("x", w)?;
    let one = cx.one(w)?;
    let arm = cx.select(g, x, one)?;
    let checkpoint = cx.checkpoint();
    let mut target = arm;
    for _ in 0..512 {
        target = cx.add(target, one)?;
    }
    let mut yes = Assumptions::new();
    let positive = yes.assume_true(&mut cx, g)?;
    let mut no = Assumptions::new();
    no.assume_false(&mut cx, g)?;
    query(&mut cx, target, &yes)?;
    assert_eq!(cx.facts.overlay.pending.len(), 1);
    assert_eq!(finish(&mut cx, target, &no)?.0.to_u64(), Some(513));

    query(&mut cx, target, &yes)?;
    cx.declare_known(x, KnownBits::constant(&BitVec::wrapping_from_u64(w, 9)))?;
    assert!(cx.facts.overlay.pending.is_empty());
    yes.refresh(&mut cx)?;
    let (value, rel) = finish(&mut cx, target, &yes)?;
    assert_eq!(value.to_u64(), Some(521));
    assert!(rel.may_use(positive));

    no.refresh(&mut cx)?;
    query(&mut cx, target, &no)?;
    assert_eq!(cx.facts.overlay.pending.len(), 1);
    cx.rollback(checkpoint)?;
    assert!(cx.facts.overlay.pending.is_empty());
    let mut new_target = arm;
    for _ in 0..512 {
        new_target = cx.sub(new_target, one)?;
    }
    assert_eq!(
        finish(&mut cx, new_target, &no)?.0.to_u64(),
        Some(u64::from(1u32.wrapping_sub(512)))
    );
    Ok(())
}
