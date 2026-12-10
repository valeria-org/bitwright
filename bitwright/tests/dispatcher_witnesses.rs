#![cfg(feature = "prove")]

use std::cell::Cell;

use bitwright::engine::{Clock, Deadline};
use bitwright::solve::{Config, Solver, Values};
use bitwright::{
    Assumptions, BinOp, BitVec, CmpOpExt, Context, ContextConfig, Error, KnownBits, Width,
};

fn words(w: Width, values: &[u64]) -> Vec<BitVec> {
    values
        .iter()
        .map(|&v| BitVec::wrapping_from_u64(w, v))
        .collect()
}

#[test]
fn zero_fuel_samples_can_reach_a_densely_declared_symbol() -> Result<(), Error> {
    let mut cx = Context::with_config(ContextConfig::default().with_fact_work(0));
    let x = cx.symbol("x", Width::W128)?;
    let declared = BitVec::from_u128(Width::W128, 0x857a_09b1_0d5b_9ae7_7a6d_11a9_f858_a19e)?;
    cx.declare_known(x, KnownBits::constant(&declared))?;
    let scope = Assumptions::new();
    let samples = bitwright::sample::collect(&mut cx, &[x], Some(&scope), &Default::default())?;
    assert_eq!(samples.values(&mut cx, x, 2)?, vec![declared]);
    Ok(())
}

#[test]
fn zero_fact_fuel_keeps_declared_bits_in_every_witness() -> Result<(), Error> {
    for limit in 1..=3 {
        let mut cx = Context::with_config(ContextConfig::default().with_fact_work(0));
        let g = cx.symbol("g", Width::W1)?;
        let x = cx.symbol("x", Width::W64)?;
        let odd = cx.extract(x, 0, Width::W1)?;
        let w = Width::W128;
        let [a, b, c, k] = [11, 22, 33, 7].map(|v| cx.constant_u64(w, v).unwrap());
        let inner = cx.select(odd, a, b)?;
        let outer = cx.select(g, inner, c)?;
        let target = cx.add(outer, k)?;
        cx.declare_known(
            x,
            KnownBits::new(BitVec::one(Width::W64), BitVec::zero(Width::W64)).unwrap(),
        )?;

        match Solver::default().enumerate_values(&mut cx, target, limit)? {
            Values::AtLeast(vs) if limit == 1 => {
                assert_eq!(vs.len(), 1);
                assert!(words(w, &[29, 40]).contains(&vs[0]));
            }
            Values::Exact(vs) if limit >= 2 => assert_eq!(vs, words(w, &[29, 40])),
            other => panic!("unexpected answer at limit {limit}: {other:?}"),
        }
    }
    Ok(())
}

#[test]
fn zero_fact_fuel_yields_no_witness_on_a_declaration_conflict() -> Result<(), Error> {
    let mut cx = Context::with_config(ContextConfig::default().with_fact_work(0));
    let w = Width::W4;
    let y = cx.symbol("y", w)?;
    let two = BitVec::wrapping_from_u64(w, 2);
    cx.declare_known(y, KnownBits::new(BitVec::zero(w), two).unwrap())?;
    let k = cx.constant(&two)?;
    let below = cx.cmp(CmpOpExt::Ult, y, k)?;
    let one = cx.constant_u64(w, 1)?;
    let sum = cx.add(y, one)?;
    let target = cx.zext(sum, Width::W128)?;
    let mut solver = Solver::default();
    solver.assert(&cx, below)?;
    assert_eq!(
        solver.enumerate_values(&mut cx, target, 2)?,
        Values::Exact(vec![])
    );
    Ok(())
}

#[test]
fn witnessed_scoped_cover_finishes_before_blocking() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W32;
    let g = cx.symbol("g", Width::W1)?;
    let h = cx.symbol("h", Width::W1)?;
    let j = cx.symbol("j", Width::W1)?;
    let ng = cx.not(g)?;
    let [a, b, c, d, one] = [0, 6, 31, 14, 1].map(|v| cx.constant_u64(w, v).unwrap());
    let tail = cx.select(j, b, c)?;
    let arm = cx.select(h, a, tail)?;
    let raw = cx.select(g, d, arm)?;
    let target = cx.add(raw, one)?;
    // Install the opposite overlay before the temporary solver assumption.
    let mut other = Assumptions::new();
    other.assume_true(&mut cx, g)?;
    assert_eq!(
        cx.enumerate_values_under(target, Some(&other), 1)?,
        Some(words(w, &[15]))
    );
    let mut cfg = Config::default().with_hensel(false);
    cfg.prove.enumeration_work = 0;
    let mut solver = Solver::new(cfg);
    let before = cx.len();
    let answer = solver.enumerate_values_within(&mut cx, target, 3, &[ng], None)?;
    assert_eq!(answer, Values::Exact(words(w, &[1, 7, 32])));
    assert_eq!(
        cx.len(),
        before,
        "the witnessed cover needs no blocking predicates"
    );
    assert!(solver.assertions().is_empty());
    assert_eq!(
        solver.enumerate_values(&mut cx, target, 4)?,
        Values::Exact(words(w, &[1, 7, 15, 32]))
    );
    Ok(())
}

#[test]
fn two_witnesses_avoid_exhausting_a_twelve_bit_dispatcher() -> Result<(), Error> {
    struct Polls(Cell<u64>);
    impl Clock for Polls {
        fn now_ticks(&self) -> u64 {
            self.0.set(self.0.get() + 1);
            0
        }
    }
    let run = |exhaustive: bool| -> Result<u64, Error> {
        let mut cx = Context::new();
        let w = Width::new(12)?;
        let mut mixed = cx.symbol("x", w)?;
        let shift = cx.constant_u64(w, 5)?;
        let factor = cx.constant_u64(w, 0xd75)?;
        for i in 0..96 {
            let k = cx.constant_u64(w, (i * 147 + 1) & 4095)?;
            mixed = cx.add(mixed, k)?;
            mixed = cx.bin(BinOp::RotL, mixed, shift)?;
            mixed = cx.mul(mixed, factor)?;
        }
        let half = cx.constant_u64(w, 2048)?;
        let g = cx.cmp(CmpOpExt::Ult, mixed, half)?;
        let w = Width::W64;
        let [a, b, bias] = [0x1234, 0x5010, 0x77].map(|v| cx.constant_u64(w, v).unwrap());
        let raw = cx.select(g, a, b)?;
        let target = cx.add(raw, bias)?;
        let mut cfg = Config::default();
        if !exhaustive {
            cfg.prove.enumeration_work = 0;
        }
        let clock = Polls(Cell::new(0));
        let answer = Solver::new(cfg).enumerate_values_within(
            &mut cx,
            target,
            2,
            &[],
            Some(Deadline::new(&clock, 1)),
        )?;
        assert_eq!(answer, Values::Exact(words(w, &[0x12ab, 0x5087])));
        Ok(clock.0.get())
    };
    // Exhaustive enumeration polls the host clock during the assignment loop.
    // A witnessed cover takes the identical path with either enumeration setting.
    assert_eq!(run(true)?, run(false)?);
    Ok(())
}

#[test]
fn exhaustive_fallback_finds_an_unsampled_rare_target() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(12)?;
    let x = cx.symbol("x", w)?;
    let rare = cx.constant_u64(w, 0x247)?;
    let guard = cx.eq(x, rare)?;
    let a = cx.constant_u64(w, 51)?;
    let b = cx.constant_u64(w, 401)?;
    let target = cx.select(guard, a, b)?;
    let samples = bitwright::sample::collect(&mut cx, &[target], None, &Default::default())?;
    assert_eq!(samples.values(&mut cx, target, 2)?, words(w, &[401]));
    let before = cx.len();
    assert_eq!(
        Solver::default().enumerate_values(&mut cx, target, 2)?,
        Values::Exact(words(w, &[51, 401]))
    );
    assert_eq!(
        cx.len(),
        before,
        "the exhaustive fallback needs no blocking predicates"
    );
    Ok(())
}
