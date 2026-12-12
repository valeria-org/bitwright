#![cfg(feature = "prove")]

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use bitwright::ext::{ExtId, ExtOp, ExtSig, Registry};
use bitwright::prove::{Backend, Incremental, IncrementalAnswer as Answer, Limits, sat};
use bitwright::{BitVec, Context, ContextConfig, Error, Expr, KnownBits, SymbolKey, Width};

// Count assumptions at the backend boundary. A small public model alone
// would not tell us whether old declarations were still being resubmitted.
#[derive(Debug)]
struct Counted(sat::Solver, Arc<AtomicUsize>);

impl Backend for Counted {
    fn new_var(&mut self) -> sat::Var {
        self.0.new_var()
    }

    fn add_clause(&mut self, lits: &[sat::Lit]) {
        Backend::add_clause(&mut self.0, lits);
    }

    fn solve_assuming(&mut self, lits: &[sat::Lit], limits: Limits) -> sat::Answer {
        self.1.store(lits.len(), Relaxed);
        Backend::solve_assuming(&mut self.0, lits, limits)
    }

    fn failed_assumptions(&self) -> Vec<sat::Lit> {
        self.0.failed_assumptions()
    }

    fn conflicts(&self) -> u64 {
        self.0.conflicts()
    }

    fn propagations(&self) -> u64 {
        self.0.propagations()
    }
}

#[test]
fn declarations_and_model_entries_are_local_to_each_question() -> Result<(), Error> {
    let mut cx = Context::new();
    let count = Arc::new(AtomicUsize::new(0));
    let mut inc = Incremental::on(Counted(sat::Solver::new(), count.clone()), 4096);
    let limits = Limits::conflicts(1000);
    for i in 0..64 {
        let name = format!("x{i}");
        let p = cx.symbol(name.as_str(), Width::W1)?;
        cx.declare_known(p, KnownBits::constant(&BitVec::from_bool(true)))?;
        let Answer::Sat(model) = inc.solve(&mut cx, &[p], limits)? else {
            panic!("declared predicate must hold");
        };
        assert_eq!(count.load(Relaxed), 2);
        assert_eq!(
            model,
            [(SymbolKey::from(name.as_str()), BitVec::from_bool(true))]
        );
    }
    let p = cx.symbol("x2", Width::W1)?;
    cx.declare_known(p, KnownBits::constant(&BitVec::from_bool(false)))?;
    assert!(matches!(
        inc.solve(&mut cx, &[p], limits)?,
        Answer::Unsat(_)
    ));
    cx.declare_known(p, KnownBits::unknown(Width::W1))?;
    assert!(matches!(inc.solve(&mut cx, &[p], limits)?, Answer::Sat(_)));
    assert_eq!(count.load(Relaxed), 1);
    assert_eq!(inc.solve(&mut cx, &[], limits)?, Answer::Sat(vec![]));
    assert_eq!(count.load(Relaxed), 0);
    Ok(())
}

struct LowBit;

impl ExtOp for LowBit {
    fn name(&self) -> &str {
        "test.low"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [_] => Ok(ExtSig::new(&[("bit", Width::W1)])),
            _ => Err("expected one argument".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::from_bool(args[0].bit(0).unwrap());
    }
}

// Store the host result in a one-entry table. Neither the array nor the
// unexpanded inner call is visible in the original predicates.
struct ReadLow;

impl ExtOp for ReadLow {
    fn name(&self) -> &str {
        "test.read_low"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [x, y] if x == y => Ok(ExtSig::new(&[("bit", Width::W1)])),
            _ => Err("expected two indices".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::from_bool(args[0] == args[1] && args[0].bit(0).unwrap());
    }
    fn expand(&self, cx: &mut Context, args: &[Expr]) -> Option<Result<Vec<Expr>, Error>> {
        let op = cx.registry()?.id("test.low")?;
        Some((|| {
            let width = cx.width(args[0])?;
            let low = cx.ext_output(op, 0, &[args[0]])?;
            let zero = cx.bool(false)?;
            let empty = cx.array_const(width, zero)?;
            let table = cx.array_store(empty, args[0], low)?;
            // LowBit(0) is false. A second possible alias keeps the read in
            // array theory instead of folding it to a scalar selector.
            let origin = cx.zero(width)?;
            let table = cx.array_store(table, origin, zero)?;
            Ok(vec![cx.array_select(table, args[1])?])
        })())
    }
}

fn fixture() -> (Context, ExtId, ExtId) {
    // The outer expansion needs the sibling operation in the finished registry.
    let registry = Registry::builder()
        .register(LowBit)
        .unwrap()
        .register_unchecked(ReadLow)
        .unwrap()
        .build();
    let low = registry.id("test.low").unwrap();
    let table = registry.id("test.read_low").unwrap();
    (
        Context::with_registry(ContextConfig::default(), Arc::new(registry)),
        low,
        table,
    )
}

#[test]
fn independent_calls_and_a_reordered_large_model_replay() -> Result<(), Error> {
    let (mut cx, low, _) = fixture();
    let mut inc = Incremental::new(8192);
    let limits = Limits::conflicts(10_000);
    let mut requested = Vec::new();
    let mut expected = Vec::new();
    for i in 0..64 {
        let name = format!("key{i}");
        let x = cx.symbol(name.as_str(), Width::W8)?;
        let v = BitVec::wrapping_from_u64(Width::W8, i * 2 + 1);
        cx.declare_known(x, KnownBits::constant(&v))?;
        let p = cx.ext_output(low, 0, &[x])?;
        let Answer::Sat(model) = inc.solve(&mut cx, &[p], limits)? else {
            panic!("the declared byte is odd");
        };
        assert_eq!(model, [(SymbolKey::from(name.as_str()), v)]);
        if i % 3 != 0 {
            requested.push(p);
            expected.extend(model);
        }
    }
    requested.reverse();
    requested.push(requested[0]);
    let Answer::Sat(model) = inc.solve(&mut cx, &requested, limits)? else {
        panic!("odd inputs must hold together");
    };
    assert_eq!(model, expected);
    assert!(
        cx.eval(&requested, &model[..])?
            .iter()
            .all(|v| !v.is_zero())
    );
    Ok(())
}

#[test]
fn expansion_edges_supply_active_theory_terms() -> Result<(), Error> {
    let (mut cx, low, table) = fixture();
    let mut inc = Incremental::new(4096);
    let limits = Limits::conflicts(10_000);
    let old = cx.symbol("old", Width::W1)?;
    let old_predicate = cx.ext_output(low, 0, &[old])?;
    assert!(matches!(
        inc.solve(&mut cx, &[old_predicate], limits)?,
        Answer::Sat(_)
    ));
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let p = cx.ext_output(table, 0, &[x, y])?;
    for (a, b) in [(2, 2), (1, 0), (1, 1)] {
        for (s, v) in [(x, a), (y, b)] {
            cx.declare_known(
                s,
                KnownBits::constant(&BitVec::wrapping_from_u64(Width::W8, v)),
            )?;
        }
        let answer = inc.solve(&mut cx, &[p], limits)?;
        if (a, b) == (1, 1) {
            let Answer::Sat(model) = answer else {
                panic!("matching odd index")
            };
            assert_eq!(model.len(), 2);
            assert_eq!(cx.eval(&[p], &model[..])?, [BitVec::from_bool(true)]);
            assert!(inc.array_model().is_some());
        } else {
            assert!(matches!(answer, Answer::Unsat(_)));
        }
    }
    Ok(())
}

#[test]
fn rollback_compacts_symbol_and_call_slots_in_blast_order() -> Result<(), Error> {
    let (mut cx, low, _) = fixture();
    let limits = Limits::conflicts(1000);
    let mut inc = Incremental::new(1024);
    let x = cx.symbol("x", Width::W1)?;
    let p = cx.ext_output(low, 0, &[x])?;
    let at = cx.checkpoint();
    let y = cx.symbol("y", Width::W1)?;
    let q = cx.ext_output(low, 0, &[y])?;
    // Reverse the allocation order so that retaining x moves both positions.
    assert!(matches!(
        inc.solve(&mut cx, &[q, p], limits)?,
        Answer::Sat(_)
    ));
    inc.forget_since(at);
    cx.rollback(at)?;
    let z = cx.symbol("z", Width::W8)?;
    cx.declare_known(z, KnownBits::constant(&BitVec::one(Width::W8)))?;
    let r = cx.ext_output(low, 0, &[z])?;
    let nx = cx.not(x)?;
    assert!(matches!(
        inc.solve(&mut cx, &[p, nx], limits)?,
        Answer::Unsat(_)
    ));
    let Answer::Sat(model) = inc.solve(&mut cx, &[r], limits)? else {
        panic!("new input has an odd witness");
    };
    assert_eq!(model.len(), 1);
    assert_eq!(cx.eval(&[r], &model[..])?, [BitVec::from_bool(true)]);
    Ok(())
}
