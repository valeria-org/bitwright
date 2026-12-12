use bitwright::check::{CheckConfig, check_program};
use bitwright::engine::{Engine, Run, Strategy};
use bitwright::prove::{Incremental, IncrementalAnswer, Limits};
use bitwright::rules::{Ledger, RuleProgram};
use bitwright::solve::{self, Solver, Status};
use bitwright::synth::{Config, CostFn, synthesize};
use bitwright::{Assumptions, BitVec, Context, Expr, ParseOptions, SymbolKey, Width};

fn gates(cx: &mut Context, term: Expr) -> crate::Result<(usize, &'static str)> {
    let zero = cx.zero(cx.width(term)?)?;
    equality(cx, term, zero)
}

fn equality(cx: &mut Context, term: Expr, target: Expr) -> crate::Result<(usize, &'static str)> {
    let p = cx.eq(term, target)?;
    let mut inc = Incremental::new(1 << 22);
    let status = inc.solve(cx, &[p], Limits::conflicts(100))?;
    let label = match status {
        IncrementalAnswer::Sat(model) => {
            assert!(cx.eval(&[p], model.as_slice())?[0].is_ones());
            "SAT"
        }
        IncrementalAnswer::Unknown(_) => "unknown",
        _ => "UNSAT",
    };
    Ok((inc.nodes(), label))
}

// Keep the direct incremental query as a circuit-size control. Compare it
// with the solver's word-level stages without allowing any SAT conflicts.
fn word_check(
    cx: &mut Context,
    term: Expr,
    target: Expr,
) -> crate::Result<Option<solve::DecidedBy>> {
    let predicate = cx.eq(term, target)?;
    let no_search = bitwright::prove::Config::default()
        .with_max_conflicts(0)
        .with_max_nodes(1);
    let cfg = solve::Config::default()
        .with_quick(None)
        .with_prove(no_search);
    let mut solver = Solver::new(cfg);
    solver.assert(cx, predicate)?;
    match solver.check(cx)? {
        Status::Sat => {
            assert_eq!(solver.value(cx, predicate)?, Some(BitVec::from_bool(true)));
            Ok(solver.decided_by())
        }
        Status::Unsat => panic!("a signed byte times one reaches the test value"),
        _ => Ok(None),
    }
}
pub fn run() -> crate::Result {
    let program = RuleProgram::compile(include_str!("candidates.bwr")).unwrap();
    let checks = check_program(&program, &CheckConfig::default());
    for r in &checks {
        println!("{} {:?} {}", r.name, r.verdict, r.evidence);
    }
    let ledger = Ledger::from_checks(&checks);
    let engine = Engine::builder()
        .builtin()
        .program(program, &ledger)
        .strategy(Strategy::standard().with_rule_groups(&["audit.casts"]))
        .build()?;
    let stock = Engine::standard();
    let mut checked = 0;
    for src in [
        "srem(sext<64>(x:8), sext<64>(y:8))",
        "srem(zext<64>(x:8), zext<64>(y:8))",
        "zext<64>(x:8) >>u zext<64>(y:8)",
        "zext<64>(x:8) >>u sext<64>(y:8)",
        "zext<64>(x:8) >>s zext<64>(y:8)",
        "zext<64>(x:8) >>s sext<64>(y:8)",
        "sext<64>(x:8) >>s zext<64>(y:8)",
        "sext<64>(x:8) >>s sext<64>(y:8)",
        "udiv(zext<64>(x:8), zext<64>(y:8))",
        "sdiv(zext<64>(x:8), zext<64>(y:8))",
        "sdiv(sext<64>(x:8), sext<64>(y:8))",
    ] {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let q = cx.parse(src, &o)?;
        let mut a = Assumptions::new();
        let guard = if src.starts_with("sdiv(sext") {
            "y:8 != -1"
        } else {
            "0 <u y:8"
        };
        let m = cx.parse(guard, &o)?;
        let id = a.assume_true(&mut cx, m)?;
        let default = stock.simplify(&mut cx, q)?.expr;
        let open = engine.simplify(&mut cx, q)?.expr;
        let out = engine
            .run(&mut cx, &[q], Run::default().with_assumptions(&a))?
            .roots[0];
        let guarded = src.contains("div");
        let result = if guarded { out.expr } else { open };
        if guarded {
            assert_eq!(open, q);
            assert!(out.relies_on.may_use(id));
        }
        assert_ne!(q, result);
        if std::env::args().any(|a| a == "--verify-stock") {
            let built_in = if guarded {
                assert_eq!(default, q, "{src} lost its guard");
                let under = stock
                    .run(&mut cx, &[q], Run::default().with_assumptions(&a))?
                    .roots[0];
                assert!(under.relies_on.may_use(id), "{src} lost reliance");
                under.expr
            } else {
                default
            };
            assert_eq!(built_in, result, "{src} stock and trial disagree");
        }
        let mut env = [
            (SymbolKey::from("x"), BitVec::zero(Width::W8)),
            (SymbolKey::from("y"), BitVec::zero(Width::W8)),
        ];
        for x in 0..=255 {
            env[0].1 = BitVec::wrapping_from_u64(Width::W8, x);
            for y in 0..=255 {
                env[1].1 = BitVec::wrapping_from_u64(Width::W8, y);
                let values = cx.eval(&[q, result, m], &env[..])?;
                if !guarded || !values[2].is_zero() {
                    assert_eq!(values[0], values[1], "{src}, x={x}, y={y}");
                    checked += 1;
                }
            }
        }
        print!(
            "{src}  stock {}  candidate {}  guarded {guarded}  ",
            cx.display(default),
            cx.display(result)
        );
        if !guarded {
            let old = gates(&mut cx, q)?;
            let new = gates(&mut cx, result)?;
            print!("nodes and status {old:?} -> {new:?}");
        }
        println!();
    }
    println!("compared {checked} eligible pairs");
    products()
}

pub fn products() -> crate::Result {
    for src in [
        "sext<64>(sext<32>(x:8) * sext<32>(y:8))",
        "sext<64>(x:8) * sext<64>(y:8)",
    ] {
        let mut cx = Context::new();
        let term = cx.parse(src, &ParseOptions::width(Width::W64))?;
        let cost = CostFn::bit_work();
        let out = synthesize(&mut cx, term, &Config::default().with_bit_work())?
            .expect("narrow the signed product");
        let expected = cx.parse(
            "sext<64>(sext<16>(x:8) * sext<16>(y:8))",
            &ParseOptions::width(Width::W64),
        )?;
        assert_eq!(out, expected);
        let before = gates(&mut cx, term)?;
        let after = gates(&mut cx, out)?;
        let target = cx.symbol("target", Width::W64)?;
        let wide = equality(&mut cx, term, target)?;
        let narrow = equality(&mut cx, out, target)?;
        let value = cx.constant_u64(Width::W64, 37)?;
        let fixed = equality(&mut cx, out, value)?;
        let variable_stage = word_check(&mut cx, out, target)?;
        let fixed_stage = word_check(&mut cx, out, value)?;
        println!(
            "narrow product at 37 {fixed:?}, solver with zero SAT conflicts allowed, free target {variable_stage:?}, target 37 {fixed_stage:?}"
        );
        if std::env::args().any(|a| a == "--verify-stock") {
            assert_eq!(variable_stage, Some(solve::DecidedBy::Probe));
            assert!(fixed_stage.is_some());
            assert!(before.0 <= 32 && after.0 <= 32);
            assert_eq!((before.1, after.1), ("SAT", "SAT"));
            assert!(narrow.0 < wide.0);
        }
        let shown = cx.display(out).to_string();
        println!(
            "{src} -> {shown}  DAG {} -> {}  bit work {} -> {}  zero {before:?} -> {after:?}  full word {wide:?} -> {narrow:?}",
            cx.post_order(&[term])?.len(),
            cx.post_order(&[out])?.len(),
            cost.dag_cost(&mut cx, term)?,
            cost.dag_cost(&mut cx, out)?,
        );
    }
    Ok(())
}
