//! Quadratic equality with a unit partial derivative at the observed precision.
mod common;

use bitwright::engine::{Budget, End, Engine, Phase, Run, Strategy};
use bitwright::{BitVec, Bounded, Context, Error, Expr, ParseOptions, SymbolKey, Width};
use common::Canonical;

fn compares() -> Engine {
    Engine::builder()
        .strategy(Strategy::new("affine roots", vec![Phase::Compares]))
        .build()
        .unwrap()
}

fn size(cx: &mut Context, roots: &[Expr]) -> u32 {
    let Bounded::Exact(v) = cx.dag_size(roots, u32::MAX).unwrap() else {
        unreachable!()
    };
    v
}

fn reduces(e: &Engine, bits: u16, src: &str, target: &str) -> Result<(), Error> {
    let opts = ParseOptions::width(Width::new(bits)?);
    let mut cx = Context::new();
    let p = cx.parse(src, &opts)?;
    let out = e.simplify(&mut cx, p)?;
    assert_eq!(out.end, End::Completed);
    assert!(out.relies_on.is_none());
    let q = cx.parse(target, &opts)?;
    assert_eq!(
        out.expr,
        q,
        "W={bits} {src} -> {}, expected {target}",
        cx.display(out.expr)
    );
    assert!(size(&mut cx, &[out.expr]) < size(&mut cx, &[p]));
    Ok(())
}

#[test]
fn scaled_permutations_and_translations() -> Result<(), Error> {
    for e in [compares(), Engine::standard()] {
        for bits in [8, 16, 31, 64, 65, 127, 128, 257, 512] {
            let n = bits - 1;
            let same = format!("trunc<{n}>(x)==trunc<{n}>(y)");
            reduces(&e, bits, "12*x*x+10*x==12*y*y+10*y", &same)?;
            reduces(&e, bits, "(12*x+10)*x==(12*y+10)*y", &same)?;
            reduces(&e, bits, "12*x*x+10*x==138", &format!("trunc<{n}>(x)==3"))?;
            reduces(
                &e,
                bits,
                "12*x*x+10*x!=108*y*y+246*y+138",
                &format!("trunc<{n}>(x-3*y)!=3"),
            )?;
        }
    }
    Ok(())
}

#[test]
fn choose_short_slopes_and_keep_both_parities() -> Result<(), Error> {
    let e = compares();
    for bits in [8, 32, 63, 64, 129, 256, 511, 512] {
        // Either input can be eliminated. Solving in the wrong direction
        // would materialize the full-width inverse of three.
        reduces(&e, bits, "2*x*x+4*x*y-6*y*y+3*x+49*y==65", "x+3*y==5")?;
        reduces(&e, bits, "2*y*y+4*x*y-6*x*x+3*y+49*x==65", "y+3*x==5")?;
        reduces(
            &e,
            bits,
            "x*x-2*x*y-3*y*y-3*x-11*y==10",
            "(x+y == -2) | (x-3*y == 5)",
        )?;
        reduces(
            &e,
            bits,
            "x*x-2*x*y-3*y*y-3*x-11*y!=10",
            "(x+y != -2) & (x-3*y != 5)",
        )?;
        // The remainder at the trial slope is the top bit times y².
        // Adjusting the slope trades it for the null function y*(y-1).
        reduces(
            &e,
            bits,
            &format!("2*x*x+3*x-2*y*y-3*y+((y*y-y)<<{})==0", bits - 1),
            "x==y",
        )?;
    }
    Ok(())
}

#[test]
fn translated_roots_cross_limb_boundaries() -> Result<(), Error> {
    let e = compares();
    for (bits, lost) in [(65, 1), (127, 2), (129, 1), (257, 1), (512, 63)] {
        let w = Width::new(bits)?;
        let m = bits - lost;
        let j = m - 2;
        let k = m - 5;
        // Expand (2*x+4*y+1)*(x-s*y-t). The first factor is always
        // odd. Both constants need bits well above the low limb.
        let src = format!(
            "let s=(1<<{k})+3; let t=(1<<{j})+5;
             (2*x*x+(4-2*s)*x*y-4*s*y*y+(1-2*t)*x-(s+4*t)*y-t)<<{lost} == 0"
        );
        let mut cx = Context::new();
        let p = cx.parse(&src, &ParseOptions::width(w))?;
        let out = e.simplify(&mut cx, p)?;
        assert_eq!(out.end, End::Completed);
        assert!(out.relies_on.is_none());
        assert!(size(&mut cx, &[out.expr]) < size(&mut cx, &[p]));
        let oracle = Canonical::new(&mut cx, &[p, out.expr]);
        for y in 0..=3u64 {
            for delta in [0, 1] {
                for high in [false, true] {
                    // x = t+s*y+delta, with an arbitrary discarded bit.
                    let mut limbs = [0u64; 8];
                    limbs[0] = 5 + 3 * y + delta;
                    for (bit, set) in [(j, true), (k, y & 1 != 0), (k + 1, y & 2 != 0), (m, high)] {
                        if set {
                            limbs[usize::from(bit / 64)] |= 1u64 << (bit % 64);
                        }
                    }
                    let env = [
                        (SymbolKey::from("x"), BitVec::wrapping_from_limbs(w, &limbs)),
                        (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
                    ];
                    let values = oracle.eval(&env, &[]);
                    assert_eq!(values[0].bit(0), delta == 0);
                    assert_eq!(values[0], values[1], "W={bits} {env:?}");
                }
            }
        }
    }
    Ok(())
}

fn exhaustive(e: &Engine, w: Width, inputs: &[String]) -> Result<(), Error> {
    let mut cx = Context::new();
    let opt = ParseOptions::width(w);
    let mut roots = Vec::new();
    for s in inputs {
        let p = cx.parse(s, &opt)?;
        let out = e.simplify(&mut cx, p)?;
        assert_eq!(out.end, End::Completed);
        assert!(out.relies_on.is_none());
        roots.extend([p, out.expr]);
    }
    let oracle = Canonical::new(&mut cx, &roots);
    for x in 0..1 << w.bits() {
        for y in 0..1 << w.bits() {
            let env = [
                (SymbolKey::from("x"), BitVec::from_u64(w, x)?),
                (SymbolKey::from("y"), BitVec::from_u64(w, y)?),
            ];
            for (s, pair) in inputs.iter().zip(oracle.eval(&env, &[]).as_chunks::<2>().0) {
                assert_eq!(pair[0], pair[1], "W={} {s} at x={x}, y={y}", w.bits());
            }
        }
    }
    Ok(())
}

#[test]
fn every_one_and_two_bit_coefficient_vector() -> Result<(), Error> {
    let e = compares();
    for bits in [1u16, 2] {
        let inputs = (0..1u32 << (6 * bits))
            .map(|k| {
                let [a, b, c, d, e, f] =
                    std::array::from_fn(|i| (k >> (i * bits as usize)) & ((1 << bits) - 1));
                format!("{a}*x*x+{b}*x*y+{c}*y*y+{d}*x+{e}*y+{f}==0")
            })
            .collect::<Vec<_>>();
        exhaustive(&e, Width::new(bits)?, &inputs)?;
    }
    Ok(())
}

#[test]
fn translated_aliases_and_near_misses() -> Result<(), Error> {
    let e = compares();
    for bits in 3..=6 {
        let inputs = [
            "(x-y-1)*(x-3*y-2)==0",
            "(x-y-1)*(x-3*y-2)!=0",
            "(x-y-1)*(x-3*y-1)==0",
            "(x-y-1)*(x-3*y-2)==1",
            "(2*x+1)*(x+y+3)==0",
            "x*x+x+y==0",
            "2*x*x+x==2*rotl(x,1)*rotl(x,1)+rotl(x,1)",
            "(2*x*x+x)&5==(2*y*y+y)&5",
            "(2*x*x+x)&7==(2*y*y+y)&3",
            "extract<1,2>(2*x*x+x)==extract<1,2>(2*y*y+y)",
            "trunc<2>(2*x*x+x)==trunc<2>(2*y*y+y)",
            "trunc<2>(2*x*x+x)==trunc<2>(y)",
            "2*x*x+x+((y*y-y)<<H)==0",
            "2*x*x+x+((y*y-y)<<L)==0",
            "2*x*x+x+((y*y-y)<<L)!=0",
        ]
        .map(|s| {
            s.replace('H', &(bits - 1).to_string())
                .replace('L', &(bits - 2).to_string())
        });
        exhaustive(&e, Width::new(bits)?, &inputs)?;
    }
    Ok(())
}

#[test]
fn a_cut_and_retained_summands_do_not_poison_a_solo_rewrite() -> Result<(), Error> {
    for engine in [compares(), Engine::standard()] {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let lhs = cx.parse("12*x*x+10*x", &opt)?;
        let rhs = cx.parse("12*y*y+10*y", &opt)?;
        let pred = cx.eq(lhs, rhs)?;
        let small = Run::default().with_per_call(Budget::default().with_pass_work(1));
        assert!(matches!(
            engine.run(&mut cx, &[pred], small)?.roots[0].end,
            End::BudgetTerminated(_)
        ));
        let solo = cx.parse("trunc<63>(x)==trunc<63>(y)", &opt)?;
        assert_eq!(engine.simplify(&mut cx, pred)?.expr, solo);
        for roots in [[pred, lhs, rhs], [rhs, lhs, pred]] {
            let before = size(&mut cx, &roots);
            let out = engine.run(&mut cx, &roots, Run::default())?;
            assert!(
                out.roots
                    .iter()
                    .all(|r| r.relies_on.is_none() && r.end == End::Completed)
            );
            let after = out.roots.iter().map(|r| r.expr).collect::<Vec<_>>();
            assert!(size(&mut cx, &after) <= before);
            assert_eq!(engine.simplify(&mut cx, pred)?.expr, solo);
        }
    }
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn translated_roots_need_no_sat_search() -> Result<(), Error> {
    use bitwright::prove::{Config, Outcome, Question};
    let cfg = Config::default()
        .with_strict(true)
        .with_max_nodes(1)
        .with_samples(0)
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_enumeration_work(0)
        .with_algebra_work(0)
        .with_escalation(false);
    for (lhs, rhs) in [
        ("12*x*x+10*x==12*y*y+10*y", "trunc<63>(x)==trunc<63>(y)"),
        ("12*x*x+10*x==108*y*y+246*y+138", "trunc<63>(x-3*y)==3"),
        ("2*x*x+4*x*y-6*y*y+3*x+49*y==65", "x+3*y==5"),
        ("x*x-2*x*y-3*y*y-3*x-11*y==10", "(x+y == -2) | (x-3*y == 5)"),
        ("3*x*x+18*x==0x7fffffffffffffe5", "0:1"),
        ("x*x+x*y+y*y-12*x-15*y!=0x7fffffffffffffc1", "1:1"),
    ] {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W64);
        let a = cx.parse(lhs, &opts)?;
        let b = cx.parse(rhs, &opts)?;
        let p = cx.eq(a, b)?;
        let mut q = Question::valid(&mut cx, p, &cfg)?;
        assert!(
            matches!(q.solve(&mut cx, cfg.limits())?, Outcome::Proved(None)),
            "{lhs}"
        );
        assert!(q.stats().simplification.decided);
    }
    Ok(())
}

#[test]
fn odd_valuation_after_translation() -> Result<(), Error> {
    for e in [compares(), Engine::standard()] {
        for bits in [16, 17, 32, 63, 64, 65, 127, 128, 257, 512] {
            // Largest odd index below the observed width.
            let k = (bits - 2) | 1;
            for (p, value) in [
                (format!("3*x*x+18*x == (1<<{k})-27"), false),
                (format!("x*x+x*y+y*y-12*x-15*y != (1<<{k})-63"), true),
                (format!("7*(x+3*y-5)*(x+3*y-5) == 1<<{k}"), false),
                // Strip one common bit before testing the target's valuation.
                (
                    format!("2*x*x+2*x*y+2*y*y-24*x-30*y == (1<<{})-126", k - 1),
                    false,
                ),
            ] {
                let mut cx = Context::new();
                let input = cx.parse(&p, &ParseOptions::width(Width::new(bits)?))?;
                let out = e.simplify(&mut cx, input)?;
                assert_eq!(out.end, End::Completed);
                assert!(out.relies_on.is_none());
                assert_eq!(
                    out.expr,
                    cx.bool(value)?,
                    "W{bits} {p} -> {}",
                    cx.display(out.expr)
                );
            }
        }
    }
    Ok(())
}

#[test]
fn translated_square_units_use_only_the_remaining_bits() -> Result<(), Error> {
    let e = compares();
    for bits in 2..=5 {
        let w = Width::new(bits)?;
        let modulus = 1u32 << bits;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        for a in (1..modulus).step_by(2) {
            let mut attainable = vec![false; modulus as usize];
            for x in 0..modulus {
                attainable[(a * (x + 1).pow(2) % modulus) as usize] = true;
            }
            for target in 1..modulus {
                // Include a top-bit y*(y-1) term, identically zero.
                let src = format!(
                    "{a}*x*x+{}*x+{}*(y*y-y)=={}",
                    2 * a % modulus,
                    modulus / 2,
                    (target + modulus - a) % modulus
                );
                let input = cx.parse(&src, &opts)?;
                let out = e.simplify(&mut cx, input)?;
                let impossible = cx.as_const(out.expr)?.is_some_and(|v| v.is_zero());
                assert_eq!(impossible, !attainable[target as usize], "W{bits} {src}");
            }
        }
    }
    Ok(())
}

#[test]
fn linked_inputs_can_force_a_nonzero_low_bit() -> Result<(), Error> {
    let e = compares();
    for bits in [16, 65, 257, 512] {
        // With y=x+1 these become 36*(6*x+1)^2 and
        // 17*x^2+319*x+9437. Divide out the common scale first.
        reduces(
            &e,
            bits,
            "let y=x+1; 9*x*x+198*x*y+1089*y*y-162*x-1782*y+729==16",
            "0:1",
        )?;
        reduces(
            &e,
            bits,
            "let y=x+1; 2*(7*x*x-3*x*y+13*y*y-301*x+597*y+8827)!=32",
            "1:1",
        )?;
        reduces(&e, bits, "trunc<5>(4*(x*x-x+2*x*y+y*y-y))==4:5", "0:1")?;
    }
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn impossible_quadratics_stop_before_circuit_construction() -> Result<(), Error> {
    use bitwright::prove::{Config, Outcome, Question};
    let cfg = Config::default()
        .with_strict(true)
        .with_max_nodes(1)
        .with_max_conflicts(0)
        .with_enumeration_work(0)
        .with_samples(0)
        .with_algebra_work(0)
        .with_escalation(false)
        .with_simplify_budget(Budget::default().with_new_nodes(0));
    for bits in [16, 32, 63, 64, 65, 127, 257, 512] {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::new(bits)?);
        let k = (bits - 2) | 1;
        for src in [
            format!("3*x*x+18*x != (1<<{k})-27"),
            format!("x*x+x*y+y*y-12*x-15*y != (1<<{k})-63"),
            "5*(x+3*y-1)*(x+3*y-1) != 4".to_owned(),
            "trunc<11>(x*x+2*x) != 19:11".to_owned(),
            "let y=x+1; 9*x*x+198*x*y+1089*y*y-162*x-1782*y+729!=16".to_owned(),
            "let y=x+1; 2*(7*x*x-3*x*y+13*y*y-301*x+597*y+8827)!=32".to_owned(),
            "x*x-x+2*x*y+y*y-y!=1".to_owned(),
        ] {
            let input = cx.parse(&src, &opts)?;
            let mut q = Question::valid(&mut cx, input, &cfg)?;
            let outcome = q.solve(&mut cx, cfg.limits())?;
            assert!(
                matches!(outcome, Outcome::Proved(None)),
                "W{bits} {src}: {outcome:?}"
            );
            let stats = q.stats();
            assert_eq!((stats.nodes, stats.searches), (0, 0));
            let spent = stats.simplification.spent;
            assert_eq!(
                (spent.node_visits, spent.rewrites, spent.new_nodes),
                (1, 1, 0)
            );
        }
    }
    Ok(())
}

#[test]
fn translated_valuation_requires_the_exact_residual() -> Result<(), Error> {
    let e = compares();
    for bits in 3..=6 {
        let inputs = [
            // A residual linear term or symbolic product can absorb the target.
            "3*(x+1)*(x+1)+2*y==2",
            "3*(x+1)*(x+1)+2*y*y==2",
            "3*(x+1)*(x+1)+y*(x+1)==2",
            "y*(x+1)*(x+1)==2",
            "x*x+x*y+y*y==0",
            "x*x+x*y+y*y==4",
            "x*x+x*y+y*y!=2",
            "(3*x*x+2)&5==0",
            "extract<1,2>(3*x*x)==extract<1,2>(2)",
            "trunc<2>(3*x*x+2)==0",
            "((x*x+x*y+y*y+4)&3)==0",
            // Each term can be the one that changes the output parity.
            "x*x-x+x*y+y*y-y==1",
            "x*x+2*x*y+y*y-y==1",
            "x*x-x+2*x*y+y*y==1",
            "x*x-x+2*x*y+y*y-y==0",
            "extract<1,2>(x*x-x+y*y-y)==1:2",
        ]
        .map(str::to_owned);
        exhaustive(&e, Width::new(bits)?, &inputs)?;
    }
    Ok(())
}

#[test]
fn contradiction_respects_budget_and_fold_veto() -> Result<(), Error> {
    use bitwright::engine::Hooks;
    struct Veto;
    impl Hooks for Veto {
        fn fold_known(&self, _: &Context, _: Expr) -> bool {
            false
        }
    }
    let engine = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let lhs = cx.parse("x*x+x*y+y*y-12*x-15*y", &opts)?;
    let pred = cx.parse("x*x+x*y+y*y-12*x-15*y==0x7fffffffffffffc1", &opts)?;
    let tiny = Run::default().with_per_call(Budget::default().with_pass_work(1));
    assert!(matches!(
        engine.run(&mut cx, &[pred], tiny)?.roots[0].end,
        End::BudgetTerminated(_)
    ));
    let veto = Run::default().with_hooks(&Veto);
    assert_eq!(engine.run(&mut cx, &[pred], veto)?.roots[0].expr, pred);
    let out = engine.run(&mut cx, &[pred, lhs], Run::default())?;
    assert_eq!(out.roots[0].expr, cx.bool(false)?);
    assert_eq!(out.roots[1].expr, lhs);
    assert_eq!(engine.simplify(&mut cx, pred)?.expr, cx.bool(false)?);

    // Bit 8 survives the low mask. The unshifted polynomial is always
    // odd because x*x and x (likewise y*y and y) have the same parity.
    struct Reject;
    impl Hooks for Reject {
        fn revision(&self) -> u64 {
            1
        }
        fn admit(&self, _: &Context, _: Expr, _: Expr, _: bitwright::engine::By<'_>) -> bool {
            false
        }
    }
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::new(129)?);
    let odd = cx.parse("((3*x*x+6*x*y+7*y*y+5*x+9*y+1)<<8)&0x7ffffffff==0", &opts)?;
    let expected = cx.bool(false)?;
    assert_eq!(engine.simplify(&mut cx, odd)?.expr, expected);
    for hooks in [&Veto as &dyn Hooks, &Reject] {
        let out = engine.run(&mut cx, &[odd], Run::default().with_hooks(hooks))?;
        assert_eq!(out.roots[0].expr, odd);
        assert_eq!(engine.simplify(&mut cx, odd)?.expr, expected);
    }
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn expiry_on_the_last_simplifier_poll_cannot_cache_a_proof() -> Result<(), Error> {
    use bitwright::engine::{Clock, Deadline};
    use bitwright::prove::Unknown;
    use bitwright::solve::{Answers, Solver, Status, Tier};
    use std::cell::Cell;

    struct Ticks(Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            let tick = self.0.get() + 1;
            self.0.set(tick);
            tick
        }
    }

    // Calibrate on a fresh context so neither run inherits any cached work.
    let run = |limit| -> Result<_, Error> {
        let mut cx = Context::new();
        let p = cx.parse("3*x*x+18*x==0x7fffffe5", &ParseOptions::width(Width::W32))?;
        let mut solver = Solver::default().with_answers(Answers::new());
        solver.assert(&cx, p)?;
        let clock = Ticks(Cell::new(0));
        let deadline = Deadline::new(&clock, limit).with_check_every(1);
        let status = solver.check_within(&mut cx, &[], Some(deadline))?;
        Ok((cx, solver, status, clock.0.get()))
    };
    let (_, reference, status, last) = run(u64::MAX)?;
    assert_eq!(status, Status::Unsat);
    assert_eq!(reference.tier(), Some(Tier::Simplifier));
    assert_ne!(last, 0);

    let (mut cx, mut solver, status, _) = run(last)?;
    assert_eq!(status, Status::Unknown(Unknown::Deadline));
    assert!(solver.answers().unwrap().is_empty());
    assert_eq!(solver.check(&mut cx)?, Status::Unsat);
    assert_eq!(solver.tier(), Some(Tier::Simplifier));
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn short_empty_trials_preserve_the_normal_simplifiers_budget() -> Result<(), Error> {
    use bitwright::{
        prove,
        solve::{self, Solver, Status},
    };

    // After translation and normalization, x²+xy+y² or 3*x² would have
    // to attain a target of odd valuation. The initial word
    // trial only receives 1/16 of the available work. If it cannot even
    // cover its smallest polynomial, keep the ordinary simplifier's budget.
    for (bits, text, work) in [
        (16, "x*x+x*y+y*y-12*x-15*y == 0x7fc1", 686),
        (32, "x*x+x*y+y*y-12*x-15*y == 0x7fffffc1", 677),
        (64, "x*x+x*y+y*y-12*x-15*y == 0x7fffffffffffffc1", 686),
        (64, "3*x*x+18*x == 0x7fffffffffffffe5", 1371),
        (32, "2*(x*x)+(2*(x*y)+(2*(y*y)+(-6)*y)) == 0x3ffffffa", 1821),
    ] {
        let mut cx = Context::new();
        let e = cx.parse(text, &ParseOptions::width(Width::new(bits)?))?;
        let p = prove::Config::default()
            .with_strict(true)
            .with_max_nodes(1)
            .with_max_conflicts(0)
            .with_simplify_budget(Budget::default().with_pass_work(work));
        let mut solver = Solver::new(solve::Config::default().with_quick(None).with_prove(p));
        solver.assert(&cx, e)?;
        assert_eq!(solver.check(&mut cx)?, Status::Unsat, "{text}");
    }
    Ok(())
}
