//! Wide products and divisions as unknowns: the solver answers as with complete circuits, on
//! its kept circuit and off it, across a stack of assertions, and in a search that moves to
//! another solver.

#![cfg(feature = "prove")]

use bitwright::fp::{FpCmpOp, FpFormat, FpOp, RoundingMode};
use bitwright::prove::{Config as Prove, sat};
use bitwright::solve::{Backend, Config, CoreItem, DecidedBy, Solver, Status};
use bitwright::{BitVec, Context, Error, Expr, ParseOptions, SymbolKey, Width};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// Nothing answers before a circuit does.
fn circuits() -> Config {
    Config::default()
        .with_orders(false)
        .with_congruence(false)
        .with_probes(0)
        .with_halves(false)
        .with_hensel(false)
        .with_affine_bits(false)
        .with_solve_equations(false)
        .with_prove(
            Prove::default()
                .with_simplify(false)
                .with_samples(0)
                .with_algebra_work(0)
                .with_enumeration_work(0),
        )
}

/// The prover alone, whose search moves before its first conflict.
fn moved() -> Config {
    circuits()
        .with_quick(None)
        .with_backend(Some(Backend::new(|| Box::new(sat::Solver::new()))))
        .with_backend_after(0)
}

/// Whether `es` hold at some `x` and `y` below 16.
fn holds_somewhere(cx: &mut Context, es: &[Expr]) -> Result<bool, Error> {
    for v in 0..256u64 {
        let env = [
            (SymbolKey::from("x"), BitVec::from_u64(Width::W32, v % 16)?),
            (SymbolKey::from("y"), BitVec::from_u64(Width::W32, v / 16)?),
        ];
        if cx.eval(es, &env[..])?.iter().all(|v| !v.is_zero()) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn predicate(rng: &mut Rng) -> String {
    let word = |rng: &mut Rng| {
        [
            "x", "y", "x + y", "x - y", "y - x", "x ^ 5", "~y", "x * y", "x << 20",
        ][rng.below(9) as usize]
    };
    let op = [
        "({a}) * ({b})",
        "udiv({a}, {b})",
        "urem({a}, {b})",
        "sdiv({a}, {b})",
        "srem({a}, {b})",
        "umulhi({a}, {b})",
        "smulhi({a}, {b})",
    ][rng.below(7) as usize];
    let made = op.replace("{a}", word(rng)).replace("{b}", word(rng));
    let k = rng.below(12);
    match rng.below(5) {
        0 => format!("{made} == {k}"),
        1 => format!("{made} == ({}) + {k}", word(rng)),
        2 => format!("{made} <u {k}"),
        3 => format!("{made} >s {k}"),
        _ => format!("{made} != ({})", word(rng)),
    }
}

/// The same stack of assertions, pushed, popped and assumed, under each way to search.
#[test]
fn a_stack_of_wide_operations_is_answered_as_by_evaluation() -> Result<(), Error> {
    let o = ParseOptions::width(Width::W32);
    let mut rng = Rng(0x58_1001);
    let (mut sat, mut unsat, mut open, mut taken_over) = (0, 0, 0, 0);
    for case in 0..25 {
        let mut cx = Context::new();
        let mut solvers = [
            Solver::new(circuits()),
            Solver::new(circuits().with_abstraction(false)),
            Solver::new(circuits().with_quick(None)),
            Solver::new(moved()),
        ];
        let mut stack = vec![cx.parse("(x <u 16) & (y <u 16)", &o)?];
        for s in &mut solvers {
            s.assert(&cx, stack[0])?;
        }
        for _ in 0..4 {
            let kept = stack.len();
            let pushed = cx.parse(&predicate(&mut rng), &o)?;
            let assumed = cx.parse(&predicate(&mut rng), &o)?;
            stack.push(pushed);
            let mut asked = stack.clone();
            asked.push(assumed);
            let truth = holds_somewhere(&mut cx, &asked)?;
            let pop = rng.below(2) == 0;
            for (k, s) in solvers.iter_mut().enumerate() {
                s.push();
                s.assert(&cx, pushed)?;
                match s.check_assuming(&mut cx, &[assumed])? {
                    Status::Sat => {
                        assert!(truth, "case {case}, solver {k}");
                        for &e in &asked {
                            assert!(!s.value(&mut cx, e)?.unwrap().is_zero(), "case {case}");
                        }
                        sat += 1;
                    }
                    Status::Unsat => {
                        assert!(!truth, "case {case}, solver {k}");
                        let core: Vec<Expr> = (s.unsat_core(&mut cx)?.unwrap_or_default())
                            .into_iter()
                            .map(|item| match item {
                                CoreItem::Assertion(i) => stack[i],
                                _ => assumed,
                            })
                            .chain([stack[0]])
                            .collect();
                        assert!(!holds_somewhere(&mut cx, &core)?, "case {case}, solver {k}");
                        unsat += 1;
                    }
                    other => panic!("case {case}, solver {k}: {other:?}"),
                }
                let by = s.decided_by();
                assert!(k != 1 || by != Some(DecidedBy::Abstraction));
                open += u32::from(by == Some(DecidedBy::Abstraction));
                taken_over += u32::from(by == Some(DecidedBy::Backend));
                if pop {
                    s.pop(1)?;
                }
            }
            if pop {
                stack.truncate(kept);
            }
        }
    }
    assert!(sat > 60 && unsat > 60, "{sat} {unsat}");
    assert!(
        open > 40,
        "{open} answers before the circuits were complete"
    );
    assert!(taken_over > 40, "{taken_over} searches moved");
    Ok(())
}

/// A rounded product keeps the order and the sign of its factors, which takes no multiplier.
#[test]
fn rounded_products_are_bounded_without_a_multiplier() -> Result<(), Error> {
    let f = FpFormat::F64;
    for config in [circuits(), circuits().with_quick(None), moved()] {
        let mut cx = Context::new();
        let [x, y] = ["x", "y"].map(|name| cx.symbol(name, Width::W64).unwrap());
        let zero = cx.zero(Width::W64)?;
        let two = cx.constant_u64(Width::W64, 2f64.to_bits())?;
        let ten = cx.constant_u64(Width::W64, 10f64.to_bits())?;
        let mut s = Solver::new(config);
        for v in [x, y] {
            for e in [
                cx.fp_cmp(f, FpCmpOp::Le, zero, v)?,
                cx.fp_cmp(f, FpCmpOp::Le, v, two)?,
            ] {
                s.assert(&cx, e)?;
            }
        }
        let xy = cx.fp(FpOp::Mul(RoundingMode::Rne), f, &[x, y])?;
        let high = cx.fp_cmp(f, FpCmpOp::Lt, ten, xy)?;
        let low = cx.fp_cmp(f, FpCmpOp::Lt, xy, zero)?;
        assert_eq!(s.check_assuming(&mut cx, &[high])?, Status::Unsat);
        assert_eq!(s.check_assuming(&mut cx, &[low])?, Status::Unsat);
        let quotient = cx.fp(FpOp::Div(RoundingMode::Rne), f, &[x, two])?;
        let more = cx.fp_cmp(f, FpCmpOp::Lt, x, quotient)?;
        assert_eq!(s.check_assuming(&mut cx, &[more])?, Status::Unsat);
        let some = cx.fp_cmp(f, FpCmpOp::Lt, quotient, xy)?;
        assert_eq!(s.check_assuming(&mut cx, &[some])?, Status::Sat);
        assert!(!s.value(&mut cx, some)?.unwrap().is_zero());
    }
    Ok(())
}
