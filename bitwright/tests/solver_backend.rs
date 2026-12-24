//! A search moved to another SAT solver answers as the one that started it.

#![cfg(feature = "prove")]

use bitwright::prove::{Config as Prove, sat};
use bitwright::solve::{Backend, Config, DecidedBy, Solver, Status};
use bitwright::{BinOp, CmpOp, Context, Error, Expr, UnOp, Width};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// Every stage that could answer first is off, and the search moves before its first
/// conflict.
fn moved() -> Config {
    Config::default()
        .with_quick(None)
        .with_orders(false)
        .with_congruence(false)
        .with_probes(0)
        .with_halves(false)
        .with_solve_equations(false)
        .with_prove(
            Prove::default()
                .with_simplify(false)
                .with_samples(0)
                .with_algebra_work(0)
                .with_enumeration_work(0),
        )
        .with_backend(Some(Backend::new(|| Box::new(sat::Solver::new()))))
        .with_backend_after(0)
}

/// Lemmas about stores, reads and equal arrays are found from models, so most of them reach
/// the solver only after the search moved.
#[test]
fn array_lemmas_reach_the_solver_that_took_over() -> Result<(), Error> {
    let mut rng = Rng(0x57_2026);
    let (w, one) = (Width::new(3).unwrap(), Width::W1);
    let (mut taken_over, mut unsat) = (0, 0);
    for case in 0..150 {
        let mut cx = Context::new();
        let mut words: Vec<Expr> = (0..4u64)
            .map(|k| cx.symbol(k, w))
            .collect::<Result<_, _>>()?;
        let mut arrays = vec![
            cx.array_symbol(100u64, w, w)?,
            cx.array_symbol(101u64, w, w)?,
        ];
        let mut asserted = Vec::new();
        for _ in 0..12 {
            let pick = |rng: &mut Rng, n: usize| rng.below(n as u64) as usize;
            let (a, b) = (pick(&mut rng, words.len()), pick(&mut rng, words.len()));
            let (a, b) = (words[a], words[b]);
            let (m, n) = (pick(&mut rng, arrays.len()), pick(&mut rng, arrays.len()));
            let (m, n) = (arrays[m], arrays[n]);
            match rng.below(6) {
                0 => arrays.push(cx.array_store(m, a, b)?),
                1 => words.push(cx.array_select(m, a)?),
                2 => words.push(cx.bin(BinOp::Add, a, b)?),
                op => {
                    let e = match op {
                        3 => cx.array_eq(m, n)?,
                        4 => cx.cmp(CmpOp::Ult, a, b)?,
                        _ => {
                            let r = cx.array_select(n, b)?;
                            cx.cmp(CmpOp::Eq, r, a)?
                        }
                    };
                    let e = if rng.below(2) == 0 {
                        e
                    } else {
                        cx.un(UnOp::Not, e)?
                    };
                    assert_eq!(cx.width(e)?, one);
                    asserted.push(e);
                }
            }
        }
        let mut answers = Vec::new();
        for cfg in [Config::default(), moved()] {
            let mut s = Solver::new(cfg);
            for &e in &asserted {
                s.assert(&cx, e)?;
            }
            let status = s.check(&mut cx)?;
            if status == Status::Sat {
                for &e in &asserted {
                    let v = s
                        .value(&mut cx, e)?
                        .expect("a model values every assertion");
                    assert!(!v.is_zero(), "case {case}");
                }
            }
            taken_over += u32::from(s.decided_by() == Some(DecidedBy::Backend));
            answers.push(status);
        }
        assert_eq!(answers[0], answers[1], "case {case}");
        unsat += u32::from(answers[0] == Status::Unsat);
    }
    assert!(taken_over > 50, "only {taken_over} searches moved");
    assert!((20..130).contains(&unsat), "{unsat} of 150 unsatisfiable");
    Ok(())
}

/// The two searches share one budget.
#[test]
fn a_moved_search_still_stops_at_its_limits() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(12).unwrap();
    let v: Vec<Expr> = (0..3u64)
        .map(|k| cx.symbol(k, w))
        .collect::<Result<_, _>>()?;
    let (xy, yz) = (
        cx.bin(BinOp::Mul, v[0], v[1])?,
        cx.bin(BinOp::Mul, v[1], v[2])?,
    );
    let (l, r) = (cx.bin(BinOp::Mul, xy, v[2])?, cx.bin(BinOp::Mul, v[0], yz)?);
    let e = cx.cmp(CmpOp::Ne, l, r)?;
    let cfg = moved();
    let prove = cfg.prove.with_max_conflicts(300).with_escalation(false);
    let mut s = Solver::new(cfg.with_prove(prove).with_backend_after(50));
    s.assert(&cx, e)?;
    let Status::Unknown(why) = s.check(&mut cx)? else {
        panic!("associativity of 12-bit products within 300 conflicts");
    };
    let text = format!("{why:?}");
    assert!(text.contains("Budget"), "{text}");
    Ok(())
}
