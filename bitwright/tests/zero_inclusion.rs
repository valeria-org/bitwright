//! Directional zero-set reductions checked on the original words, including
//! correlated cut atoms that cannot take arbitrary independent values.
mod common;

use bitwright::engine::{Budget, End, Engine, Phase, Run, Strategy};
use bitwright::{BitVec, Context, Error, ParseOptions, SymbolKey, Width};
use common::Canonical;

fn compares() -> Engine {
    Engine::builder()
        .strategy(Strategy::new("zero inclusion", vec![Phase::Compares]))
        .build()
        .unwrap()
}

fn inclusion_terms(bits: u16) -> String {
    if bits == 2 {
        // At two bits a shift argument can simplify to a bare parity
        // predicate. The lowest set bit of x|y survives in this f, so
        // f = 0 forces x = y = 0.
        return "let f=(x|y)+2*(x&y); let g=(x&z)+2*(y&z);".to_owned();
    }
    // f = 0 forces x^y even. In g the extra masked term therefore
    // vanishes after the outer shift.
    let shift = bits - 2;
    format!("let d=x^y; let f=d+2*z; let g=(f+((d&z)<<{shift}))<<1;")
}

// Check both truth values. An incorrect fold to either constant fails.
fn check_counterexample(e: &Engine, w: Width, src: &str, witness: [u128; 3]) -> Result<(), Error> {
    let mut cx = Context::new();
    let input = cx.parse(src, &ParseOptions::width(w))?;
    let out = e.simplify(&mut cx, input)?;
    assert!(out.relies_on.is_none());
    let oracle = Canonical::new(&mut cx, &[input, out.expr]);
    for ([x, y, z], expected) in [([0, 0, 0], true), (witness, false)] {
        let env = [("x", x), ("y", y), ("z", z)]
            .map(|(k, v)| (SymbolKey::from(k), BitVec::wrapping_from_u128(w, v)));
        let values = oracle.eval(&env, &[]);
        assert_eq!(values[0].bit(0), expected, "{src} at {env:?}");
        assert_eq!(values[0], values[1], "{src} at {env:?}");
    }
    Ok(())
}

#[test]
fn forward_inclusion_and_its_negation_reduce_at_each_width() -> Result<(), Error> {
    let e = compares();
    for bits in 2..=128 {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let terms = inclusion_terms(bits);
        for (pair, expected) in [("(f!=0) | (g==0)", true), ("(f==0) & (g!=0)", false)] {
            let input = cx.parse(&format!("{terms} {pair}"), &opts)?;
            let out = e.simplify(&mut cx, input)?;
            assert_eq!(out.end, End::Completed);
            assert!(out.relies_on.is_none());
            assert_eq!(
                out.expr,
                cx.bool(expected)?,
                "W={bits} {pair} -> {}",
                cx.display(out.expr)
            );
        }
        let reverse = format!("{terms} (g!=0) | (f==0)");
        check_counterexample(&e, w, &reverse, [1 << (bits - 1), 0, 0])?;
    }
    Ok(())
}

#[test]
fn both_sides_of_each_comparison_contribute() -> Result<(), Error> {
    let e = compares();
    for (src, expected) in [
        // No explicit Add or Sub. The comparison supplies the difference.
        ("(5*(x^y)!=6*z) | (10*(x^y)==12*z)", true),
        ("(12*z!=10*(x^y)) & (6*z==5*(x^y))", false),
        // At the five-atom limit, the bias still forces two low zero bits.
        (
            "let d=x^y; (d+4*(z&t)!=12) | (2*(d+4*(z&t)+((d&a)<<5))==24)",
            true,
        ),
    ] {
        let mut cx = Context::new();
        let input = cx.parse(src, &ParseOptions::width(Width::W8))?;
        let out = e.simplify(&mut cx, input)?;
        assert_eq!(
            out.expr,
            cx.bool(expected)?,
            "{src} -> {}",
            cx.display(out.expr)
        );
    }
    Ok(())
}

#[test]
fn check_direction_polarity_and_correlated_words_exhaustively() -> Result<(), Error> {
    let w = Width::new(4)?;
    let opts = ParseOptions::width(w);
    let mut cx = Context::new();
    let e = compares();
    let cases = [
        // The odd rows of the consequent may be a strict subset.
        ("(3*x+5*y!=8*(x&y)) | (((x^y)&z)==0)", true),
        ("(3*x+5*y!=8*(x&y)) | (((x|y)&z)==0)", false),
        // Moving the perturbation down one bit destroys inclusion.
        ("((x^y)+2*z!=0) | (2*((x^y)+2*z+(((x^y)&z)<<1))==0)", false),
        ("((x^y)+2*z==0) & (2*((x^y)+2*z+(((x^y)&z)<<1))!=0)", false),
        // Equal polarities cannot use the opposite-polarity rule.
        ("((x^y)+2*z==0) | (2*(x^y)+4*z==0)", false),
        ("((x^y)+2*z!=0) & (2*(x^y)+4*z!=0)", false),
        // The antecedent is x+y == 0. Treating the two squares as
        // independent would allow an impossible counterexample.
        ("((x^y)+2*(x&y)!=0) | (x*x==y*y)", true),
        ("((x^y)+2*(x&y)!=0) | (x*x==y*z)", false),
        // A nonuniform mask and nonlinear product each form a shared cut.
        ("let d=(x*y)^(x&3); (d+2*z!=0) | (2*d+4*z==0)", true),
        (
            "let d=(x*y)^(x&3); (d+2*z!=0) | (2*((x*y)^(x&7))+4*z==0)",
            false,
        ),
    ];
    let mut roots = Vec::new();
    for (src, _) in cases {
        let input = cx.parse(src, &opts)?;
        let out = e.simplify(&mut cx, input)?;
        assert!(out.relies_on.is_none());
        roots.extend([input, out.expr]);
    }
    let oracle = Canonical::new(&mut cx, &roots);
    let mut observed = vec![[false; 2]; cases.len()];
    for packed in 0..4096 {
        let env = [
            ("x", packed & 15),
            ("y", packed >> 4 & 15),
            ("z", packed >> 8),
        ]
        .map(|(k, v)| (SymbolKey::from(k), BitVec::wrapping_from_u64(w, v)));
        let vals = oracle.eval(&env, &[]);
        for (i, pair) in vals.as_chunks::<2>().0.iter().enumerate() {
            assert_eq!(pair[0], pair[1], "{} at {env:?}", cases[i].0);
            observed[i][usize::from(pair[0].bit(0))] = true;
        }
    }
    for ((src, valid), seen) in cases.into_iter().zip(observed) {
        assert_eq!(seen, [!valid, true], "{src}");
    }
    Ok(())
}

#[test]
fn paired_wide_tests_preserve_the_observed_prefix() -> Result<(), Error> {
    let e = compares();
    for bits in [65, 96, 127, 128] {
        let w = Width::new(bits)?;
        let shift = bits - 64;
        let terms = "let d=x^y; let f=7*x+9*y+2*(d&z)-16*(x&y);";
        let mut cx = Context::new();
        let same = format!("{terms} ((f<<{shift})==0) == ((d<<{shift})==0)");
        let input = cx.parse(&same, &ParseOptions::width(w))?;
        let out = e.simplify(&mut cx, input)?;
        assert_eq!(
            out.expr,
            cx.bool(true)?,
            "W={bits} {}",
            cx.display(out.expr)
        );
        // Removing one additional bit from just one test changes its zero set.
        let shorter = format!("{terms} ((f<<{shift})==0) == ((d<<{})==0)", shift + 1);
        check_counterexample(&e, w, &shorter, [1 << 63, 0, 0])?;
    }
    Ok(())
}

#[test]
fn high_bits_of_constants_and_shift_counts_change_the_answer() -> Result<(), Error> {
    let e = compares();
    // A weight that differs only in bit 126 must still be distinguished
    // after the outer shift. The observation differs in exactly bit 127.
    let coefficient = (9u128 << 65) + (1u128 << 126);
    let src = format!("let d=x^y; (5*d+(3*z<<65)!=0) | ((15*d+{coefficient}*z)<<1==0)");
    check_counterexample(&e, Width::W128, &src, [3 << 65, 0, 0u128.wrapping_sub(5)])?;
    // At W129, 5*d + (3*z << 65) vanishes for this input, but
    // shifting the masked d by 62 then 1 leaves bit 128 set.
    check_counterexample(
        &e,
        Width::new(129)?,
        &format!("let a=x; {DELAYED_WIDE}"),
        [3 << 65, 0, (1 << 64) - 5],
    )?;
    // The first shift saturates. Truncating its count would turn it into
    // the same shift used on the other side.
    check_counterexample(
        &e,
        Width::W128,
        "let a=17*(x^y); (a!=17) | (a+(z<<18446744073709551617)==17+(z<<1))",
        [1, 0, 1],
    )?;
    Ok(())
}

#[test]
fn masked_nonlinear_cuts_preserve_distinct_high_bits() -> Result<(), Error> {
    let mut cx = Context::new();
    let engine = compares();
    let opts = ParseOptions::width(Width::W128);
    // The operands of a cast can be wider than the proof. Only identical
    // projections may share a cut, even through masks and complements.
    let terms = "\
        let p=x:129*y:129; let m=0x8000000000000000000000000000000b;
        let a=trunc<128>(p)&m; let b=(u*u)&m;
        let f=7*((~a)^b)+(v<<65); let g=21*(a^(~b))+3*(v<<65);";
    let good = cx.parse(&format!("{terms} (f!=-7) | (g==-21)"), &opts)?;
    assert_eq!(engine.simplify(&mut cx, good)?.expr, cx.bool(true)?);
    let bad = cx.parse(
        &format!("{terms} (f!=-7) | (g+(extract<1,128>(p)&m)==-21)"),
        &opts,
    )?;
    let out = engine.simplify(&mut cx, bad)?;
    let oracle = Canonical::new(&mut cx, &[bad, out.expr]);
    let wide = Width::new(129)?;
    for high in [0, 1] {
        let inputs = [
            (
                SymbolKey::from("x"),
                BitVec::from_limbs(wide, &[0, 0, high])?,
            ),
            (SymbolKey::from("y"), BitVec::one(wide)),
            (SymbolKey::from("u"), BitVec::zero(Width::W128)),
            (SymbolKey::from("v"), BitVec::zero(Width::W128)),
        ];
        let vals = oracle.eval(&inputs, &[]);
        assert_eq!(vals[0].bit(0), high == 0);
        assert_eq!(vals[0], vals[1]);
    }
    Ok(())
}

#[test]
fn oversized_and_mixed_widths_preserve_the_counterexample() -> Result<(), Error> {
    let e = compares();
    // Dropping the top bit from both signatures would erase y << 64.
    check_counterexample(
        &e,
        Width::new(65)?,
        "let f=(x^y)+2*z; (f!=0) | (f+(y<<64)==0)",
        [1, 1, 0],
    )?;
    check_counterexample(
        &e,
        Width::new(129)?,
        "let f=(x^y)+2*z; (f!=0) | (f+(y<<128)==0)",
        [1, 1, 0],
    )?;
    // The narrow zero only constrains eight of the sixteen columns.
    check_counterexample(
        &e,
        Width::W16,
        "let f=(x^y)+2*z; (trunc<8>(f)!=0) | (f==0)",
        [0, 0, 128],
    )
}

// The coefficient 3 * 2^31 forces d to be divisible by 2^31.
// The second predicate triples the sum and loses one high bit,
// so the masked perturbation shifted by 32 disappears as well.
const DELAYED: &str =
    "let d=x^y; (5*d+0x180000000*z!=0) | ((15*d+0x480000000*z+((d&a)<<32))<<1==0)";

const DELAYED_WIDE: &str = "let d=x^y; (5*d+(3*z<<65)!=0) | ((15*d+(9*z<<65)+((d&a)<<62))<<1==0)";

#[test]
fn a_small_signature_budget_does_not_hide_a_later_reduction() -> Result<(), Error> {
    let e = compares();
    // At 4096 the main pass can complete while its smaller signature
    // allowance runs out. An inconclusive probe must not settle the root.
    for (w, src) in [(Width::W64, DELAYED), (Width::W128, DELAYED_WIDE)] {
        for cap in [0, 32, 256, 1024, 4096, 32768] {
            let mut cx = Context::new();
            let input = cx.parse(src, &ParseOptions::width(w))?;
            let limited = e.run(
                &mut cx,
                &[input],
                Run::default().with_per_call(Budget::default().with_pass_work(cap)),
            )?;
            assert!(limited.stats.pass_work <= cap);
            let got = limited.roots[0];
            assert!(got.relies_on.is_none());
            if let Some(value) = cx.as_const(got.expr)? {
                assert!(value.is_ones());
            }
            let again = e.simplify(&mut cx, input)?;
            assert_eq!(again.end, End::Completed);
            assert_eq!(again.expr, cx.bool(true)?, "W={w:?} cap={cap}");
        }
    }
    Ok(())
}

#[test]
fn a_host_can_veto_a_previously_memoized_fold() -> Result<(), Error> {
    use bitwright::engine::Hooks;
    struct Veto;
    impl Hooks for Veto {
        fn fold_known(&self, _: &Context, _: bitwright::Expr) -> bool {
            false
        }
    }
    let e = compares();
    // With one more observed bit the perturbation must start one bit later.
    let delayed_129 = DELAYED_WIDE.replace("<<62", "<<63");
    for (w, src) in [
        (Width::W64, DELAYED),
        (Width::W128, DELAYED_WIDE),
        (Width::new(129)?, delayed_129.as_str()),
    ] {
        let mut cx = Context::new();
        let input = cx.parse(src, &ParseOptions::width(w))?;
        let expected = cx.bool(true)?;
        assert_eq!(e.simplify(&mut cx, input)?.expr, expected);
        let veto = e.run(&mut cx, &[input], Run::default().with_hooks(&Veto))?;
        assert!(cx.as_const(veto.roots[0].expr)?.is_none());
        assert_eq!(e.simplify(&mut cx, input)?.expr, expected);
    }
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn native_inclusion_proof_needs_no_search() -> Result<(), Error> {
    use bitwright::prove::{Config, Outcome, Question};
    for (w, src) in [(Width::W64, DELAYED), (Width::W128, DELAYED_WIDE)] {
        let mut cx = Context::new();
        let input = cx.parse(src, &ParseOptions::width(w))?;
        let cfg = Config::default()
            .with_strict(true)
            .with_simplify_budget(Budget::fuel(65536))
            .with_max_nodes(1)
            .with_max_conflicts(0)
            .with_max_propagations(0)
            .with_samples(0)
            .with_enumeration_work(0)
            .with_algebra_work(0)
            .with_escalation(false);
        let mut q = Question::valid(&mut cx, input, &cfg)?;
        assert!(matches!(
            q.solve(&mut cx, cfg.limits())?,
            Outcome::Proved(None)
        ));
        assert!(q.stats().simplification.decided);
    }
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn refutations_replay_on_the_original_correlated_inputs() -> Result<(), Error> {
    use bitwright::prove::{Config, Outcome, Question};
    let mut cx = Context::new();
    let goal = cx.parse(
        "((p^q)+2*(p&q)!=0) | (p*p==q*r)",
        &ParseOptions::width(Width::W8),
    )?;
    let cfg = Config::default();
    let mut q = Question::valid(&mut cx, goal, &cfg)?;
    let Outcome::Refuted(model) = q.solve(&mut cx, cfg.limits())? else {
        panic!("expected a counterexample")
    };
    assert!(!Canonical::new(&mut cx, &[goal]).eval(&model, &[])[0].bit(0));
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn the_word_trial_does_not_cache_a_proof_after_timeout() -> Result<(), Error> {
    use bitwright::engine::{Clock, Deadline};
    use bitwright::prove::Unknown;
    use bitwright::solve::{Answers, Config, Solver, Status};
    use std::cell::Cell;

    struct Ticks(Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            self.0.replace(self.0.get() + 1)
        }
    }

    for limit in 0..8 {
        let mut cx = Context::new();
        let input = cx.parse(DELAYED, &ParseOptions::width(Width::W64))?;
        let goal = cx.not(input)?;
        let mut solver = Solver::new(Config::default()).with_answers(Answers::new());
        let clock = Ticks(Cell::new(0));
        let deadline = Deadline::new(&clock, limit).with_check_every(1);
        let status = solver.check_within(&mut cx, &[goal], Some(deadline))?;
        if clock.0.get() > limit {
            assert_eq!(status, Status::Unknown(Unknown::Deadline));
            assert!(solver.answers().unwrap().is_empty());
        }
        assert_eq!(solver.check_assuming(&mut cx, &[goal])?, Status::Unsat);
    }
    Ok(())
}
