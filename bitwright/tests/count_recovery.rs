//! Count comparisons as the SMT-LIB importer and incremental solver actually see them.
#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::engine::{Budget, Clock};
use bitwright::prove::{self, Outcome, Question};
use bitwright::{Context, Error, ParseOptions, Width, smtlib, solve};

fn product() -> Result<String, Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let a = cx.parse("ctz(x*y)", &opts)?;
    let b = cx.parse("umin(ctz(x)+ctz(y),64)", &opts)?;
    smtlib::export(&mut cx, &[a, b])
}

fn limited() -> prove::Config {
    prove::Config::default()
        .with_strict(true)
        .with_max_nodes(1)
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_samples(0)
        .with_enumeration_work(0)
        .with_algebra_work(0)
        .with_escalation(false)
}

fn prove_product(cfg: prove::Config) -> Result<(Outcome, prove::Stats), Error> {
    let mut cx = Context::new();
    let declarations = product()?;
    let input = smtlib::import(&mut cx, &format!("{declarations}(assert (= root0 root1))"))?;
    let mut q = Question::valid(&mut cx, input.assertions[0], &cfg)?;
    let outcome = q.solve(&mut cx, cfg.limits())?;
    Ok((outcome, q.stats()))
}

#[test]
fn product_proof_spends_simplification_work_but_no_search() -> Result<(), Error> {
    let (answer, stats) = prove_product(limited())?;
    assert!(matches!(answer, Outcome::Proved(None)), "{answer:?}");
    assert!(stats.simplification.decided);
    assert!(stats.simplification.spent.pass_work > 0);
    assert_eq!((stats.nodes, stats.searches, stats.propagations), (0, 0, 0));
    for cfg in [
        limited().with_simplify(false),
        limited().with_certificate(true),
        limited().with_simplify_budget(Budget::ZERO),
        limited().with_simplify_budget(Budget::default().with_pass_work(0)),
    ] {
        let (answer, stats) = prove_product(cfg)?;
        assert!(matches!(answer, Outcome::Unknown(_)), "{cfg:?}: {answer:?}");
        assert!(!stats.simplification.decided);
        assert_eq!(stats.simplification.spent.pass_work, 0);
    }
    for budget in [
        Budget::default().with_pass_work(64),
        Budget::default().with_new_nodes(0),
    ] {
        let (answer, stats) = prove_product(limited().with_simplify_budget(budget))?;
        assert!(
            matches!(answer, Outcome::Unknown(_)),
            "{budget:?}: {answer:?}"
        );
        let used = stats.simplification.spent;
        assert!(used.pass_work <= budget.pass_work && used.new_nodes <= budget.new_nodes);
    }
    Ok(())
}

#[test]
fn streamed_assumption_and_named_assertion_keep_their_own_cores() -> Result<(), Error> {
    let cfg = solve::Config::default()
        .with_prove(limited())
        .with_quick(Some(solve::Config::quick_default().with_max_nodes(1)))
        .with_probes(0);
    let mut cx = Context::new();
    let mut session = smtlib::Session::new(&mut cx, &cfg);
    let mut out = String::new();
    session.feed(&product()?, &mut out)?;
    session.feed(
        "(define-fun agree () Bool (= root0 root1))
         (define-fun irrelevant () Bool true)
         (check-sat-assuming (irrelevant (not ",
        &mut out,
    )?;
    assert!(session.pending());
    session.feed(
        "agree)))
         (get-info :tier)
         (get-unsat-assumptions)
         (get-unsat-core)
         (check-sat)
         (push 1)
         (assert (! true :named unrelated))
         (assert (! (not agree) :named conflict))
         (check-sat)
         (get-unsat-core)
         (get-unsat-assumptions)
         (pop 1)
         (get-assertions)
         (check-sat)",
        &mut out,
    )?;
    assert_eq!(
        out,
        "unsat\n(:tier \"simplifier\")\n((not agree))\n()\nsat\nunsat\n(conflict)\n()\n()\nsat\n"
    );
    assert_eq!(session.summary().errors, 0);
    Ok(())
}

// An independent producer of priority selects, scanning an eight-bit word.
fn scan(word: &str, high_first: bool, result_bits: u8, sentinel: u128) -> String {
    let mut tree = format!("(_ bv{sentinel} {result_bits})");
    for rank in (0..8).rev() {
        let bit = if high_first { 7 - rank } else { rank };
        tree = format!(
            "(ite (= ((_ extract {bit} {bit}) {word}) #b1) (_ bv{rank} {result_bits}) {tree})"
        );
    }
    tree
}

fn session(script: &str) -> Result<String, Error> {
    // Require a genuine fallback when a count cannot be reconstructed.
    let cfg = solve::Config::default().with_probes(0);
    let mut out = String::new();
    let summary = smtlib::run(&mut Context::new(), script, &cfg, &mut out)?;
    assert_eq!(summary.errors, 0, "{out}");
    Ok(out)
}

#[test]
fn a_changed_zero_leaf_keeps_the_original_model_and_scope() -> Result<(), Error> {
    // Seven is also the last rank. Folding its two identical leaves produces
    // a valid seven-bit scan, whose answer on zero still differs from eight.
    for high_first in [false, true] {
        for sentinel in [6, 7] {
            let left = scan("x", high_first, 8, 8);
            let right = scan("x", high_first, 8, sentinel);
            let script = format!(
                "(declare-const x (_ BitVec 8))
                (define-fun full () (_ BitVec 8) {left})
                (define-fun altered () (_ BitVec 8) {right})
                (assert (! (distinct full altered) :named different))
                (check-sat)
                (get-value (x full altered))
                (push 1)
                (assert (! (distinct x #x00) :named nonzero))
                (check-sat)
                (get-unsat-core)
                (pop 1)
                (check-sat)
                (get-value (x))
                (reset-assertions)
                (assert (= x #x80))
                (check-sat)
                (get-value (x))"
            );
            assert_eq!(
                session(&script)?,
                format!(
                    "sat\n((x #x00) (full #x08) (altered #x0{sentinel}))\nunsat\n(different nonzero)\nsat\n((x #x00))\nsat\n((x #x80))\n"
                )
            );
        }
    }
    Ok(())
}

#[test]
fn a_sentinel_with_the_correct_low_limb_can_still_be_wrong() -> Result<(), Error> {
    let full = scan("x", false, 128, 8);
    let altered = scan("x", false, 128, (1 << 64) + 8);
    let script = format!(
        "(declare-const x (_ BitVec 8))
         (assert (distinct {full} {altered}))
         (check-sat)
         (get-value (x))"
    );
    assert_eq!(session(&script)?, "sat\n((x #x00))\n");
    Ok(())
}

#[test]
fn the_last_bit_test_cannot_use_an_all_bits_or_signed_positive_check() -> Result<(), Error> {
    let full = scan("x", false, 8, 8);
    for condition in ["(= (bvand x #xc0) #xc0)", "(bvslt #x00 (bvand x #x80))"] {
        // Only x=128 reaches the last test with bit 7 set. Bit 6 must
        // already be zero, and 128 is negative in an eight-bit signed test.
        let altered = full.replace("(= ((_ extract 7 7) x) #b1)", condition);
        let script = format!(
            "(declare-const x (_ BitVec 8))
             (define-fun full () (_ BitVec 8) {full})
             (define-fun altered () (_ BitVec 8) {altered})
             (assert (distinct full altered))
             (check-sat)
             (get-value (x full altered))"
        );
        assert_eq!(
            session(&script)?,
            "sat\n((x #x80) (full #x07) (altered #x08))\n"
        );
    }
    Ok(())
}

#[test]
fn adding_two_representable_counts_can_wrap_before_the_minimum() -> Result<(), Error> {
    // Each count fits four bits. Only x=y=0 makes their sum wrap.
    let a = scan("x", false, 4, 8);
    let b = scan("y", false, 4, 8);
    let prod = scan("(bvmul x y)", false, 4, 8);
    let script = format!(
        "(declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (define-fun product () (_ BitVec 4) {prod})
        (define-fun sum () (_ BitVec 4) (bvadd {a} {b}))
        (define-fun clipped () (_ BitVec 4) (ite (bvult sum #x8) sum #x8))
        (assert (distinct product clipped))
        (check-sat)
        (get-value (x y product sum clipped))"
    );
    assert_eq!(
        session(&script)?,
        "sat\n((x #x00) (y #x00) (product #x8) (sum #x0) (clipped #x0))\n"
    );
    Ok(())
}

#[test]
fn expired_session_does_not_cache_a_proof() -> Result<(), Error> {
    // Advance one tick during the first check, then stay still.
    // The identical retry must reach the simplifier without a stale result.
    struct AdvanceOnce(std::cell::Cell<u64>);
    impl Clock for AdvanceOnce {
        fn now_ticks(&self) -> u64 {
            let left = self.0.get();
            self.0.set(left.saturating_sub(1));
            u64::from(left == 0)
        }
    }
    let cfg = solve::Config::default()
        .with_prove(limited())
        .with_probes(0)
        .with_quick(Some(solve::Config::quick_default().with_max_nodes(1)));
    for reads in [1, 6] {
        let clock = AdvanceOnce(std::cell::Cell::new(reads));
        let mut cx = Context::new();
        let mut session = smtlib::Session::new(&mut cx, &cfg).with_time_limit(&clock, 1);
        let mut out = String::new();
        session.feed(&product()?, &mut out)?;
        session.feed(
            "(assert (not (= root0 root1)))
             (check-sat)(get-info :tier)
             (check-sat)(get-info :tier)",
            &mut out,
        )?;
        assert_eq!(
            out,
            "unknown\n(:tier \"\")\nunsat\n(:tier \"simplifier\")\n"
        );
    }
    Ok(())
}
