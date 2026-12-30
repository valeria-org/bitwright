//! The algebraic normal form decision: against every assignment of small random circuits, and
//! on questions that hold by the linearity of xor over conjunctions, which the search does not
//! decide.

use super::super::anf::{self, Verdict};
use super::*;

/// A random circuit of `inputs` inputs and `gates` gates (conjunctions, exclusive ors,
/// multiplexers, complements on the edges): every literal built.
fn circuit(rng: &mut Rng, g: &mut Aig, inputs: u32, gates: u32) -> Vec<aig::L> {
    let mut lits: Vec<aig::L> = (0..inputs).map(|_| g.input()).collect();
    for _ in 0..gates {
        let pick = |rng: &mut Rng| {
            let l = lits[rng.below(lits.len() as u64) as usize];
            l ^ rng.below(2) as u32
        };
        let (a, b, c) = (pick(rng), pick(rng), pick(rng));
        lits.push(match rng.below(4) {
            0 => g.xor(a, b),
            1 => g.mux(a, b, c),
            2 => g.or(a, b),
            _ => g.and(a, b),
        });
    }
    lits
}

/// With an allowance it never spends, the decision is the truth: valid exactly when no
/// assignment meets the constraints and fails the goal, and otherwise a witness that does.
#[test]
fn the_normal_form_decides_every_small_circuit() {
    let mut rng = Rng(0xa1f);
    let (mut valid, mut failed) = (0, 0);
    for round in 0..4000 {
        let mut g = Aig::new();
        let inputs = 1 + rng.below(6) as u32;
        let gates = 2 + rng.below(14) as u32;
        let lits = circuit(&mut rng, &mut g, inputs, gates);
        let pick =
            |rng: &mut Rng| lits[rng.below(lits.len() as u64) as usize] ^ rng.below(2) as u32;
        let goal = match round % 3 {
            // A goal that is often valid: an equality of two nodes, or a conjunction.
            0 => {
                let (a, b) = (pick(&mut rng), pick(&mut rng));
                g.xnor(a, b)
            }
            1 => {
                let (a, b) = (pick(&mut rng), pick(&mut rng));
                let (x, y) = (g.or(a, b), g.or(a, b ^ 1));
                let both = g.and(x, y);
                g.xnor(both, a)
            }
            _ => pick(&mut rng),
        };
        let constraints: Vec<aig::L> = (0..rng.below(3)).map(|_| pick(&mut rng)).collect();
        // Inputs are the nodes 1..=inputs, in order.
        let fails_at = |ones: &dyn Fn(u32) -> bool| {
            let vals = g.eval_all(ones);
            constraints.iter().all(|&c| Aig::value(&vals, c)) && !Aig::value(&vals, goal)
        };
        let truth = (0..1u32 << inputs).all(|m| !fails_at(&|k| m >> k & 1 == 1));
        let alarm = super::super::Alarm::SILENT;
        let (verdict, stats) = anf::decide(&g, goal, &constraints, u64::MAX, alarm);
        assert!(stats.ran && stats.decided);
        match verdict {
            Verdict::Valid => {
                assert!(truth, "round {round}: valid, but an assignment fails");
                valid += 1;
            }
            Verdict::Fails(ones) => {
                assert!(!truth, "round {round}: a witness of a valid question");
                assert!(
                    fails_at(&|k| ones.contains(&(k + 1))),
                    "round {round}: the witness {ones:?} does not fail"
                );
                failed += 1;
            }
            Verdict::Unknown | Verdict::Deadline => {
                panic!("round {round}: undecided with no bound")
            }
        }
    }
    assert!(
        valid > 300 && failed > 300,
        "{valid} valid, {failed} failed"
    );
}

/// The low half of the carry-less product of `a` and `b` at `w` bits, a row per bit of `b`.
fn clmul(w: u16, a: &str, b: &str) -> String {
    (0..w)
        .map(|i| format!("select(extract<{i}, 1>({b}), {a} << {i}, 0)"))
        .collect::<Vec<_>>()
        .join(" ^ ")
}

/// `left == right` at `w` bits as the circuit alone decides it: not simplified, not sampled.
fn ask(w: u16, left: &str, right: &str, cfg: Config) -> (Outcome, Stats) {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::new(w).unwrap());
    let (a, b) = (cx.parse(left, &o).unwrap(), cx.parse(right, &o).unwrap());
    let cfg = cfg.with_simplify(false).with_samples(0);
    let mut q = Question::equal(&mut cx, a, b, &cfg).unwrap();
    let out = q.solve(&mut cx, cfg.limits()).unwrap();
    (out, q.stats())
}

/// Carry-less products of one multiplicand add up by their multipliers. The search leaves the
/// 16-bit question undecided after a million conflicts; the normal form proves the 64-bit one
/// with none, and refutes the same sum without its last term. At 128 bits the products are
/// more than the default allowance and fewer than the circuit's nodes.
#[test]
fn carry_less_products_are_decided_without_search() {
    for w in [8u16, 64, 128] {
        let sum = format!(
            "({}) ^ ({}) ^ ({})",
            clmul(w, "a", "b"),
            clmul(w, "a", "c"),
            clmul(w, "a", "(b ^ c ^ 1)")
        );
        let (out, stats) = ask(w, &sum, "a", Config::default());
        assert!(matches!(out, Outcome::Proved(None)), "{w} bits: {out:?}");
        assert!(stats.algebra.decided && stats.conflicts == 0, "{stats:?}");
        // A product in which every bit of both operands meets every other: no shortcut.
        assert!(
            stats.algebra.monomials >= u64::from(w) * u64::from(w),
            "{stats:?}"
        );

        let short = format!("({}) ^ ({})", clmul(w, "a", "b"), clmul(w, "a", "c"));
        let (out, stats) = ask(w, &short, "a", Config::default());
        // (`Question::refuted` replays the model on the question as asked.)
        assert!(matches!(out, Outcome::Refuted(_)), "{w} bits: {out:?}");
        assert!(stats.algebra.decided && stats.conflicts == 0, "{stats:?}");
    }
}

/// The carries of an addition have exponentially many monomials: the allowance stops the
/// attempt, what it cost is bounded by it, and the search decides as it did. Without an
/// allowance nothing is read.
#[test]
fn an_addition_is_left_to_the_search_within_the_allowance() {
    let (left, right) = ("(x ^ y) + ((x & y) << 1)", "x + y");
    let cfg = Config::default().with_algebra_work(1 << 10);
    let (out, stats) = ask(32, left, right, cfg);
    assert!(matches!(out, Outcome::Proved(_)), "{out:?}");
    assert!(stats.algebra.ran && !stats.algebra.decided, "{stats:?}");
    assert!(
        stats.algebra.products <= (stats.nodes as u64).max(1 << 10),
        "{stats:?}"
    );

    let (out, stats) = ask(32, left, right, Config::default().with_algebra_work(0));
    assert!(matches!(out, Outcome::Proved(_)), "{out:?}");
    assert_eq!(stats.algebra, Algebra::default());
}

#[test]
fn common_multiplier_cancels_when_inner_factors_prove_equal() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W32);
    let proved = cx
        .parse(
            "(m * (select(c, 0x99d0a12c:32, 0x99d0a129:32) >>u 5)) ^ (m * (0x99d0a120:32 >>u 5)) == 0",
            &o,
        )
        .unwrap();
    let out = valid(&mut cx, proved, &Config::default()).unwrap();
    assert!(matches!(out, Outcome::Proved(_)), "{out:?}");

    // Unequal inner factors with an even common multiplier must stay non-proved/refuted cleanly.
    let eq_unequal = cx.parse("(x << 1) * y == (x << 1) * z", &o).unwrap();
    let out_neq = valid(&mut cx, eq_unequal, &Config::default()).unwrap();
    assert!(matches!(out_neq, Outcome::Refuted(_)), "{out_neq:?}");
}
