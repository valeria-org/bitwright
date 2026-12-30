//! The prover: the SAT solver against brute force (with every proof checked), the blaster
//! against bitwright's evaluator on every operator, and proofs and refutations end to end.

use super::aig::Aig;
use super::sat::{Answer, Limits, Lit, Solver, Step};
use super::*;
use crate::testutil::{Gen, Rng};
use crate::{BinOp, CmpOpExt, ParseOptions, UnOp};

mod algebra;
mod bitvectors;
mod carry_save;
mod cases;
mod cuts;
mod lazy;
mod parity_encoding;
mod peepholes;
mod problems;
mod relations;
mod sampling;
mod sat_families;
mod scoped_facts;
mod sums;
mod sweeping;

#[test]
fn a_gate_is_built_once_however_many_share_an_operand() {
    let mut g = Aig::new();
    let xs: Vec<_> = (0..5_000).map(|_| g.input()).collect();
    let hub = g.input();
    // Enough gates for the table to be moved several times, all but a few of them away from
    // the slots their common operand selects.
    let gates: Vec<_> = xs.iter().map(|&x| g.and(hub, x)).collect();
    let len = g.len();
    for (&x, &gate) in xs.iter().zip(&gates) {
        assert_eq!(g.and(x, hub), gate);
    }
    assert_eq!(g.len(), len);
    let distinct: IdSet<u32> = gates.iter().copied().collect();
    assert_eq!(distinct.len(), xs.len());
}

#[test]
fn only_a_large_question_is_simplified_within_less_than_its_budget() {
    let mut cx = Context::new();
    let mut sum = cx.symbol("x0", Width::W32).unwrap();
    let mut goals = Vec::new();
    for i in 1..=2_000 {
        let x = cx.symbol(format!("x{i}"), Width::W32).unwrap();
        sum = cx.add(sum, x).unwrap();
        if [100, 2_000].contains(&i) {
            goals.push(cx.ne(sum, x).unwrap().index());
        }
    }
    let whole = Config::default();
    let budget =
        |cx: &mut Context, goal, cfg: &Config| sized_config(cx, goal, cfg).unwrap().simplify_budget;
    assert_eq!(budget(&mut cx, goals[0], &whole), whole.simplify_budget);
    let large = budget(&mut cx, goals[1], &whole);
    assert!(large.node_visits < whole.simplify_budget.node_visits);
    assert!(large.node_visits > 16 * 4_000);
    // A caller's smaller budget stays the limit.
    let small = Config::default().with_simplify_fuel(1_000);
    assert_eq!(budget(&mut cx, goals[1], &small), small.simplify_budget);
}

#[test]
fn self_division_reuses_one_zero_test() {
    for width in [1, 3, 8, 32, 65, 128] {
        let mut g = Aig::new();
        let x: Vec<_> = (0..width).map(|_| g.input()).collect();
        let (q, r) = g
            .bounded_gates(g.len() + width - 1, |g| blast::udivrem(g, &x, &x))
            .expect("one shared zero test suffices");
        assert_eq!(q[0], aig::TRUE);
        assert_eq!(r, vec![aig::FALSE; width]);
        for set in [None, Some(0), Some(width - 1)] {
            let vals = g.eval_all(|i| Some(i as usize) == set);
            for (i, &bit) in q.iter().enumerate() {
                assert_eq!(Aig::value(&vals, bit), i == 0 || set.is_none());
            }
        }
    }
}

#[test]
fn shared_divisor_bits_select_one_or_the_unsigned_maximum() {
    let mut g = Aig::new();
    let x: Vec<_> = (0..5).map(|_| g.input()).collect();
    let high = g.input();
    let d = [aig::TRUE, high, high, high, high];
    let (q, r) = g
        .bounded_gates(g.len() + 4 * x.len() + 2, |g| blast::udivrem(g, &x, &d))
        .expect("one maximum test plus masked results");
    for value in 0..64u32 {
        let vals = g.eval_all(|i| value >> i & 1 != 0);
        let read = |bits: &[aig::L]| {
            bits.iter()
                .enumerate()
                .fold(0, |v, (i, &l)| v | (u32::from(Aig::value(&vals, l)) << i))
        };
        let a = value & 31;
        let b = if value < 32 { 1 } else { 31 };
        assert_eq!((read(&q), read(&r)), (a / b, a % b));
    }
}

#[test]
fn division_gate_budget_stops_all_four_word_operations() {
    let mut cx = Context::new();
    let w = Width::W128;
    let x = cx.symbol("x", w).unwrap();
    let y = cx.symbol("y", w).unwrap();
    let z = cx.symbol("z", w).unwrap();
    for op in [BinOp::UDiv, BinOp::URem, BinOp::SDiv, BinOp::SRem] {
        let quotient_or_remainder = cx.bin(op, x, y).unwrap();
        let predicate = cx.eq(quotient_or_remainder, z).unwrap();
        let mut inc = Incremental::new(16_384);
        assert!(
            matches!(
                inc.solve(&mut cx, &[predicate], Limits::conflicts(0))
                    .unwrap(),
                IncrementalAnswer::Unknown(Unknown::TooLarge { nodes: 16_384 })
            ),
            "{op:?} built {} nodes",
            inc.nodes()
        );
        assert_eq!(inc.nodes(), 16_384);
    }

    // At the exact size boundary a divider may reuse all gates that fit. A
    // refused construction must never cache a partial quotient or remainder.
    let mut g = aig::Aig::new();
    let a: Vec<_> = (0..4).map(|_| g.input()).collect();
    let b: Vec<_> = (0..4).map(|_| g.input()).collect();
    assert!(g.bounded_gates(32, |g| blast::udivrem(g, &a, &b)).is_none());
    let full = blast::udivrem(&mut g, &a, &b);
    assert_eq!(
        g.bounded_gates(g.len(), |g| blast::udivrem(g, &a, &b)),
        Some(full.clone())
    );
    for x in 0..16 {
        for y in 0..16 {
            let values = g.eval_all(|i| (if i < 4 { x } else { y }) >> (i % 4) & 1 != 0);
            let read = |bits: &[aig::L]| {
                bits.iter().enumerate().fold(0, |v, (i, &l)| {
                    v | (u32::from(aig::Aig::value(&values, l)) << i)
                })
            };
            let q = u32::checked_div(x, y).unwrap_or(15);
            let r = x.checked_rem(y).unwrap_or(x);
            assert_eq!((read(&full.0), read(&full.1)), (q, r));
        }
    }
}

#[test]
fn forked_declarations_repropagate_shared_assumptions() {
    let mut parent = Context::new();
    let x = parent.symbol("x", Width::W1).unwrap();
    let y = parent.symbol("y", Width::W16).unwrap();
    let square = parent.mul(y, y).unwrap();
    let target = parent.constant_u64(Width::W16, 0x5a90).unwrap();
    let different = parent.ne(square, target).unwrap();
    let no_x = parent.not(x).unwrap();
    let goal = parent.or(no_x, different).unwrap();
    let mut a = Assumptions::new();
    a.assume_true(&mut parent, x).unwrap();
    let mut child = parent.fork();
    parent
        .declare_known(x, crate::KnownBits::constant(&BitVec::zero(Width::W1)))
        .unwrap();
    child
        .declare_known(x, crate::KnownBits::constant(&BitVec::one(Width::W1)))
        .unwrap();
    a.refresh(&mut parent).unwrap();
    assert!(a.is_infeasible());

    assert_eq!(
        analyze_small_domain(&mut child, x, Some(&a), &SmallDomainConfig::default()).unwrap(),
        Some(SmallDomain::Constant(BitVec::one(Width::W1)))
    );
    let Outcome::Refuted(model) =
        valid_under(&mut child, goal, Some(&a), &Config::default()).unwrap()
    else {
        panic!("x=1, y=0x1234 refutes the claim in the child");
    };
    let values = child.eval(&[x, goal], &model[..]).unwrap();
    assert!(values[0].is_ones() && values[1].is_zero());
}

#[test]
fn small_domain_uses_current_declarations_for_feasibility() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W1).unwrap();
    cx.declare_known(x, crate::KnownBits::constant(&BitVec::zero(Width::W1)))
        .unwrap();
    let mut a = Assumptions::new();
    a.assume_true(&mut cx, x).unwrap();
    assert!(a.is_infeasible());
    cx.declare_known(x, crate::KnownBits::unknown(Width::W1))
        .unwrap();
    assert_eq!(
        analyze_small_domain(&mut cx, x, Some(&a), &SmallDomainConfig::default()).unwrap(),
        Some(SmallDomain::Constant(BitVec::one(Width::W1)))
    );
    let samples = crate::sample::collect(&mut cx, &[x], Some(&a), &Default::default()).unwrap();
    assert_eq!(
        samples.values(&mut cx, x, 1).unwrap(),
        [BitVec::one(Width::W1)]
    );
}

#[test]
fn respell_rejects_foreign_assumptions() {
    let mut source = Context::new();
    let p = source
        .parse("x:8 == 3", &ParseOptions::width(Width::W8))
        .unwrap();
    let mut a = Assumptions::new();
    a.assume_true(&mut source, p).unwrap();
    let mut target = Context::new();
    let y = target.symbol("y", Width::W8).unwrap();
    assert!(matches!(
        respell(&mut target, y, &a, &Config::default()),
        Err(Error::ForeignExpr)
    ));
}

#[test]
fn preparation_stats_include_propagation_and_zero_work_preserves_them() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap();
    let zero = cx.zero(Width::W8).unwrap();
    let p = cx.eq(x, zero).unwrap();
    let cfg = Config::default()
        .with_samples(0)
        .with_simplify(false)
        .with_certificate(true);
    let mut question = Question::valid(&mut cx, p, &cfg).unwrap();
    let before = question.stats();
    assert!(before.propagations > 0);
    assert!(question.outcome().is_none());
    let Outcome::Unknown(Unknown::Budget {
        conflicts,
        propagations,
    }) = question
        .solve(
            &mut cx,
            Limits {
                conflicts: 0,
                propagations: 0,
            },
        )
        .unwrap()
    else {
        panic!("an open question must stay paused");
    };
    assert_eq!(
        (conflicts, propagations),
        (before.conflicts, before.propagations)
    );
    assert_eq!(question.stats(), before);
    let Outcome::Refuted(model) = question.solve(&mut cx, Limits::conflicts(100)).unwrap() else {
        panic!("the query must resume normally after a zero-work call");
    };
    assert!(cx.eval(&[p], &model[..]).unwrap()[0].is_zero());
}

#[test]
fn majority_encoding_is_exact_for_all_input_and_output_polarities() {
    for signs in 0..8 {
        for invert in 0..2 {
            let mut graph = Aig::new();
            let inputs: Vec<_> = (0..3).map(|_| graph.input()).collect();
            let root = graph.maj(
                inputs[0] ^ (signs & 1),
                inputs[1] ^ (signs >> 1 & 1),
                inputs[2] ^ (signs >> 2 & 1),
            ) ^ invert;
            for assignment in 0..8 {
                let values = graph.eval_all(|i| assignment >> i & 1 == 1);
                let want = Aig::value(&values, root);
                let mut solver = Solver::new();
                solver.log_proof();
                let mut cnf = aig::Cnf::encode(&graph, &[root], &mut solver, true);
                assert_eq!(solver.num_vars(), 4);
                assert_eq!(cnf.emitted(), 6);
                cnf.assert(root, &mut solver);
                for (i, &input) in inputs.iter().enumerate() {
                    cnf.assert(input ^ u32::from(assignment >> i & 1 == 0), &mut solver);
                }
                match solver.solve(100) {
                    Answer::Sat(model) => {
                        assert!(want);
                        assert!(cnf.value(root, &model));
                    }
                    Answer::Unsat => {
                        assert!(!want);
                        drup::check(&cnf.clauses, &solver.take_proof().unwrap()).unwrap();
                    }
                    Answer::Unknown => panic!("tiny majority circuit exceeded budget"),
                }
            }
        }
    }
}

#[test]
fn majority_recognition_preserves_observed_inner_gates_and_rejects_near_misses() {
    for share in [false, true] {
        for near_miss in [false, true] {
            let mut graph = Aig::new();
            let inputs: Vec<_> = (0..4).map(|_| graph.input()).collect();
            let (a, b, c, d) = (inputs[0], inputs[1], inputs[2], inputs[3]);
            let ab = graph.and(a, b);
            let ac = graph.and(a, c);
            let bc = graph.and(b, if near_miss { d } else { c });
            let sum = graph.or(ab, ac);
            let root = graph.or(sum, bc);
            let mut roots = inputs.clone();
            roots.push(root);
            if share {
                roots.push(ab);
            }
            for assignment in 0..16 {
                let values = graph.eval_all(|i| assignment >> i & 1 == 1);
                let want = Aig::value(&values, root);
                let mut solver = Solver::new();
                solver.log_proof();
                let mut cnf = aig::Cnf::encode(&graph, &roots, &mut solver, true);
                cnf.assert(root, &mut solver);
                for (i, &input) in inputs.iter().enumerate() {
                    cnf.assert(input ^ u32::from(assignment >> i & 1 == 0), &mut solver);
                }
                match solver.solve(100) {
                    Answer::Sat(model) => {
                        assert!(want);
                        if share {
                            assert_eq!(cnf.value(ab, &model), Aig::value(&values, ab));
                        }
                    }
                    Answer::Unsat => {
                        assert!(!want);
                        drup::check(&cnf.clauses, &solver.take_proof().unwrap()).unwrap();
                    }
                    Answer::Unknown => panic!("tiny circuit exceeded budget"),
                }
            }
        }
    }
}

#[test]
fn declarations_hold_in_sampled_sat_and_certified_proofs() {
    for bits in [1, 8, 65, 128, 512] {
        let w = Width::new(bits).unwrap();
        let mut cx = Context::new();
        let x = cx.symbol("x", w).unwrap();
        let zero = cx.zero(w).unwrap();
        let one = cx.one(w).unwrap();
        for value in [BitVec::zero(w), BitVec::one(w)] {
            let known = crate::KnownBits::constant(&value);
            cx.declare_known(x, known).unwrap();
            let constant = cx.constant(&value).unwrap();
            for certificate in [false, true] {
                for simplify in [false, true] {
                    for samples in [0, 256] {
                        let cfg = Config::default()
                            .with_certificate(certificate)
                            .with_simplify(simplify)
                            .with_samples(samples);
                        match equal(&mut cx, x, constant, &cfg).unwrap() {
                            Outcome::Proved(Some(cert)) => cert.check().unwrap(),
                            Outcome::Proved(None) => assert!(!certificate),
                            other => panic!("declaration at {bits} bits: {other:?}"),
                        }
                        let different = if value.is_zero() { one } else { zero };
                        let Outcome::Refuted(model) = equal(&mut cx, x, different, &cfg).unwrap()
                        else {
                            panic!("different declared value must be refuted");
                        };
                        assert_eq!(
                            model
                                .iter()
                                .find(|(k, _)| *k == SymbolKey::from("x"))
                                .unwrap()
                                .1,
                            value
                        );
                    }
                }
            }
        }
        if bits == 1 {
            continue;
        }
        // Keep unknown bits free while fixing a one and a zero across the entire width.
        let mut limbs = [0u64; 8];
        limbs[(bits as usize - 1) / 64] = 1 << ((bits - 1) % 64);
        let known_zero = BitVec::wrapping_from_limbs(w, &limbs);
        let known_one = BitVec::one(w);
        let known = crate::KnownBits::new(known_zero, known_one).unwrap();
        cx.declare_known(x, known).unwrap();
        let mask = BitVec::apply_bin(BinOp::Or, &known_zero, &known_one).unwrap();
        let mask = cx.constant(&mask).unwrap();
        let fixed = cx.and(x, mask).unwrap();
        for samples in [0, 256] {
            let cfg = Config::default()
                .with_certificate(true)
                .with_samples(samples);
            let Outcome::Proved(Some(cert)) = equal(&mut cx, fixed, one, &cfg).unwrap() else {
                panic!("fixed bits must be proved");
            };
            cert.check().unwrap();
            let Outcome::Refuted(model) = equal(&mut cx, x, one, &cfg).unwrap() else {
                panic!("unknown bits must remain free");
            };
            let value = model
                .iter()
                .find(|(k, _)| *k == SymbolKey::from("x"))
                .unwrap()
                .1;
            assert!(known.contains(&value));
            assert_ne!(value, known_one);
        }
    }
}

/// Random 3-SAT near the threshold, against brute force; models satisfy every clause, and
/// every unsatisfiability proof checks.
#[test]
fn the_solver_agrees_with_brute_force_and_its_proofs_check() {
    let mut rng = Rng(0x5a7);
    let (mut sat, mut unsat) = (0, 0);
    for _ in 0..400 {
        let n = 3 + rng.below(10) as u32;
        let m = (n as f64 * 4.3) as usize;
        let clauses: Vec<Vec<Lit>> = (0..m)
            .map(|_| {
                (0..3)
                    .map(|_| Lit::new(rng.below(u64::from(n)) as u32, rng.chance(1, 2)))
                    .collect()
            })
            .collect();
        let brute = (0..1u32 << n).any(|a| {
            clauses
                .iter()
                .all(|c| c.iter().any(|l| ((a >> l.var()) & 1 == 1) != l.is_neg()))
        });
        let mut s = Solver::new();
        s.log_proof();
        for _ in 0..n {
            s.new_var();
        }
        for c in &clauses {
            s.add_clause(c);
        }
        match s.solve(1_000_000) {
            Answer::Sat(model) => {
                assert!(brute);
                for c in &clauses {
                    assert!(c.iter().any(|l| model[l.var() as usize] != l.is_neg()));
                }
                sat += 1;
            }
            Answer::Unsat => {
                assert!(!brute);
                let proof = s.take_proof().unwrap();
                drup::check(&clauses, &proof).unwrap();
                unsat += 1;
            }
            Answer::Unknown => panic!("no answer"),
        }
    }
    assert!(sat > 50 && unsat > 50, "{sat} {unsat}");
}

/// Pigeonhole (n + 1 pigeons, n holes): unsatisfiable, with a checked proof; and a doctored
/// proof is refused.
#[test]
fn pigeonhole_proofs_check_and_forgeries_do_not() {
    for n in 2..=5u32 {
        let var = |p: u32, h: u32| p * n + h;
        let mut clauses: Vec<Vec<Lit>> = Vec::new();
        for p in 0..=n {
            clauses.push((0..n).map(|h| Lit::pos(var(p, h))).collect());
        }
        for h in 0..n {
            for p in 0..=n {
                for q in p + 1..=n {
                    clauses.push(vec![Lit::neg(var(p, h)), Lit::neg(var(q, h))]);
                }
            }
        }
        let mut s = Solver::new();
        s.log_proof();
        for c in &clauses {
            s.add_clause(c);
        }
        assert_eq!(s.solve(10_000_000), Answer::Unsat);
        let proof = s.take_proof().unwrap();
        drup::check(&clauses, &proof).unwrap();
        // Without the clauses of one hole, the proof falls apart.
        let weaker: Vec<Vec<Lit>> = clauses
            .iter()
            .filter(|c| c.len() != 2 || c[0].var() % n != 0)
            .cloned()
            .collect();
        assert!(drup::check(&weaker, &proof).is_err());
        // An empty proof proves nothing.
        assert!(drup::check(&clauses, &[]).is_err());
        assert!(drup::check(&clauses, &[Step::Add(Vec::new())]).is_err() || n < 2);
    }
}

/// A random expression over every bit-vector operator.
fn any_expr(g: &mut Gen, cx: &mut Context, w: u16, depth: u32) -> Expr {
    let width = Width::new(w).unwrap();
    if depth == 0 || g.rng.chance(1, 4) {
        return match g.rng.below(3) {
            0 => {
                let v = g.constant(w);
                cx.constant(&v).unwrap()
            }
            1 => cx.symbol("y", width).unwrap(),
            _ => cx.symbol("x", width).unwrap(),
        };
    }
    let d = depth - 1;
    match g.rng.below(6) {
        0 => {
            let a = any_expr(g, cx, w, d);
            let mut op = UnOp::ALL[g.rng.below(UnOp::ALL.len() as u64) as usize];
            if op == UnOp::Bswap && !w.is_multiple_of(8) {
                op = UnOp::Not;
            }
            cx.un(op, a).unwrap()
        }
        1 => {
            let (a, b) = (any_expr(g, cx, w, d), any_expr(g, cx, w, d));
            let op = CmpOpExt::ALL[g.rng.below(10) as usize];
            let c = cx.cmp(op, a, b).unwrap();
            let t = any_expr(g, cx, w, d);
            let e = any_expr(g, cx, w, d);
            cx.select(c, t, e).unwrap()
        }
        2 if w > 1 => {
            let a = any_expr(g, cx, w, d);
            let lo = g.rng.below(u64::from(w)) as u16;
            let len = 1 + g.rng.below(u64::from(w - lo)) as u16;
            let x = cx.extract(a, lo, Width::new(len).unwrap()).unwrap();
            if g.rng.chance(1, 2) {
                cx.zext(x, width).unwrap()
            } else {
                cx.sext(x, width).unwrap()
            }
        }
        _ => {
            let (a, b) = (any_expr(g, cx, w, d), any_expr(g, cx, w, d));
            let op = BinOp::ALL[g.rng.below(BinOp::ALL.len() as u64) as usize];
            cx.bin(op, a, b).unwrap()
        }
    }
}

/// The circuit of every operator computes what bitwright's evaluator does, at random inputs
/// and widths (odd ones and wide ones included).
#[test]
fn blasting_agrees_with_evaluation() {
    let mut g = crate::engine::tests::generator(0xb1a5);
    let mut rng = Rng(9);
    for i in 0..600 {
        let w = [1u16, 2, 3, 5, 7, 8, 13, 16, 24, 32, 64, 65][i % 12];
        let mut cx = Context::new();
        let e = any_expr(&mut g, &mut cx, w, 3);
        let ei = cx.id(e).unwrap();
        let mut b = Blaster::new(&mut cx, usize::MAX);
        let bits = b.blast(ei).unwrap();
        let symbols = b.symbols.clone();
        let aig = core::mem::take(&mut b.g);
        drop(b);
        for _ in 0..8 {
            // Random values of the symbols; the circuit's inputs follow creation order.
            let vals: Vec<BitVec> = symbols
                .iter()
                .map(|(s, _)| {
                    let limbs: Vec<u64> = (0..2).map(|_| rng.next()).collect();
                    BitVec::wrapping_from_limbs(cx.width_of(*s), &limbs)
                })
                .collect();
            let mut input_bits: Vec<bool> = Vec::new();
            for (k, (_, bs)) in symbols.iter().enumerate() {
                for j in 0..bs.len() {
                    input_bits.push(vals[k].bit(j as u16) == Some(true));
                }
            }
            let av = aig.eval_all(|k| input_bits[k as usize]);
            let got: Vec<bool> = bits.iter().map(|&l| Aig::value(&av, l)).collect();
            let keys: Vec<SymbolKey> = symbols
                .iter()
                .map(|(s, _)| {
                    let h = cx.handle(*s);
                    let id = cx.symbol_id(h).unwrap().unwrap();
                    cx.symbol_key(id).unwrap().clone()
                })
                .collect();
            let env = crate::FnEnv(|key: &SymbolKey, _| {
                keys.iter()
                    .zip(&vals)
                    .find_map(|(k, v)| (k == key).then_some(*v))
            });
            let want = cx.eval(&[e], &env).unwrap()[0];
            let want: Vec<bool> = (0..w).map(|k| want.bit(k) == Some(true)).collect();
            assert_eq!(got, want, "W={w}: {}", cx.display(e));
        }
    }
}

/// Identities are proved (with certificates that check), non-identities refuted with a
/// counterexample that evaluates false, and assumptions are used. And without a certificate,
/// the engine settles what bit-level SAT finds hard: a 64-bit MBA product identity.
#[test]
fn proofs_and_refutations() {
    let cfg = Config::default().with_certificate(true);
    for (w, a, b) in [
        (32u16, "(x ^ y) + 2 * (x & y)", "x + y"),
        (8, "(x & y) * (x | y) + (x & ~y) * (~x & y)", "x * y"),
        (8, "udiv(x, y) * y + urem(x, y)", "x"),
        (8, "sdiv(x, y) * y + srem(x, y)", "x"),
        (13, "rotl(rotl(x, y), 13 - urem(y, 13))", "x"),
        (64, "(x << 3) >>u 3", "x & 0x1fffffffffffffff"),
        (32, "popcnt(x) + popcnt(~x)", "32"),
    ] {
        // A context per case: a symbol has one width in a context.
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(w).unwrap());
        let (ea, eb) = (cx.parse(a, &o).unwrap(), cx.parse(b, &o).unwrap());
        match equal(&mut cx, ea, eb, &cfg).unwrap() {
            Outcome::Proved(Some(c)) => c.check().unwrap(),
            other => panic!("{a} == {b} at {w}: {other:?}"),
        }
    }
    for (w, a, b) in [
        (32u16, "x + y", "x | y"),
        (8, "x * x", "x"),
        (16, "x >>s 3", "x >>u 3"),
    ] {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(w).unwrap());
        let (ea, eb) = (cx.parse(a, &o).unwrap(), cx.parse(b, &o).unwrap());
        let Outcome::Refuted(ce) = equal(&mut cx, ea, eb, &cfg).unwrap() else {
            panic!("{a} == {b} not refuted");
        };
        let env =
            crate::FnEnv(|k: &SymbolKey, _| ce.iter().find(|(kk, _)| kk == k).map(|(_, v)| *v));
        let (va, vb) = (cx.eval(&[ea], &env).unwrap(), cx.eval(&[eb], &env).unwrap());
        assert_ne!(va, vb);
    }
    // Under assumptions: x & 0xf0 is 0 where x <u 16.
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W32);
    let p = cx.parse("(x & 0xf0) == 0", &o).unwrap();
    assert!(matches!(
        valid(&mut cx, p, &cfg).unwrap(),
        Outcome::Refuted(_)
    ));
    let mut a = Assumptions::new();
    let c = cx.parse("x <u 16", &o).unwrap();
    a.assume_true(&mut cx, c).unwrap();
    assert!(matches!(
        valid_under(&mut cx, p, Some(&a), &cfg).unwrap(),
        Outcome::Proved(_)
    ));
    let o64 = ParseOptions::width(Width::W64);
    let mut c64 = Context::new();
    let cx64 = &mut c64;
    let (ea, eb) = (
        cx64.parse("(x & y) * (x | y) + (x & ~y) * (~x & y)", &o64)
            .unwrap(),
        cx64.parse("x * y", &o64).unwrap(),
    );
    let fast = Config::default();
    #[cfg(feature = "mba")]
    assert!(matches!(
        equal(cx64, ea, eb, &fast).unwrap(),
        Outcome::Proved(None)
    ));
    let _ = (ea, eb, &fast);
    // Satisfying a predicate.
    let q = cx.parse("x * 3 == 7", &o).unwrap();
    let m = satisfy(&mut cx, q, &cfg).unwrap().unwrap().unwrap();
    let env = crate::FnEnv(|k: &SymbolKey, _| m.iter().find(|(kk, _)| kk == k).map(|(_, v)| *v));
    assert_eq!(cx.eval(&[q], &env).unwrap()[0], BitVec::from_bool(true));
}

/// A counterexample gives every symbol of the question a value, once, the ones the question
/// as simplified no longer reads included, and is checked against all of them. (Each of those
/// was a search of a list per symbol: a question of 64 000 symbols that simplification had
/// already decided took 12 s to answer.)
#[test]
fn a_counterexample_lists_every_symbol_once() {
    let mut cx = Context::new();
    let w = Width::W8;
    let n = 4000;
    let mut e = cx.symbol("s0", w).unwrap();
    for i in 1..n {
        let s = cx.symbol(format!("s{i}").as_str(), w).unwrap();
        e = cx.bin(BinOp::Add, e, s).unwrap();
    }
    let one = cx.one(w).unwrap();
    let other = cx.bin(BinOp::Add, e, one).unwrap();
    for simplify in [true, false] {
        let cfg = Config {
            simplify,
            ..Config::default()
        };
        let Outcome::Refuted(model) = equal(&mut cx, e, other, &cfg).unwrap() else {
            panic!("not refuted (simplify: {simplify})");
        };
        let mut keys: Vec<&SymbolKey> = model.iter().map(|m| &m.0).collect();
        keys.sort();
        keys.dedup();
        assert_eq!((model.len(), keys.len()), (n, n), "simplify: {simplify}");
    }
}

/// Evaluates `e`'s circuit on 64 assignments of `syms` at once (bit `j` of each symbol's word
/// `k` is its bit `k` in assignment `j`) and compares every lane with bitwright's evaluator.
fn check_lanes(cx: &mut Context, e: Expr, syms: &[(Expr, Vec<BitVec>)]) {
    let ei = cx.id(e).unwrap();
    let mut b = Blaster::new(cx, usize::MAX);
    let bits = b.blast(ei).unwrap();
    let symbols = b.symbols.clone();
    let aig = core::mem::take(&mut b.g);
    drop(b);
    let lanes = syms[0].1.len();
    assert!(lanes <= 64);
    // The circuit's inputs, in creation order: each blasted symbol's bits.
    let mut words: Vec<u64> = Vec::new();
    for (s, sb) in &symbols {
        let (_, vals) = syms
            .iter()
            .find(|(x, _)| cx.id(*x).unwrap() == *s)
            .expect("a known symbol");
        for k in 0..sb.len() {
            let mut w = 0u64;
            for (j, v) in vals.iter().enumerate() {
                if v.bit(k as u16) == Some(true) {
                    w |= 1 << j;
                }
            }
            words.push(w);
        }
    }
    let vals = aig.eval_words(|k| words[k as usize]);
    let out: Vec<u64> = bits.iter().map(|&l| Aig::word(&vals, l)).collect();
    let keys: Vec<SymbolKey> = syms
        .iter()
        .map(|(x, _)| {
            let id = cx.symbol_id(*x).unwrap().unwrap();
            cx.symbol_key(id).unwrap().clone()
        })
        .collect();
    for j in 0..lanes {
        let env = crate::FnEnv(|key: &SymbolKey, _| {
            keys.iter().position(|k| k == key).map(|i| syms[i].1[j])
        });
        let want = cx.eval(&[e], &env).unwrap()[0];
        let got: Vec<bool> = out.iter().map(|w| (w >> j) & 1 == 1).collect();
        let wantb: Vec<bool> = (0..want.width().bits())
            .map(|k| want.bit(k) == Some(true))
            .collect();
        if got != wantb {
            let args: Vec<String> = syms.iter().map(|(_, v)| format!("{}", v[j])).collect();
            panic!(
                "{} at {args:?}: circuit {got:?}, evaluator {want}",
                cx.display(e)
            );
        }
    }
}

/// Every floating-point operation's circuit against the evaluator: every operand combination
/// in tiny formats, in every mode.
#[test]
fn float_circuits_agree_exhaustively_in_tiny_formats() {
    float_circuits_agree(&[(2, 3), (3, 3)]);
}

/// [`float_circuits_agree_exhaustively_in_tiny_formats`] in the two larger tiny formats (a
/// binary operation's cases grow as the square of the format's width).
#[test]
#[ignore = "heavy: run with --release -- --ignored"]
fn float_circuits_agree_exhaustively_in_larger_tiny_formats() {
    float_circuits_agree(&[(2, 4), (3, 4)]);
}

fn float_circuits_agree(formats: &[(u32, u32)]) {
    use crate::fp::{FpFormat, FpOp, RoundingMode};
    for &(eb, sb) in formats {
        let f = FpFormat::new(eb, sb).unwrap();
        let w = f.width();
        let n = 1u64 << w.bits();
        let mut ops: Vec<(FpOp, usize)> = vec![
            (FpOp::Rem, 2),
            (FpOp::Min, 2),
            (FpOp::Max, 2),
            (FpOp::Eq, 2),
            (FpOp::Lt, 2),
            (FpOp::Le, 2),
        ];
        for rm in RoundingMode::ALL {
            ops.extend([
                (FpOp::Add(rm), 2),
                (FpOp::Mul(rm), 2),
                (FpOp::Div(rm), 2),
                (FpOp::Sqrt(rm), 1),
                (FpOp::RoundToIntegral(rm), 1),
                (FpOp::Fma(rm), 3),
                (
                    FpOp::Convert {
                        to: FpFormat::new(3, 5).unwrap(),
                        rm,
                    },
                    1,
                ),
                (
                    FpOp::Convert {
                        to: FpFormat::new(2, 3).unwrap(),
                        rm,
                    },
                    1,
                ),
                (FpOp::ToSInt(rm, Width::new(4).unwrap()), 1),
                (FpOp::ToUInt(rm, Width::new(3).unwrap()), 1),
            ]);
        }
        for (op, arity) in ops {
            if arity == 3 && w.bits() > 6 {
                continue;
            }
            let mut cx = Context::new();
            let names = ["a", "b", "c"];
            let xs: Vec<Expr> = names[..arity]
                .iter()
                .map(|s| cx.symbol(*s, w).unwrap())
                .collect();
            let e = cx.fp(op, f, &xs).unwrap();
            let total = n.pow(arity as u32);
            let mut start = 0;
            while start < total {
                let lanes = (total - start).min(64);
                let syms: Vec<(Expr, Vec<BitVec>)> = (0..arity)
                    .map(|k| {
                        let vals = (start..start + lanes)
                            .map(|c| BitVec::wrapping_from_u64(w, (c / n.pow(k as u32)) % n))
                            .collect();
                        (xs[k], vals)
                    })
                    .collect();
                check_lanes(&mut cx, e, &syms);
                start += lanes;
            }
        }
        // From integers of a few widths.
        for iw in [3u16, 5, 8] {
            for rm in RoundingMode::ALL {
                for signed in [true, false] {
                    let mut cx = Context::new();
                    let x = cx.symbol("i", Width::new(iw).unwrap()).unwrap();
                    let op = if signed {
                        FpOp::FromSInt(rm)
                    } else {
                        FpOp::FromUInt(rm)
                    };
                    let e = cx.fp(op, f, &[x]).unwrap();
                    let total = 1u64 << iw;
                    let mut start = 0;
                    while start < total {
                        let lanes = (total - start).min(64);
                        let vals = (start..start + lanes)
                            .map(|c| BitVec::wrapping_from_u64(Width::new(iw).unwrap(), c))
                            .collect();
                        check_lanes(&mut cx, e, &[(x, vals)]);
                        start += lanes;
                    }
                }
            }
        }
    }
}

/// What reads the float `x` of format `f` in every way a result can be read without its
/// encoding: the operations, then the other nodes, `y` being another operand.
fn float_readers(
    cx: &mut Context,
    f: crate::fp::FpFormat,
    rm: crate::fp::RoundingMode,
    x: Expr,
    y: Expr,
) -> Vec<Expr> {
    use crate::fp::{FpCmpOp, FpFormat, FpOp, FpTest};
    let mut out = Vec::new();
    let small = FpFormat::new(3, 5).unwrap();
    for op in [
        FpOp::Sqrt(rm),
        FpOp::RoundToIntegral(rm),
        FpOp::Convert { to: small, rm },
        FpOp::ToSInt(rm, Width::new(4).unwrap()),
        FpOp::ToUInt(rm, Width::new(3).unwrap()),
    ] {
        out.push(cx.fp(op, f, &[x]).unwrap());
    }
    let binary = [
        FpOp::Add(rm),
        FpOp::Mul(rm),
        FpOp::Div(rm),
        FpOp::Rem,
        FpOp::Min,
        FpOp::Max,
        FpOp::Eq,
        FpOp::Lt,
        FpOp::Le,
    ];
    for op in binary {
        out.push(cx.fp(op, f, &[x, y]).unwrap());
        out.push(cx.fp(op, f, &[y, x]).unwrap());
    }
    out.push(cx.fp(FpOp::Fma(rm), f, &[x, y, x]).unwrap());
    let (minus, size) = (cx.fp_neg(f, x).unwrap(), cx.fp_abs(f, x).unwrap());
    let less = cx.fp_cmp(f, FpCmpOp::Lt, y, y).unwrap();
    let nan = cx.fp_test(f, FpTest::Nan, y).unwrap();
    let pick = cx.bin(BinOp::Or, less, nan).unwrap();
    let either = cx.select(pick, minus, y).unwrap();
    let both = cx.select(pick, x, size).unwrap();
    let word = cx.select(pick, x, y).unwrap();
    let one = f.from_uint(rm, &BitVec::one(Width::W1));
    for value in [f.nan(), f.inf(true), f.zero(true), f.zero(false), one] {
        let value = cx.constant(&value).unwrap();
        for z in [x, minus, word] {
            out.push(cx.cmp(CmpOpExt::Eq, z, value).unwrap());
            out.push(cx.cmp(CmpOpExt::Ult, z, value).unwrap());
            out.push(cx.cmp(CmpOpExt::Ule, value, z).unwrap());
        }
        out.push(cx.fp_cmp(f, FpCmpOp::Le, value, x).unwrap());
    }
    for z in [x, minus, size, either, both, word] {
        out.push(cx.cmp(CmpOpExt::Eq, z, y).unwrap());
        out.push(cx.cmp(CmpOpExt::Ne, y, z).unwrap());
        out.push(cx.fp(FpOp::Add(rm), f, &[z, x]).unwrap());
        out.push(cx.fp_cmp(f, FpCmpOp::Lt, z, y).unwrap());
        for test in [
            FpTest::Nan,
            FpTest::Infinite,
            FpTest::Zero,
            FpTest::Subnormal,
            FpTest::Normal,
            FpTest::Negative,
            FpTest::Positive,
        ] {
            out.push(cx.fp_test(f, test, z).unwrap());
        }
    }
    out
}

/// Results read by another operation, or by what tests, compares, negates and selects floats,
/// which are not encoded on the way: every operand combination in tiny formats, so that the
/// result between is a zero, a subnormal, an infinity and a NaN too.
#[test]
fn chained_float_circuits_agree() {
    use crate::fp::{FpFormat, FpOp, RoundingMode};
    for (eb, sb, modes) in [(2, 2, 5), (2, 3, 2), (3, 2, 1)] {
        let f = FpFormat::new(eb, sb).unwrap();
        let w = f.width();
        let n = 1u64 << w.bits();
        for rm in RoundingMode::ALL.into_iter().take(modes) {
            let firsts = [
                FpOp::Add(rm),
                FpOp::Mul(rm),
                FpOp::Div(rm),
                FpOp::Rem,
                FpOp::Min,
                FpOp::FromSInt(rm),
            ];
            for first in firsts {
                let mut cx = Context::new();
                let [a, b] = ["a", "b"].map(|s| cx.symbol(s, w).unwrap());
                let x = cx.fp(first, f, &[a, b][..first.arity()]).unwrap();
                for e in float_readers(&mut cx, f, rm, x, b) {
                    for start in (0..n * n).step_by(64) {
                        let lanes = start..(start + 64).min(n * n);
                        let vals = |by: u64| -> Vec<BitVec> {
                            (lanes.clone())
                                .map(|c| BitVec::wrapping_from_u64(w, c / by % n))
                                .collect()
                        };
                        check_lanes(&mut cx, e, &[(a, vals(1)), (b, vals(n))]);
                    }
                }
            }
        }
    }
}

/// A circuit that is kept makes the encoding of a result when a later question reads its bits,
/// and forgets the results of a discarded part of the arena.
#[test]
fn a_kept_circuit_reads_floats_either_way() {
    use crate::fp::{FpCmpOp, FpFormat, FpOp, RoundingMode};
    let f = FpFormat::F16;
    let rm = RoundingMode::Rne;
    let mut cx = Context::new();
    let mut kept = Incremental::new(1 << 20);
    let limits = Limits::conflicts(100_000);
    let [a, b] = ["a", "b"].map(|s| cx.symbol(s, Width::W16).unwrap());
    let one = cx
        .constant(&f.from_uint(rm, &BitVec::one(Width::W8)))
        .unwrap();
    let two = cx
        .constant(&f.from_uint(rm, &BitVec::from_u64(Width::W8, 2).unwrap()))
        .unwrap();
    let sum = cx.fp(FpOp::Add(rm), f, &[a, b]).unwrap();
    let ones = [a, b].map(|x| cx.cmp(CmpOpExt::Eq, x, one).unwrap());
    let as_float = cx.fp_cmp(f, FpCmpOp::Lt, sum, two).unwrap();
    // (An exponent field of 16, and nothing else.)
    let field = cx.extract(sum, 10, Width::new(5).unwrap()).unwrap();
    let sixteen = cx
        .constant(&BitVec::from_u64(Width::new(5).unwrap(), 16).unwrap())
        .unwrap();
    let as_bits = cx.cmp(CmpOpExt::Ne, field, sixteen).unwrap();
    let mut ask = |cx: &mut Context, last: Expr| {
        let answer = kept.solve(cx, &[ones[0], ones[1], last], limits).unwrap();
        assert!(matches!(answer, IncrementalAnswer::Unsat(_)), "{answer:?}");
    };
    ask(&mut cx, as_float);
    ask(&mut cx, as_bits);
    for k in [3, 5] {
        let at = cx.checkpoint();
        let times = |cx: &mut Context, by: u64| {
            let factor = BitVec::from_u64(Width::W8, by).unwrap();
            cx.constant(&f.from_uint(rm, &factor)).unwrap()
        };
        // (In another order the second time, so that no node is what it was.)
        let (factor, twice) = if k == 3 {
            let factor = times(&mut cx, k);
            (factor, times(&mut cx, 2 * k))
        } else {
            let twice = times(&mut cx, 2 * k);
            (times(&mut cx, k), twice)
        };
        let product = cx.fp(FpOp::Mul(rm), f, &[sum, factor]).unwrap();
        let wrong = cx.cmp(CmpOpExt::Ne, product, twice).unwrap();
        let answer = kept
            .solve(&mut cx, &[ones[0], ones[1], wrong], limits)
            .unwrap();
        assert!(matches!(answer, IncrementalAnswer::Unsat(_)), "{answer:?}");
        kept.forget_since(at);
        cx.rollback(at).unwrap();
    }
}

/// Two formats may have one width. A result read in the other format is read by its bits, and
/// a choice between results of the two is a float of neither.
#[test]
fn a_float_read_in_another_format_is_read_by_its_bits() {
    use crate::fp::{FpFormat, FpOp, RoundingMode};
    let rm = RoundingMode::Rne;
    let w = Width::W8;
    let formats = [(5, 3), (4, 4)].map(|(eb, sb)| FpFormat::new(eb, sb).unwrap());
    for (f, g) in [(formats[0], formats[1]), (formats[1], formats[0])] {
        let mut cx = Context::new();
        let [a, b] = ["a", "b"].map(|s| cx.symbol(s, w).unwrap());
        let [x, y] = [f, g].map(|f| cx.fp(FpOp::Mul(rm), f, &[a, b]).unwrap());
        let less = cx.cmp(CmpOpExt::Ult, a, b).unwrap();
        let pick = cx.select(less, x, y).unwrap();
        let mut out = vec![
            cx.fp(FpOp::Add(rm), g, &[x, y]).unwrap(),
            cx.fp(FpOp::Sqrt(rm), g, &[pick]).unwrap(),
            cx.cmp(CmpOpExt::Eq, x, y).unwrap(),
        ];
        for f in [f, g] {
            let nan = cx.constant(&f.nan()).unwrap();
            out.push(cx.cmp(CmpOpExt::Eq, pick, nan).unwrap());
            out.push(cx.cmp(CmpOpExt::Eq, pick, x).unwrap());
            out.push(cx.cmp(CmpOpExt::Eq, pick, y).unwrap());
        }
        for e in out {
            for start in (0..1u64 << 16).step_by(64) {
                let vals = |shift: u32| -> Vec<BitVec> {
                    (start..start + 64)
                        .map(|c| BitVec::wrapping_from_u64(w, c >> shift))
                        .collect()
                };
                check_lanes(&mut cx, e, &[(a, vals(0)), (b, vals(8))]);
            }
        }
    }
}

/// A kept circuit starts again for another arena, whose nodes have the numbers of the first
/// one's; and it holds nothing of what is declared of a symbol, which may be withdrawn.
#[test]
fn a_kept_circuit_keeps_no_float_too_long() {
    use crate::fp::{FpCmpOp, FpFormat, FpOp, FpTest, RoundingMode};
    let (f, rm) = (FpFormat::F16, RoundingMode::Rne);
    let limits = Limits::conflicts(100_000);
    let mut kept = Incremental::new(1 << 20);
    let three = f.from_uint(rm, &BitVec::from_u64(Width::W8, 3).unwrap());
    for (op, result) in [(FpOp::Add(rm), 6u64), (FpOp::Mul(rm), 9)] {
        let mut cx = Context::new();
        let [a, b] = ["a", "b"].map(|s| cx.symbol(s, Width::W16).unwrap());
        let x = cx.fp(op, f, &[a, b]).unwrap();
        let three = cx.constant(&three).unwrap();
        let want = f.from_uint(rm, &BitVec::from_u64(Width::W8, result).unwrap());
        let want = cx.constant(&want).unwrap();
        let given = [a, b].map(|s| cx.cmp(CmpOpExt::Eq, s, three).unwrap());
        let right = cx.fp_cmp(f, FpCmpOp::Eq, x, want).unwrap();
        let answer = kept.solve(&mut cx, &[given[0], given[1], right], limits);
        assert!(matches!(answer, Ok(IncrementalAnswer::Sat(_))), "{op:?}");
        let wrong = cx.not(right).unwrap();
        let answer = kept.solve(&mut cx, &[given[0], given[1], wrong], limits);
        assert!(matches!(answer, Ok(IncrementalAnswer::Unsat(_))), "{op:?}");
    }
    let mut cx = Context::new();
    let mut kept = Incremental::new(1 << 20);
    let a = cx.symbol("a", Width::W16).unwrap();
    let root = cx.fp(FpOp::Sqrt(rm), f, &[a]).unwrap();
    let nan = cx.fp_test(f, FpTest::Nan, root).unwrap();
    // Between 1 and 2 there is no NaN.
    let one = f.from_uint(rm, &BitVec::one(Width::W8));
    let field = BitVec::from_u64(Width::W16, 0xfc00).unwrap();
    let zeros = BitVec::bin_unchecked(BinOp::And, &field, &BitVec::un_unchecked(UnOp::Not, &one));
    let number = crate::KnownBits::new(zeros, one).unwrap();
    cx.declare_known(a, number).unwrap();
    cx.facts(root).unwrap();
    let answer = kept.solve(&mut cx, &[nan], limits);
    assert!(matches!(answer, Ok(IncrementalAnswer::Unsat(_))));
    let unknown = crate::KnownBits::unknown(Width::W16);
    cx.declare_known(a, unknown).unwrap();
    let answer = kept.solve(&mut cx, &[nan], limits);
    assert!(matches!(answer, Ok(IncrementalAnswer::Sat(_))));
}

/// That the result of an operation is no NaN but the canonical one is not a question for the
/// search: its form says so.
#[test]
fn a_result_is_known_to_have_one_nan() {
    use crate::fp::{FpFormat, FpOp, RoundingMode};
    let (f, rm) = (FpFormat::F16, RoundingMode::Rne);
    for op in [
        FpOp::Add(rm),
        FpOp::Mul(rm),
        FpOp::Div(rm),
        FpOp::Fma(rm),
        FpOp::Sqrt(rm),
        FpOp::Rem,
        FpOp::RoundToIntegral(rm),
        FpOp::Min,
        FpOp::FromSInt(rm),
        FpOp::Convert {
            to: FpFormat::F32,
            rm,
        },
    ] {
        let mut cx = Context::new();
        let xs = ["a", "b", "c"].map(|s| cx.symbol(s, Width::W16).unwrap());
        let x = cx.fp(op, f, &xs[..op.arity()]).unwrap();
        let format = match op {
            FpOp::Convert { to, .. } => to,
            _ => f,
        };
        let one = cx.fp_one_nan(format, x).unwrap();
        let i = cx.id(one).unwrap();
        let bits = Blaster::new(&mut cx, usize::MAX).blast(i).unwrap();
        assert_eq!(bits, [aig::TRUE], "{op:?}");
        assert!(!cx.is_fp_one_nan(one).unwrap());
        let of_symbol = cx.fp_one_nan(f, xs[0]).unwrap();
        assert!(cx.is_fp_one_nan(of_symbol).unwrap());
    }
}

/// Standard formats at random and special operands.
#[test]
fn float_circuits_agree_in_standard_formats() {
    use crate::fp::{FpFormat, FpOp, RoundingMode};
    let mut rng = Rng(0xf10a7);
    for f in [
        FpFormat::F16,
        FpFormat::BF16,
        FpFormat::F32,
        FpFormat::F64,
        FpFormat::X87,
        FpFormat::F128,
    ] {
        let w = f.width();
        let special = |rng: &mut Rng| -> BitVec {
            let r = rng.next();
            let v = match r % 8 {
                0 => f.zero(r & 8 != 0),
                1 => f.inf(r & 8 != 0),
                2 => f.nan(),
                3 => f.from_uint(
                    RoundingMode::Rne,
                    &BitVec::wrapping_from_u64(Width::W16, r >> 5),
                ),
                4 => BitVec::wrapping_from_u64(w, r >> 3 & 0xff),
                _ => BitVec::wrapping_from_limbs(w, &[rng.next(), rng.next()]),
            };
            if r & 16 != 0 { f.neg(&v).unwrap() } else { v }
        };
        let mut ops = vec![FpOp::Min, FpOp::Max, FpOp::Lt, FpOp::Eq];
        for rm in [RoundingMode::Rne, RoundingMode::Rtz, RoundingMode::Rtp] {
            ops.extend([
                FpOp::Add(rm),
                FpOp::Mul(rm),
                FpOp::Div(rm),
                FpOp::Sqrt(rm),
                FpOp::RoundToIntegral(rm),
                FpOp::Fma(rm),
                FpOp::ToSInt(rm, Width::W32),
                FpOp::Convert {
                    to: FpFormat::F32,
                    rm,
                },
            ]);
        }
        if f.width().bits() <= 32 {
            ops.push(FpOp::Rem);
        }
        for op in ops {
            let arity = match op {
                FpOp::Fma(_) => 3,
                FpOp::Sqrt(_)
                | FpOp::RoundToIntegral(_)
                | FpOp::ToSInt(..)
                | FpOp::Convert { .. } => 1,
                _ => 2,
            };
            let mut cx = Context::new();
            let xs: Vec<Expr> = ["a", "b", "c"][..arity]
                .iter()
                .map(|s| cx.symbol(*s, w).unwrap())
                .collect();
            let e = cx.fp(op, f, &xs).unwrap();
            let syms: Vec<(Expr, Vec<BitVec>)> = xs
                .iter()
                .map(|&x| (x, (0..64).map(|_| special(&mut rng)).collect()))
                .collect();
            check_lanes(&mut cx, e, &syms);
            if arity == 2 && cx.width(e).unwrap() == w && op != FpOp::Rem {
                for rm in [RoundingMode::Rne, RoundingMode::Rtn] {
                    let [a, b] = [xs[0], xs[1]];
                    let product = cx.fp(FpOp::Mul(rm), f, &[e, a]).unwrap();
                    let fused = cx.fp(FpOp::Fma(rm), f, &[e, b, product]).unwrap();
                    let quotient = cx.fp(FpOp::Div(rm), f, &[a, fused]).unwrap();
                    let sum = cx.fp(FpOp::Add(rm), f, &[quotient, e]).unwrap();
                    for chain in [product, fused, quotient, sum] {
                        check_lanes(&mut cx, chain, &syms);
                    }
                }
            }
        }
    }
}

/// Every built-in rule is proved at a small width, none refuted; an unsound rule is refuted
/// with parameters that make its sides differ; and a rule of bitwise operations is settled for
/// every width at width 1.
#[test]
fn rule_obligations() {
    use crate::rules::RuleProgram;
    let p = RuleProgram::compile(crate::rules::corpus::CORE).unwrap();
    let cfg = Config::default().with_max_conflicts(20_000);
    let (mut proved, mut total) = (0, 0);
    for r in p.rules() {
        let nw = r.width_vars.len();
        let Some(ws) = crate::rules::width_assignments(r)
            .into_iter()
            .filter(|ws| r.admits(ws))
            .min_by_key(|ws| ws[..nw].iter().map(|&w| w.abs_diff(5)).sum::<u16>())
        else {
            continue;
        };
        total += 1;
        match rule(r, &ws, &cfg).unwrap() {
            RuleOutcome::Proved(_) => proved += 1,
            RuleOutcome::Refuted(ps) => panic!("{} at {ws:?} refuted: {ps:?}", r.name),
            RuleOutcome::Unknown(_) => {}
        }
    }
    assert!(
        total > 250 && proved * 50 >= total * 49,
        "{proved} of {total}"
    );

    let src = "bitwright 1;\ngroup t {\n\
        rule bad<W>(x: W, y: W) { x + y => x | y }\n\
        rule absorb<W>(x: W, y: W) { x & (x | y) => x }\n\
        rule bitwise_bad<W>(x: W, y: W) { x & ~y => x ^ y }\n\
        rule mba<W>(x: W, y: W) { (x ^ y) + 2 * (x & y) => x + y }\n\
        rule wide_pow2<W>(x: W, c: const W) { x * c => x << k if is_pow2(c) let k: W = ctz(c) }\n\
        }\n";
    let p = RuleProgram::compile(src).unwrap();
    let [bad, absorb, bitwise_bad, mba, wide_pow2] = p.rules() else {
        panic!()
    };
    let RuleOutcome::Refuted(ps) = rule(bad, &[16], &cfg).unwrap() else {
        panic!("x + y => x | y not refuted")
    };
    let lets = crate::rules::eval::eval_lets(bad, &[16], &ps);
    let side = |n| crate::rules::eval::eval(bad, n, &[16], &ps, &lets).and_then(|v| v.bv());
    assert_ne!(side(bad.lhs), side(bad.rhs));
    // Certificates of rule proofs check.
    let certified = Config::default().with_certificate(true);
    match rule(mba, &[12], &certified).unwrap() {
        RuleOutcome::Proved(Some(c)) => c.check().unwrap(),
        other => panic!("{other:?}"),
    }
    // A constant parameter under a guard: every power of two, at 32 bits.
    assert!(matches!(
        rule(wide_pow2, &[32], &cfg).unwrap(),
        RuleOutcome::Proved(_)
    ));

    let report = rule_all_widths(absorb, 64, &cfg).unwrap();
    assert!(report.every_width && report.refuted.is_none());
    assert_eq!(report.proved, vec![vec![1]]);
    let report = rule_all_widths(bitwise_bad, 64, &cfg).unwrap();
    assert_eq!(report.refuted.as_ref().map(|r| r.0.clone()), Some(vec![1]));
    // Widths 2 to 6 (the literal 2 needs two bits).
    let report = rule_all_widths(mba, 6, &cfg).unwrap();
    assert!(!report.every_width && report.refuted.is_none() && report.open.is_empty());
    assert_eq!(report.proved, (2..=6).map(|w| vec![w]).collect::<Vec<_>>());
    let report = rule_all_widths(bad, 6, &cfg).unwrap();
    assert!(report.refuted.is_some());
}

#[test]
fn rule_width_reports_include_unsampled_assignments() {
    use crate::rules::RuleProgram;
    let program = RuleProgram::compile(
        "bitwright 1;
         group sample {
           rule hidden<W,U>(x: W) where W == 1, U % 64 == 2, U <= 66 {
               extract<U - 2, W>(zext<U>(x) + 2:U) => x
           }
           rule spaced<W,U>(x: W) where W <= 3, U % 64 == 2, U > W, U < 200 {
               trunc<W>(zext<U>(x)) => x
           }
           rule constant(x: 3) { x & x => x }
           rule copy<W>(x: W) { x & x => x }
         }",
    )
    .unwrap();
    let [hidden, spaced, fixed, uniform] = program.rules() else {
        panic!()
    };
    let config = Config::default();
    let prior = rule_all_widths(hidden, 65, &config).unwrap();
    assert_eq!(prior.proved, [vec![1, 2]]);
    assert!(prior.refuted.is_none());
    let report = rule_all_widths(hidden, 66, &config).unwrap();
    assert_eq!(report.proved, prior.proved);
    let (widths, params) = report.refuted.unwrap();
    assert_eq!(widths, [1, 66]);
    assert_eq!(params, [crate::BitVec::one(crate::Width::new(1).unwrap())]);
    let report = rule_all_widths(spaced, u16::MAX, &config).unwrap();
    let expected = vec![
        vec![1, 2],
        vec![1, 66],
        vec![2, 66],
        vec![3, 66],
        vec![1, 130],
        vec![2, 130],
        vec![3, 130],
        vec![1, 194],
        vec![2, 194],
        vec![3, 194],
    ];
    assert_eq!(report.proved, expected);
    assert!(report.open.is_empty() && report.refuted.is_none());
    let report = rule_all_widths(fixed, 0, &config).unwrap();
    assert_eq!(report.proved, [Vec::<u16>::new()]);
    let report = rule_all_widths(uniform, 0, &config).unwrap();
    assert!(report.proved.is_empty() && !report.every_width);
    let lean = crate::rules::lean::lean(&[&program], Some(66));
    assert!(lean.contains("-- at W = 3, U = 66"), "{lean}");
}

/// Random 3-SAT near the threshold (`n` variables), and pigeonhole (`n + 1` pigeons).
fn three_sat(rng: &mut Rng, n: u32) -> Vec<Vec<Lit>> {
    (0..(f64::from(n) * 4.26) as usize)
        .map(|_| {
            (0..3)
                .map(|_| Lit::new(rng.below(u64::from(n)) as u32, rng.chance(1, 2)))
                .collect()
        })
        .collect()
}

fn pigeonhole(n: u32) -> Vec<Vec<Lit>> {
    let var = |p: u32, h: u32| p * n + h;
    let mut clauses: Vec<Vec<Lit>> = (0..=n)
        .map(|p| (0..n).map(|h| Lit::pos(var(p, h))).collect())
        .collect();
    for h in 0..n {
        for p in 0..=n {
            for q in p + 1..=n {
                clauses.push(vec![Lit::neg(var(p, h)), Lit::neg(var(q, h))]);
            }
        }
    }
    clauses
}

/// A search stopped on its limits goes on where it stopped: in steps of a few conflicts (or
/// propagations) it meets the same conflicts, makes the same decisions and propagations, logs
/// the same proof and gives the same answer as in one call, through restarts, reductions and
/// collections of the learned clauses.
#[test]
fn a_resumed_search_is_the_search_it_continues() {
    let mut rng = Rng(0x11);
    let mut cases: Vec<Vec<Vec<Lit>>> = (0..8).map(|_| three_sat(&mut rng, 150)).collect();
    cases.push(pigeonhole(7));
    let (mut long, mut sat, mut unsat) = (0, 0, 0);
    for clauses in &cases {
        let fresh = || {
            let mut s = Solver::new();
            s.log_proof();
            for c in clauses {
                s.add_clause(c);
            }
            s
        };
        let mut whole = fresh();
        let want = whole.solve(u64::MAX);
        let want_proof = whole.take_proof().unwrap();
        for step in [
            Limits::conflicts(7),
            Limits {
                conflicts: u64::MAX,
                propagations: 500,
            },
        ] {
            let mut s = fresh();
            let got = loop {
                let (c0, p0) = (s.conflicts, s.propagations);
                let a = s.solve_within(step);
                assert!(s.conflicts - c0 <= step.conflicts);
                assert!(s.propagations - p0 <= step.propagations);
                if a != Answer::Unknown {
                    break a;
                }
            };
            assert_eq!(got, want);
            assert_eq!(
                (s.conflicts, s.decisions, s.propagations),
                (whole.conflicts, whole.decisions, whole.propagations)
            );
            assert_eq!(s.take_proof().unwrap(), want_proof);
        }
        // The learned clauses are reduced (and collected) every 2,000 conflicts or more.
        long += u32::from(whole.conflicts > 2000);
        match want {
            Answer::Sat(m) => {
                sat += 1;
                for c in clauses {
                    assert!(c.iter().any(|l| m[l.var() as usize] != l.is_neg()));
                }
            }
            Answer::Unsat => {
                unsat += 1;
                drup::check(clauses, &want_proof).unwrap();
            }
            Answer::Unknown => unreachable!(),
        }
    }
    // Long enough to reduce and collect the learned clauses, with both answers.
    assert!(long >= 2 && sat >= 2 && unsat >= 2, "{long} {sat} {unsat}");
}

/// Encoded with its gates recognized, a circuit's clauses are satisfiable with a root true
/// exactly when some input makes it true (every input tried), and a model's inputs do: on random
/// circuits of exclusive ors, multiplexers and trees of and-gates, sharing nodes between roots.
/// An exclusive or is one variable.
#[test]
fn encoded_circuits_agree_with_evaluation() {
    use super::aig::{Cnf, L};
    let mut rng = Rng(0xc1f);
    for _ in 0..400 {
        let mut g = Aig::new();
        let ni = 2 + rng.below(5) as u32;
        let mut lits: Vec<L> = (0..ni).map(|_| g.input()).collect();
        for _ in 0..3 + rng.below(30) {
            let mut pick = || lits[rng.below(lits.len() as u64) as usize] ^ rng.below(2) as u32;
            let (a, b, c) = (pick(), pick(), pick());
            let x = match rng.below(6) {
                0 | 1 => g.and(a, b),
                2 => g.xor(a, b),
                3 => g.mux(a, b, c),
                4 => g.or(a, b),
                _ => g.maj(a, b, c),
            };
            lits.push(x);
        }
        let roots = [
            lits[lits.len() - 1],
            lits[ni as usize + rng.below(lits.len() as u64 - u64::from(ni)) as usize] ^ 1,
        ];
        for &r in &roots {
            let holds_somewhere = (0..1u32 << ni).any(|a| {
                let vals = g.eval_all(|k| (a >> k) & 1 == 1);
                Aig::value(&vals, r)
            });
            let mut s = Solver::new();
            let mut cnf = Cnf::encode(&g, &roots, &mut s, true);
            assert!(cnf.emitted() == cnf.clauses.len());
            cnf.assert(r, &mut s);
            match s.solve(u64::MAX) {
                Answer::Sat(m) => {
                    assert!(holds_somewhere);
                    let vals = g.eval_all(|k| cnf.value(lits[k as usize], &m));
                    assert!(Aig::value(&vals, r));
                }
                Answer::Unsat => assert!(!holds_somewhere),
                Answer::Unknown => unreachable!(),
            }
        }
    }
    let mut g = Aig::new();
    let (a, b) = (g.input(), g.input());
    let x = g.xor(a, b);
    let mut s = Solver::new();
    let cnf = Cnf::encode(&g, &[x], &mut s, false);
    assert_eq!((g.len(), s.num_vars(), cnf.emitted()), (6, 3, 4));
}

/// A question decided in steps answers what one call does, with the same counterexample and work;
/// an undecided one says why (a budget it may pass, a circuit too large for any), and the
/// answer, once found, is kept.
#[test]
fn questions_resume_and_say_why_they_are_undecided() {
    let o = ParseOptions::width(Width::W32);
    let cfg = Config::default().with_samples(0).with_simplify(false);
    // 1009 * 1013 is not a prime: false, and the search needs a while to factor it.
    let claim = "(x * y != 1022117) | (x <u 2) | (y <u 2) | (x >u 1023) | (y >u 1023)";
    let mut cx = Context::new();
    let p = cx.parse(claim, &o).unwrap();
    let mut q = Question::valid(&mut cx, p, &cfg).unwrap();
    let mut steps = 0;
    let chunk = 10;
    let stepped = loop {
        steps += 1;
        match q.solve(&mut cx, Limits::conflicts(chunk)).unwrap() {
            Outcome::Unknown(why) => {
                let Unknown::Budget { conflicts, .. } = why else {
                    panic!("{why}")
                };
                assert_eq!(conflicts, q.stats().conflicts);
                assert!(why.is_budget() && why.to_string().contains("conflicts"));
            }
            o => break o,
        }
    };
    assert!(steps > 3, "{steps}");
    let Outcome::Refuted(m) = &stepped else {
        panic!("{stepped:?}")
    };
    let st = q.stats();
    assert!(st.nodes > 0 && st.vars > 0 && st.clauses > 0 && st.propagations > 0);
    // Once decided, the answer again, without more work.
    assert!(
        matches!(q.solve(&mut cx, Limits::conflicts(0)).unwrap(), Outcome::Refuted(n) if n == *m)
    );
    assert_eq!(q.stats(), st);
    // One call with the whole budget: the same counterexample, and the same work.
    let mut cx2 = Context::new();
    let p2 = cx2.parse(claim, &o).unwrap();
    let mut q2 = Question::valid(&mut cx2, p2, &cfg).unwrap();
    let once = q2
        .solve(&mut cx2, Limits::conflicts(steps * chunk))
        .unwrap();
    assert!(matches!(&once, Outcome::Refuted(n) if n == m));
    assert_eq!(q2.stats().totals(), st.totals());
    // A propagation limit stops the search as well.
    let mut cx3 = Context::new();
    let p3 = cx3.parse(claim, &o).unwrap();
    let few = cfg.with_max_propagations(2_000);
    let Outcome::Unknown(Unknown::Budget { propagations, .. }) = valid(&mut cx3, p3, &few).unwrap()
    else {
        panic!("decided within 2,000 propagations")
    };
    assert!((2_000..3_000).contains(&propagations), "{propagations}");

    // Too large under the node cap: the same under any budget, and before any search.
    let small = cfg.with_max_nodes(500);
    for conflicts in [1, 1_000_000] {
        let q = Question::valid(&mut cx, p, &small.with_max_conflicts(conflicts)).unwrap();
        let Some(Outcome::Unknown(Unknown::TooLarge { nodes })) = q.outcome() else {
            panic!("{:?}", q.outcome())
        };
        assert!(*nodes > 500 && q.stats().vars == 0);
    }

    // A refutation that many values give is found by sampling, with no clauses.
    let e = cx.parse("(x & 0xff) != 0x5a", &o).unwrap();
    let q = Question::valid(&mut cx, e, &Config::default().with_simplify(false)).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Refuted(_))));
    assert!(q.stats().samples > 0 && q.stats().vars == 0);
    let Outcome::Refuted(_) = valid(&mut cx, e, &cfg).unwrap() else {
        panic!("not refuted")
    };
}

fn aig_max_depth(g: &Aig, outputs: &[aig::L]) -> u32 {
    let mut depths = vec![0u32; g.len()];
    for n in 1..g.len() {
        if let Some((a, b)) = g.gate(n) {
            depths[n] = depths[(a >> 1) as usize].max(depths[(b >> 1) as usize]) + 1;
        }
    }
    outputs
        .iter()
        .map(|&l| depths[(l >> 1) as usize])
        .max()
        .unwrap_or(0)
}

#[test]
fn wallace_sum_csa_and_mul_match_reference_and_have_logarithmic_depth() {
    use bitwright_ref as reference;
    let mut rng = Rng(0x32_c5a0);

    // 1. Empty, 1-term, and 2-term (`cin_bits == 0`) delegate to `blast::add` identically.
    assert!(blast::sum_csa(&mut Aig::new(), &[], 0).is_empty());
    for w in [1usize, 8, 32, 65] {
        let mut g1 = Aig::new();
        let a1: Vec<_> = (0..w).map(|_| g1.input()).collect();
        let b1: Vec<_> = (0..w).map(|_| g1.input()).collect();
        let out_add = blast::add(&mut g1, &a1, &b1);

        let mut g2 = Aig::new();
        let a2: Vec<_> = (0..w).map(|_| g2.input()).collect();
        let b2: Vec<_> = (0..w).map(|_| g2.input()).collect();
        assert_eq!(blast::sum_csa(&mut g2, core::slice::from_ref(&a2), 0), a2);
        let out_csa = blast::sum_csa(&mut g2, &[a2, b2], 0);
        assert_eq!(g1.len(), g2.len());
        assert_eq!(out_add, out_csa);
    }

    // 2. Equivalence of `blast::sum_csa` across term counts, carry-ins, and widths.
    for width in [1u16, 3, 8, 16, 31, 64, 129] {
        let w = usize::from(width);
        for n_terms in [1usize, 2, 3, 4, 8, 16] {
            for cin_bits in [0usize, 1, 3, 7] {
                let mut g = Aig::new();
                let terms: Vec<blast::Bits> = (0..n_terms)
                    .map(|t| {
                        (0..w)
                            .map(|bit| {
                                if t == n_terms - 1 && n_terms >= 4 && bit % 3 == 0 {
                                    aig::FALSE
                                } else {
                                    g.input()
                                }
                            })
                            .collect()
                    })
                    .collect();
                let out = blast::sum_csa(&mut g, &terms, cin_bits);
                let num_inputs = (1..g.len()).filter(|&n| g.is_input(n)).count();
                let words: Vec<u64> = (0..num_inputs).map(|_| rng.next()).collect();
                let evaluated = g.eval_words(|i| words[i as usize]);
                for lane in 0..64 {
                    let mut want = reference::Bits::from_u128(width, cin_bits as u128);
                    for term in &terms {
                        let mut limbs = vec![0u64; w.div_ceil(64)];
                        for (i, &lit) in term.iter().enumerate() {
                            limbs[i / 64] |= ((Aig::word(&evaluated, lit) >> lane) & 1) << (i % 64);
                        }
                        let tb = reference::Bits::from_limbs(width, &limbs);
                        want = reference::bin(reference::BinOp::Add, &want, &tb);
                    }
                    for (bit, &lit) in out.iter().enumerate() {
                        assert_eq!(
                            (Aig::word(&evaluated, lit) >> lane) & 1 != 0,
                            want.bit(bit as u16),
                            "w={width}, n={n_terms}, cin={cin_bits}, lane={lane}, bit={bit}"
                        );
                    }
                }
            }
        }
    }

    // 3. Equivalence of Wallace `blast::mul` on dense and sparse factors across widths.
    for width in [1u16, 5, 8, 16, 32, 65, 129] {
        let w = usize::from(width);
        for sparse in [false, true] {
            let mut g = Aig::new();
            let a: Vec<_> = (0..w)
                .map(|i| {
                    if sparse && i >= 2 && i + 1 < w {
                        aig::FALSE
                    } else {
                        g.input()
                    }
                })
                .collect();
            let b: Vec<_> = (0..w).map(|_| g.input()).collect();
            let prod = blast::mul(&mut g, &a, &b);
            let num_inputs = (1..g.len()).filter(|&n| g.is_input(n)).count();
            let words: Vec<u64> = (0..num_inputs).map(|_| rng.next()).collect();
            let evaluated = g.eval_words(|i| words[i as usize]);
            for lane in 0..64 {
                let read = |bits: &[aig::L]| {
                    let mut limbs = vec![0u64; w.div_ceil(64)];
                    for (i, &lit) in bits.iter().enumerate() {
                        limbs[i / 64] |= ((Aig::word(&evaluated, lit) >> lane) & 1) << (i % 64);
                    }
                    reference::Bits::from_limbs(width, &limbs)
                };
                let want = reference::bin(reference::BinOp::Mul, &read(&a), &read(&b));
                for (bit, &lit) in prod.iter().enumerate() {
                    assert_eq!(
                        (Aig::word(&evaluated, lit) >> lane) & 1 != 0,
                        want.bit(bit as u16),
                        "mul w={width}, sparse={sparse}, bit={bit}"
                    );
                }
            }
        }
    }

    // 4. Logarithmic AIG depth on 8-term and 16-term sums (both `blast::sum_csa` and `Blaster`).
    for w in [8usize, 16] {
        let measure = |n_terms: usize| -> (u32, u32) {
            let mut g_seq = Aig::new();
            let t_seq: Vec<blast::Bits> = (0..n_terms)
                .map(|_| (0..w).map(|_| g_seq.input()).collect())
                .collect();
            let mut acc = t_seq[0].clone();
            for term in &t_seq[1..] {
                acc = blast::add(&mut g_seq, &acc, term);
            }
            let seq_depth = aig_max_depth(&g_seq, &acc);

            let mut g_csa = Aig::new();
            let t_csa: Vec<blast::Bits> = (0..n_terms)
                .map(|_| (0..w).map(|_| g_csa.input()).collect())
                .collect();
            let out_csa = blast::sum_csa(&mut g_csa, &t_csa, 0);
            let csa_depth = aig_max_depth(&g_csa, &out_csa);
            (seq_depth, csa_depth)
        };
        let (seq8, csa8) = measure(8);
        let (seq16, csa16) = measure(16);
        assert!(csa8 < seq8, "w={w}: csa8={csa8} vs seq8={seq8}");
        assert!(csa16 < seq16, "w={w}: csa16={csa16} vs seq16={seq16}");
        // Doubling from 8 to 16 terms adds O(1) Wallace levels (~8 AIG levels), whereas a
        // sequential adder chain adds 8 full ripple stages (>= 24 AIG levels).
        assert!(
            csa16 - csa8 <= 10 && seq16 - seq8 >= 24,
            "w={w}: csa {csa8}->{csa16}, seq {seq8}->{seq16}"
        );
    }

    // `Blaster::blast` flattens single-use `Add`/`Sub`/`Neg` chains while keeping shared sub-sums.
    let mut cx = Context::new();
    let w16 = Width::W16;
    let syms: Vec<Expr> = (0..16)
        .map(|i| cx.symbol(format!("v{i}").as_str(), w16).unwrap())
        .collect();
    let mut expr = syms[0];
    for (idx, &s) in syms[1..].iter().enumerate() {
        expr = if idx % 3 == 1 {
            cx.sub(expr, s).unwrap()
        } else {
            cx.add(expr, s).unwrap()
        };
    }
    let root_id = cx.id(expr).unwrap();
    let mut blaster = Blaster::new(&mut cx, usize::MAX);
    let blasted = blaster.blast(root_id).unwrap();
    let blasted_depth = aig_max_depth(&blaster.g, &blasted);
    assert!(blasted_depth < 75, "blasted 16-term depth={blasted_depth}");
}

#[test]
fn wallace_csa_and_mul_identities_produce_valid_drup_certificates() {
    for sweeping in [false, true] {
        let cfg = Config::default()
            .with_simplify(false)
            .with_samples(0)
            .with_certificate(true)
            .with_sweeping(sweeping);

        let csa_bits = if sweeping { 24u16 } else { 8u16 };
        let mul_bits = if sweeping { 6u16 } else { 5u16 };
        // 1. Multi-term CSA and Wallace network identities vs `+` / `-`.
        for (bits, lhs_src, rhs_src) in [
            (
                if sweeping { 32u16 } else { 12u16 },
                "(a ^ b ^ c) + (((a & b) | ((a ^ b) & c)) << 1)",
                "a + b + c",
            ),
            (
                csa_bits,
                "let s0 = x0 ^ x1 ^ x2; \
                 let c0 = ((x0 & x1) | (x0 & x2) | (x1 & x2)) << 1; \
                 let s1 = x3 ^ x4 ^ x5; \
                 let c1 = (~((~x3 & ~x4) | (~x3 & ~x5) | (~x4 & ~x5))) << 1; \
                 let s2 = s0 ^ c0 ^ s1; \
                 let c2 = ((s0 & c0) ^ (s0 & s1) ^ (c0 & s1)) << 1; \
                 (s2 ^ c2 ^ c1) + (((s2 & c2) | ((s2 ^ c2) & c1)) << 1)",
                "x0 + x1 + x2 + x3 + x4 + x5",
            ),
            (
                csa_bits,
                "(a - b) + (c - d) + (-e + f)",
                "(a + c + f) - b - d - e",
            ),
            // 2. Multiplication commutativity and distributivity with Wallace partial-product compression.
            (mul_bits, "x * y", "y * x"),
            (mul_bits, "x * (y + z)", "x * y + x * z"),
            (4, "(a + b) * (c - d)", "a * c + b * c - a * d - b * d"),
        ] {
            let mut cx = Context::new();
            let o = ParseOptions::width(Width::new(bits).unwrap());
            let lhs = cx.parse(lhs_src, &o).unwrap();
            let rhs = cx.parse(rhs_src, &o).unwrap();
            let Outcome::Proved(Some(cert)) = equal(&mut cx, lhs, rhs, &cfg).unwrap() else {
                panic!("not proved (sweeping={sweeping}, bits={bits}): {lhs_src} == {rhs_src}");
            };
            cert.check().unwrap();
        }

        // Near-miss refutation checks model evaluation.
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W8);
        let lhs = cx.parse("x * (y + z)", &o).unwrap();
        let bad = cx.parse("x * y + z", &o).unwrap();
        let Outcome::Refuted(model) = equal(&mut cx, lhs, bad, &cfg).unwrap() else {
            panic!("near-miss distributivity must be refuted");
        };
        let vals = cx.eval(&[lhs, bad], &model[..]).unwrap();
        assert_ne!(vals[0], vals[1]);
    }
}

#[test]
fn pdep_pext_count_and_udivrem_match_evaluator_across_widths() {
    let mut rng = Rng(0x70de_70e7);
    for bits in [1u16, 2, 3, 4, 5, 7, 8, 9, 15, 16, 32, 64, 65] {
        let w = Width::new(bits).unwrap();
        let mut g = Aig::new();
        let ax: Vec<_> = (0..bits).map(|_| g.input()).collect();
        let am: Vec<_> = (0..bits).map(|_| g.input()).collect();
        let pdep_out = blast::pdep(&mut g, &ax, &am);
        let pdep_nodes = g.len();
        let pext_out = blast::pext(&mut g, &ax, &am);
        let pext_nodes = g.len() - pdep_nodes;
        let pop_out = blast::popcnt(&mut g, &ax);
        let clz_out = blast::clz(&mut g, &ax);
        let ctz_out = blast::ctz(&mut g, &ax);
        let (q_out, r_out) = blast::udivrem(&mut g, &ax, &am);
        if bits == 64 {
            // Butterfly pdep/pext stay O(w log^2 w), far below the old >100k-node O(w^2 log w).
            assert!(pdep_nodes < 15_000, "64-bit pdep too large: {pdep_nodes}");
            assert!(pext_nodes < 15_000, "64-bit pext too large: {pext_nodes}");
            // Constant masks must remain 0-gate bit routing.
            let cm = blast::konst(&BitVec::wrapping_from_u64(w, 0x0f0f_5555_aaaa_3333));
            let before = g.len();
            let _ = blast::pdep(&mut g, &ax, &cm);
            let _ = blast::pext(&mut g, &ax, &cm);
            assert_eq!(g.len(), before);
        }
        let samples = if bits <= 4 { 1usize << (2 * bits) } else { 48 };
        for s in 0..samples {
            let (xv, mv) = if bits <= 4 {
                let mask = (1u64 << bits) - 1;
                (
                    BitVec::wrapping_from_u64(w, (s as u64) & mask),
                    BitVec::wrapping_from_u64(w, ((s as u64) >> bits) & mask),
                )
            } else {
                let limbs_x = [rng.next(), rng.next()];
                let limbs_m = match s {
                    0 => [0, 0],
                    1 => [u64::MAX, u64::MAX],
                    2 => [1, 0],
                    _ => [rng.next(), rng.next()],
                };
                (
                    BitVec::wrapping_from_limbs(w, &limbs_x),
                    BitVec::wrapping_from_limbs(w, &limbs_m),
                )
            };
            let vals = g.eval_all(|k| {
                let k = k as u16;
                if k < bits {
                    xv.bit(k) == Some(true)
                } else {
                    mv.bit(k - bits) == Some(true)
                }
            });
            let read = |out: &[aig::L]| -> BitVec {
                let mut limbs = [0u64; 2];
                for (i, &l) in out.iter().enumerate() {
                    if Aig::value(&vals, l) {
                        limbs[i / 64] |= 1u64 << (i % 64);
                    }
                }
                BitVec::wrapping_from_limbs(w, &limbs)
            };
            assert_eq!(
                read(&pdep_out),
                BitVec::apply_bin(crate::BinOp::Pdep, &xv, &mv).unwrap(),
                "pdep w={bits} x={xv} m={mv}"
            );
            assert_eq!(
                read(&pext_out),
                BitVec::apply_bin(crate::BinOp::Pext, &xv, &mv).unwrap(),
                "pext w={bits} x={xv} m={mv}"
            );
            assert_eq!(
                read(&pop_out),
                BitVec::apply_un(crate::UnOp::Popcnt, &xv).unwrap(),
                "popcnt w={bits} x={xv}"
            );
            assert_eq!(
                read(&clz_out),
                BitVec::apply_un(crate::UnOp::Clz, &xv).unwrap(),
                "clz w={bits} x={xv}"
            );
            assert_eq!(
                read(&ctz_out),
                BitVec::apply_un(crate::UnOp::Ctz, &xv).unwrap(),
                "ctz w={bits} x={xv}"
            );
            assert_eq!(
                read(&q_out),
                BitVec::apply_bin(crate::BinOp::UDiv, &xv, &mv).unwrap(),
                "udiv w={bits} x={xv} m={mv}"
            );
            assert_eq!(
                read(&r_out),
                BitVec::apply_bin(crate::BinOp::URem, &xv, &mv).unwrap(),
                "urem w={bits} x={xv} m={mv}"
            );
        }
    }
}

#[test]
fn lean_theorem_emits_declared_known_bits_escapes_keywords_and_wide_rotates() {
    let mut cx = Context::new();
    let x = cx.symbol("match", Width::W8).unwrap();
    let known = crate::KnownBits::new(
        BitVec::wrapping_from_u64(Width::W8, 0xf0),
        BitVec::wrapping_from_u64(Width::W8, 0x05),
    )
    .unwrap();
    cx.declare_known(x, known).unwrap();
    let zero = cx.zero(Width::W8).unwrap();
    let eq = cx.eq(x, zero).unwrap();
    let thm = lean_theorem(&mut cx, "t", &[eq], "").unwrap();
    assert!(thm.contains("match'"), "{thm}");
    assert!(thm.contains("(match' &&& 245#8) = 5#8"), "{thm}");

    // Wide constant rotation (> 64-bit shift count) must reduce modulo width without failing.
    let w96 = Width::new(96).unwrap();
    let y = cx.symbol("y", w96).unwrap();
    let big = cx
        .constant(&BitVec::wrapping_from_limbs(w96, &[5, 1]))
        .unwrap();
    let rot = cx.bin(crate::BinOp::RotL, y, big).unwrap();
    let eq_rot = cx.eq(rot, y).unwrap();
    let thm_rot = lean_theorem(&mut cx, "t_rot", &[eq_rot], "").unwrap();
    // (2^64 + 5) mod 96 == (64 + 5) mod 96 == 69.
    assert!(thm_rot.contains("(BitVec.rotateLeft y 69)"), "{thm_rot}");
}

#[test]
fn propagation_bounded_solve_remaining_triggers_escalation() {
    let mut cx = Context::new();
    let opt = ParseOptions::width(Width::W32);
    // Hard-to-SAT nonlinear goal: requires > 200 propagations without immediate refutation.
    let goal = cx
        .parse(
            "~((a >u 1) & (b >u 1) & (c >u 1) & (d >u 1) & (((a * b) ^ (c * d)) == 0x13579bdf))",
            &opt,
        )
        .unwrap();
    let cfg = Config::default()
        .with_samples(0)
        .with_simplify_fuel(1 << 12)
        .with_max_conflicts(10_000)
        .with_max_propagations(200);

    // 1. One-shot `solve_remaining` (used by `valid`, `valid_under`, `equal`) must reach the
    //    escalation threshold even though `Question::build` already consumed initial unit
    //    propagations (`q.stats().propagations >= 1`).
    let mut q = Question::valid(&mut cx, goal, &cfg).unwrap();
    assert!(
        q.stats().propagations >= 1,
        "expected build-time unit propagations, got {:?}",
        q.stats()
    );
    let out = q.solve_remaining(&mut cx, &cfg).unwrap();
    assert!(
        q.stats().escalated,
        "solve_remaining must trigger escalation on propagation-bounded query; stats={:?} out={out:?}",
        q.stats()
    );
    assert!(
        matches!(out, Outcome::Unknown(Unknown::Guarded { .. })),
        "expected Unknown::Guarded after escalation, got {out:?}"
    );

    // 2. Direct `valid` API must match `Question::valid` + `solve_remaining` and return Guarded.
    let out_direct = valid(&mut cx, goal, &cfg).unwrap();
    assert!(
        matches!(out_direct, Outcome::Unknown(Unknown::Guarded { .. })),
        "expected valid() to escalate to Unknown::Guarded, got {out_direct:?}"
    );

    // 3. A smaller incremental slice below `cfg.limits()` must pause without escalating early.
    let mut q_inc = Question::valid(&mut cx, goal, &cfg).unwrap();
    let slice = Limits {
        conflicts: 100,
        propagations: 20,
    };
    let out_inc = q_inc.solve(&mut cx, slice).unwrap();
    assert!(
        !q_inc.stats().escalated,
        "small incremental slice should not escalate prematurely: {:?} out={out_inc:?}",
        q_inc.stats()
    );
}

/// Where `w == y`, one remainder by `y` can be read as one by `w`, which saves the simplifier
/// operations and builds a second divider next to the one everything else reads.
#[test]
fn a_question_is_not_built_larger_than_it_was_asked() {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W32);
    let conjuncts = [
        "((x == y) & (urem(z, y) == a) & (x + a <=u y + a)) | (b == c)",
        "((w == y) & (urem(z, y) == b) & (w + a <=u y + a)) | (a == c)",
        "(urem(z, y) == c) | (a == b)",
        "0x10000 <u a * b",
        "a * c <u 0x1000",
        "x * c + w * b == 0x12345678",
    ];
    let mut all = cx.bool(true).unwrap();
    for p in conjuncts {
        let p = cx.parse(p, &opts).unwrap();
        all = cx.bin(BinOp::And, all, p).unwrap();
    }
    let goal = cx.un(UnOp::Not, all).unwrap();
    let cfg = Config::default().with_samples(0);
    let asked = Question::valid(&mut cx, goal, &cfg.with_simplify(false)).unwrap();
    let mut q = Question::valid(&mut cx, goal, &cfg).unwrap();
    assert!(q.outcome().is_none());
    let (nodes, most) = (q.stats().nodes, asked.stats().nodes);
    assert!(nodes <= most + most / 8, "{nodes} gates, {most} as asked");
    let out = q.solve(&mut cx, Limits::conflicts(100_000)).unwrap();
    assert!(matches!(out, Outcome::Refuted(_)), "{out:?}");
}

#[test]
fn early_demanded_bits_decides_large_dag_and_handles_disjoint_unsat_soundly() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    let y = cx.symbol("y", Width::W64).unwrap();
    let mask = cx
        .constant(&BitVec::from_u64(Width::W64, 0xff).unwrap())
        .unwrap();
    let lo = cx.bin(crate::BinOp::And, x, mask).unwrap();

    // Build a > 6,000-node DAG (well above MAX_NODES = 4096) that only demands 8 bits of `x`
    // (plus `AShr` by 0 and by 64 to exercise edge-case shift transfers).
    let zero = cx.zero(Width::W64).unwrap();
    let c64 = cx
        .constant(&BitVec::from_u64(Width::W64, 64).unwrap())
        .unwrap();
    let mut acc = cx.bin(crate::BinOp::AShr, lo, zero).unwrap();
    for i in 1u64..=1500 {
        let k = cx
            .constant(
                &BitVec::from_u64(Width::W64, i.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1).unwrap(),
            )
            .unwrap();
        let m = cx.bin(crate::BinOp::Mul, acc, k).unwrap();
        let x1 = cx.bin(crate::BinOp::Xor, m, k).unwrap();
        acc = cx.bin(crate::BinOp::And, x1, mask).unwrap();
    }
    let sign_pad = cx.bin(crate::BinOp::AShr, lo, c64).unwrap();
    let acc2 = cx.bin(crate::BinOp::Or, acc, sign_pad).unwrap();
    let goal = cx.eq(acc, acc2).unwrap();

    // Early demanded-bits enumeration decides without touching simplifier or SAT!
    let cfg = Config::default().with_simplify_fuel(1 << 10);
    let q = Question::valid(&mut cx, goal, &cfg).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
    assert!(
        !q.stats().simplification.ran,
        "should decide before simplification"
    );
    assert!(q.stats().samples > 0);

    // Soundness check: disjoint UNSAT assumption (`y != y`) must NOT allow a bogus Refuted
    // from the connected component `(x & 0xff) == 0`.
    let mut a_unsat = crate::Assumptions::new();
    let one = cx.one(Width::W64).unwrap();
    let y_plus = cx.bin(crate::BinOp::Add, y, one).unwrap();
    let eq_bad = cx.eq(y, y_plus).unwrap();
    a_unsat.assume_true(&mut cx, eq_bad).unwrap();
    let bad_goal = cx.eq(lo, zero).unwrap();
    let out_disj = valid_under(&mut cx, bad_goal, Some(&a_unsat), &cfg).unwrap();
    assert!(
        matches!(out_disj, Outcome::Proved(_)),
        "disjoint UNSAT assumption makes implication vacuously valid, got {out_disj:?}"
    );

    // Public `analyze_small_domain` classifies constants, symbols, and exact value sets.
    let scfg = SmallDomainConfig::default();
    assert_eq!(
        analyze_small_domain(&mut cx, acc, None, &scfg).unwrap(),
        Some(SmallDomain::Varies)
    );
    let four_vals = cx
        .parse("(x & 3) * 5 + 1", &ParseOptions::width(Width::W64))
        .unwrap();
    assert_eq!(
        analyze_small_domain(&mut cx, four_vals, None, &scfg).unwrap(),
        Some(SmallDomain::Values(
            [1u64, 6, 11, 16]
                .into_iter()
                .map(|v| BitVec::wrapping_from_u64(Width::W64, v))
                .collect()
        ))
    );
    let b = cx.symbol("b", Width::W8).unwrap();
    let id_b = cx
        .parse("(b ^ 0x5a) ^ 0x5a", &ParseOptions::width(Width::W8))
        .unwrap();
    let _ = b;
    assert_eq!(
        analyze_small_domain(&mut cx, id_b, None, &scfg).unwrap(),
        Some(SmallDomain::Symbol(SymbolKey::Str("b".into())))
    );
}

#[test]
fn respell_matches_mba_operands_swapped_orders_and_sibling_select_guards() {
    let mut cx = Context::new();
    let cfg = Config::default();
    let opts = ParseOptions::width(Width::W64);

    // 1. Pass A: `rcx <u F` with MBA-obfuscated `F` and `F'` both equal to `rcx + (n & 0xff) + 1`.
    let rcx = cx.symbol("rcx", Width::W64).unwrap();
    let _n = cx.symbol("n", Width::W64).unwrap();
    let r13 = cx.symbol("r13", Width::W64).unwrap();
    let k = cx
        .constant(&BitVec::from_u64(Width::W64, 0xff87_711c_16c6_97b0).unwrap())
        .unwrap();
    let f1 = cx
        .parse("(rcx ^ (n & 0xff)) + 2 * (rcx & (n & 0xff)) + 1", &opts)
        .unwrap();
    let f2 = cx
        .parse("(rcx | (n & 0xff)) + (rcx & (n & 0xff)) - (-1)", &opts)
        .unwrap();
    let cmp_goal = cx.cmp(crate::CmpOp::Ult, rcx, f1).unwrap();
    let cmp_held = cx.cmp(crate::CmpOp::Ult, rcx, f2).unwrap();
    let cmp_exit = cx.cmp(crate::CmpOp::Ule, f2, rcx).unwrap();
    let target = cx.select(cmp_goal, k, r13).unwrap();

    // Same orientation held -> taken arm `k`.
    let mut a_held = crate::Assumptions::new();
    a_held.assume_true(&mut cx, cmp_held).unwrap();
    assert_eq!(respell(&mut cx, target, &a_held, &cfg).unwrap(), k);

    // Swapped orientation `F' <=u rcx` held -> else arm `r13`; denied -> taken arm `k`.
    let mut a_exit = crate::Assumptions::new();
    a_exit.assume_true(&mut cx, cmp_exit).unwrap();
    assert_eq!(respell(&mut cx, target, &a_exit, &cfg).unwrap(), r13);
    let mut a_not_exit = crate::Assumptions::new();
    a_not_exit.assume_false(&mut cx, cmp_exit).unwrap();
    assert_eq!(respell(&mut cx, target, &a_not_exit, &cfg).unwrap(), k);

    // 2. Pass B: compound 1-bit slice condition in another spelling.
    let g_short = cx
        .parse(
            "(extract<0, 8>(rcx) == extract<0, 8>(n)) & (extract<8, 8>(rcx) ^ extract<8, 8>(n) == 0xa5)",
            &opts,
        )
        .unwrap();
    let g_long = cx
        .parse(
            "(zext<8>(extract<0, 4>(rcx) == extract<0, 4>(n)) & zext<8>(extract<4, 4>(rcx) == extract<4, 4>(n)) & zext<8>((extract<8, 8>(rcx) | extract<8, 8>(n)) & ~(extract<8, 8>(rcx) & extract<8, 8>(n)) == 0xa5)) != 0",
            &opts,
        )
        .unwrap();
    let sel_long = cx.select(g_long, k, r13).unwrap();
    let mut a_short = crate::Assumptions::new();
    a_short.assume_false(&mut cx, g_short).unwrap();
    assert_eq!(respell(&mut cx, sel_long, &a_short, &cfg).unwrap(), r13);

    // 3. Pass C: sibling `select` guard unification inside `#ROOT` (no external assumptions!).
    let rhs = cx.select(g_short, k, r13).unwrap();
    let eq_sib = cx.eq(sel_long, rhs).unwrap();
    let empty = crate::Assumptions::new();
    let unified = respell(&mut cx, eq_sib, &empty, &cfg).unwrap();
    assert_eq!(
        cx.const_val(cx.id(unified).unwrap()),
        Some(BitVec::one(Width::W1)),
        "unifying sibling guards must fold `select(g_long, k, r13) == select(g_short, k, r13)` to true"
    );

    // 4. Soundness: IEEE-754 comparisons must NEVER be respelled (NaN breaks BV ordering worlds).
    let fa = cx.symbol("fa", Width::W32).unwrap();
    let fb = cx.symbol("fb", Width::W32).unwrap();
    let flt = cx
        .fp_cmp(crate::fp::FpFormat::F32, crate::fp::FpCmpOp::Lt, fa, fb)
        .unwrap();
    let fle = cx
        .fp_cmp(crate::fp::FpFormat::F32, crate::fp::FpCmpOp::Le, fb, fa)
        .unwrap();
    let fp_sel = cx.select(fle, k, r13).unwrap();
    let mut a_fp = crate::Assumptions::new();
    a_fp.assume_false(&mut cx, flt).unwrap();
    // `!(fa <f fb)` does NOT imply `fb <=f fa` when either operand is NaN!
    assert_eq!(respell(&mut cx, fp_sel, &a_fp, &cfg).unwrap(), fp_sel);
}

#[test]
fn affine_bits_decides_32bit_hash_guard_before_opaque_and_in_solver() {
    let mut cx = Context::new();
    let key = cx.symbol("key", Width::W32).unwrap();
    let off = cx
        .constant(&BitVec::from_u64(Width::W32, 0x1357_9bdf).unwrap())
        .unwrap();
    let v = cx.bin(crate::BinOp::Add, key, off).unwrap();
    let mut sum = cx
        .constant(&BitVec::from_u64(Width::W64, 0x55aa_1234).unwrap())
        .unwrap();
    let zero8 = cx.zero(Width::W8).unwrap();
    let one8 = cx.one(Width::W8).unwrap();
    let mut weights = [0u64; 32];
    for (i, w) in weights.iter_mut().enumerate() {
        *w = ((i as u64) + 1)
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .rotate_left((i as u32) * 7);
    }
    for j in 0..16usize {
        let bit = |cx: &mut Context, idx: usize| -> Expr {
            let ex = cx.extract(v, idx as u16, Width::W1).unwrap();
            let z = cx.zext(ex, Width::W8).unwrap();
            let a = cx.bin(crate::BinOp::And, z, one8).unwrap();
            cx.ne(a, zero8).unwrap()
        };
        let b0 = bit(&mut cx, 2 * j);
        let b1 = bit(&mut cx, 2 * j + 1);
        let t1 = weights[2 * j];
        let t2 = weights[2 * j + 1];
        let c0 = cx.zero(Width::W64).unwrap();
        let c1 = cx
            .constant(&BitVec::from_u64(Width::W64, t1).unwrap())
            .unwrap();
        let c2 = cx
            .constant(&BitVec::from_u64(Width::W64, t2).unwrap())
            .unwrap();
        let c3 = cx
            .constant(&BitVec::from_u64(Width::W64, t1.wrapping_add(t2)).unwrap())
            .unwrap();
        let hi = cx.select(b0, c3, c2).unwrap();
        let lo = cx.select(b0, c1, c0).unwrap();
        let term = cx.select(b1, hi, lo).unwrap();
        sum = cx.bin(crate::BinOp::Add, sum, term).unwrap();
    }

    // Secret key that satisfies `sum(key + off) == target`.
    let secret = 0xdead_beefu64;
    let v_sec = secret.wrapping_add(0x1357_9bdf) & 0xffff_ffff;
    let mut target_val = 0x55aa_1234u64;
    for (i, &w) in weights.iter().enumerate() {
        if (v_sec >> i) & 1 != 0 {
            target_val = target_val.wrapping_add(w);
        }
    }
    let target = cx
        .constant(&BitVec::from_u64(Width::W64, target_val).unwrap())
        .unwrap();
    let guard = cx.eq(sum, target).unwrap();

    // 1. Prover refutes `!guard` with the exact secret key (instead of returning Unknown::Opaque).
    let not_guard = cx.not(guard).unwrap();
    let cfg = Config::default().with_max_conflicts(200);
    let out = valid(&mut cx, not_guard, &cfg).unwrap();
    match out {
        Outcome::Refuted(model) => {
            let kv = model
                .iter()
                .find(|(k, _)| *k == SymbolKey::Str("key".into()))
                .expect("key in model")
                .1
                .to_u64()
                .unwrap();
            assert_eq!(kv, secret);
        }
        other => panic!("expected Refuted(key=0x{secret:x}), got {other:?}"),
    }

    // 2. Prover proves `!bad_guard` for an unreachable target constant.
    let bad_target = cx
        .constant(&BitVec::from_u64(Width::W64, target_val ^ 0xf0e1_d2c3_b4a5_9687).unwrap())
        .unwrap();
    let bad_guard = cx.eq(sum, bad_target).unwrap();
    let not_bad = cx.not(bad_guard).unwrap();
    let out_bad = valid(&mut cx, not_bad, &cfg).unwrap();
    assert!(
        matches!(out_bad, Outcome::Proved(None)),
        "expected Proved for unreachable 32-bit bit-table hash, got {out_bad:?}"
    );

    // 3. Solver decides SAT via DecidedBy::AffineBits with exact model!
    let mut solver = crate::solve::Solver::new(crate::solve::Config::default());
    solver.assert(&cx, guard).unwrap();
    assert_eq!(solver.check(&mut cx).unwrap(), crate::solve::Status::Sat);
    assert_eq!(
        solver.decided_by(),
        Some(crate::solve::DecidedBy::AffineBits)
    );
    let mv = solver
        .value(&mut cx, key)
        .unwrap()
        .expect("model")
        .to_u64()
        .unwrap();
    assert_eq!(mv, secret);
}

#[test]
fn sample_and_complete_values_certify_exact_value_set() {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let e = cx
        .parse(
            "select((x & 3) == 0, 0x10:64, select((x & 3) == 1, 0x20, 0x30))",
            &opts,
        )
        .unwrap();
    let mut a = crate::Assumptions::new();
    let bound = cx.parse("(x & 3) <=u 2", &opts).unwrap();
    a.assume_true(&mut cx, bound).unwrap();
    let ss = crate::sample::collect(
        &mut cx,
        &[e],
        Some(&a),
        &crate::sample::Config::default()
            .with_scope(crate::sample::Scope::Global)
            .with_moves(crate::sample::Moves::Always),
    )
    .unwrap();
    let vals = ss.values(&mut cx, e, 8).unwrap();
    assert_eq!(
        vals,
        vec![
            BitVec::from_u64(Width::W64, 0x10).unwrap(),
            BitVec::from_u64(Width::W64, 0x20).unwrap(),
            BitVec::from_u64(Width::W64, 0x30).unwrap(),
        ]
    );
    let out = complete_values(&mut cx, e, &vals, Some(&a), &Config::default()).unwrap();
    assert!(
        matches!(out, Outcome::Proved(_)),
        "expected Proved, got {out:?}"
    );
    // Dropping 0x30 makes `complete_values` refute it!
    let out_missing =
        complete_values(&mut cx, e, &vals[..2], Some(&a), &Config::default()).unwrap();
    assert!(
        matches!(out_missing, Outcome::Refuted(_)),
        "expected Refuted when missing 0x30, got {out_missing:?}"
    );
}

#[test]
fn udiv_urem_leading_zero_narrowing_matches_smtlib_total_semantics() {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let q = cx
        .parse("udiv(x & 0xffffffff, y & 0xffffffff)", &opts)
        .unwrap();
    let r = cx
        .parse("urem(x & 0xffffffff, y & 0xffffffff)", &opts)
        .unwrap();
    let q_id = cx.id(q).unwrap();
    let r_id = cx.id(r).unwrap();

    let mut b = Blaster::new(&mut cx, 200_000);
    let q_bits = b.blast(q_id).unwrap();
    let r_bits = b.blast(r_id).unwrap();
    let symbols = b.symbols.clone();
    let aig = core::mem::take(&mut b.g);
    drop(b);

    let keys: Vec<SymbolKey> = symbols
        .iter()
        .map(|&(s, _)| {
            let h = cx.handle(s);
            let id = cx.symbol_id(h).unwrap().unwrap();
            cx.symbol_key(id).unwrap().clone()
        })
        .collect();

    let cases: &[(u64, u64)] = &[
        (0, 0),
        (0x1234_5678_9abc_def0, 0),
        (0xffff_ffff, 0),
        (0, 1),
        (0xdead_beef, 1),
        (0xdead_beef_cafe_babe, 0x1234_5678_0000_0007),
        (0xffff_ffff, 0xffff_ffff),
    ];

    for &(xv, yv) in cases {
        let x_bv = BitVec::from_u64(Width::W64, xv).unwrap();
        let y_bv = BitVec::from_u64(Width::W64, yv).unwrap();
        let vals_all = aig.eval_all(|inp_idx| {
            let mut off = 0usize;
            for (k_idx, (_, bs)) in symbols.iter().enumerate() {
                if inp_idx < (off + bs.len()) as u32 {
                    let bit_i = inp_idx as usize - off;
                    let val = if keys[k_idx].to_string() == "x" {
                        xv
                    } else {
                        yv
                    };
                    return ((val >> bit_i) & 1) == 1;
                }
                off += bs.len();
            }
            false
        });
        let read_word = |bits: &[L]| -> u64 {
            let mut out = 0u64;
            for (i, &l) in bits.iter().enumerate() {
                if Aig::value(&vals_all, l) {
                    out |= 1u64 << i;
                }
            }
            out
        };
        let env = crate::FnEnv(|key: &SymbolKey, _| match key.to_string().as_str() {
            "x" => Some(x_bv),
            "y" => Some(y_bv),
            _ => None,
        });
        let expected = cx.eval(&[q, r], &env).unwrap();
        let expected_q = expected[0].to_u64().unwrap();
        let expected_r = expected[1].to_u64().unwrap();
        assert_eq!(
            read_word(&q_bits),
            expected_q,
            "udiv mismatch for ({xv:#x}, {yv:#x})"
        );
        assert_eq!(
            read_word(&r_bits),
            expected_r,
            "urem mismatch for ({xv:#x}, {yv:#x})"
        );
    }
}

#[test]
fn abstract_heavy_urem_proves_equivalent_spellings_and_never_falsely_refutes() {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let eq_guard = cx
        .parse("urem(zext<64>(trunc<32>(x)), y) == z", &opts)
        .unwrap();
    let goal = cx.parse("urem(x & 0xffffffff, y) == z", &opts).unwrap();
    let goal_id = cx.id(goal).unwrap();
    let eq_guard_id = cx.id(eq_guard).unwrap();

    let cfg = Config::default().with_simplify(false).with_max_nodes(5_000);
    // With concrete blasting, 64-bit urem exceeds max_nodes=5000, whereas
    // abstract_heavy proves eq_guard => goal cleanly without blowing max_nodes.
    let probe = super::try_bounded_sat_probe(
        &mut cx,
        goal_id,
        &[eq_guard_id],
        &cfg,
        None,
        true,
        5_000,
        2_048,
        32_768,
        false,
        false,
    )
    .unwrap();
    assert!(matches!(probe, Some(super::ProbeOutcome::Proved)));

    // A formula that holds only by concrete `urem` bound (`(x % y) <u y` for `y != 0`)
    // must never emit `Refuted` from the abstract probe, letting concrete SAT prove it.
    let b_nz = cx.parse("y != 0", &opts).unwrap();
    let lt_cond = cx.parse("urem(x, y) <u y", &opts).unwrap();
    let lt_id = cx.id(lt_cond).unwrap();
    let b_nz_id = cx.id(b_nz).unwrap();
    let spurious_check = super::try_bounded_sat_probe(
        &mut cx,
        lt_id,
        &[b_nz_id],
        &cfg,
        None,
        true,
        5_000,
        2_048,
        32_768,
        true,
        true,
    )
    .unwrap();
    assert!(
        spurious_check.is_none(),
        "abstract probe must never emit Refuted on abstract ops"
    );

    let concr_cfg = Config::default();
    let mut a_nz = crate::Assumptions::new();
    a_nz.assume_true(&mut cx, b_nz).unwrap();
    let concrete_out = valid_under(&mut cx, lt_cond, Some(&a_nz), &concr_cfg).unwrap();
    assert!(matches!(concrete_out, Outcome::Proved(_)));
}
