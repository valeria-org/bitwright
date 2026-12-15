use super::*;
use crate::{CmpOp, Facts, KnownBits, SRange, URange};

fn raw() -> Config {
    Config::default()
        .with_simplify(false)
        .with_samples(0)
        .with_certificate(true)
}

#[test]
fn masks_ranges_and_strides_are_exact_native_premises_with_original_models() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap();
    let facts = Facts::new(
        KnownBits::unknown(Width::W8),
        URange::strided(
            BitVec::from_u64(Width::W8, 13).unwrap(),
            BitVec::from_u64(Width::W8, 223).unwrap(),
            7,
        )
        .unwrap(),
        SRange::full(Width::W8),
    )
    .unwrap();
    let mut assumptions = Assumptions::new();
    assumptions.assume(&mut cx, x, facts).unwrap();
    let lo = cx.constant_u64(Width::W8, 13).unwrap();
    let delta = cx.sub(x, lo).unwrap();
    let seven = cx.constant_u64(Width::W8, 7).unwrap();
    let residue = cx.bin(BinOp::URem, delta, seven).unwrap();
    let zero = cx.zero(Width::W8).unwrap();
    let aligned = cx.eq(residue, zero).unwrap();
    let Outcome::Proved(Some(cert)) =
        valid_under(&mut cx, aligned, Some(&assumptions), &raw()).unwrap()
    else {
        panic!("the stride premise must remain exact");
    };
    cert.check().unwrap();

    let at_lo = cx.eq(x, lo).unwrap();
    let Outcome::Refuted(model) = valid_under(&mut cx, at_lo, Some(&assumptions), &raw()).unwrap()
    else {
        panic!("a strided interval is not a constant");
    };
    let value = cx.eval(&[x], &model[..]).unwrap()[0];
    assert!(facts.contains(&value));
    assert_ne!(value.to_u64(), Some(13));
    assert!(cx.eval(&[at_lo], &model[..]).unwrap()[0].is_zero());

    let bounded = cx.cmp(CmpOp::Ule, lo, x).unwrap();
    let Outcome::Refuted(model) = valid(&mut cx, bounded, &raw()).unwrap() else {
        panic!("withdrawing the scope must restore inputs below its lower bound");
    };
    assert!(cx.eval(&[bounded], &model[..]).unwrap()[0].is_zero());
    assert!(cx.declared_known(x).unwrap().is_none());
}

#[test]
fn wide_masks_and_signed_crossings_certify_without_becoming_global_declarations() {
    for bits in [8, 64, 65, 129, 512] {
        let width = Width::new(bits).unwrap();
        let mut cx = Context::new();
        let x = cx.symbol("x", width).unwrap();
        let mask = BitVec::wrapping_from_u64(width, 0x05);
        let ones = BitVec::wrapping_from_u64(width, 0x01);
        let known = KnownBits::new(BitVec::wrapping_from_u64(width, 0x04), ones).unwrap();
        let mut assumptions = Assumptions::new();
        assumptions
            .assume(&mut cx, x, Facts::from_known(known))
            .unwrap();
        let mask = cx.constant(&mask).unwrap();
        let ones = cx.constant(&ones).unwrap();
        let masked = cx.and(x, mask).unwrap();
        let claim = cx.eq(masked, ones).unwrap();
        let Outcome::Proved(Some(cert)) =
            valid_under(&mut cx, claim, Some(&assumptions), &raw()).unwrap()
        else {
            panic!("a partial mask is a valid scoped constraint at width {bits}");
        };
        cert.check().unwrap();
        let Outcome::Refuted(model) = valid(&mut cx, claim, &raw()).unwrap() else {
            panic!("an assumed mask is not a global declaration");
        };
        assert!(cx.eval(&[claim], &model[..]).unwrap()[0].is_zero());

        let facts = Facts::new(
            KnownBits::unknown(width),
            URange::full(width),
            SRange::new(
                BitVec::wrapping_from_i128(width, -20),
                BitVec::wrapping_from_i128(width, 20),
            )
            .unwrap(),
        )
        .unwrap();
        let mut signed = Assumptions::new();
        signed.assume(&mut cx, x, facts).unwrap();
        let lo = cx
            .constant(&BitVec::wrapping_from_i128(width, -20))
            .unwrap();
        let hi = cx.constant(&BitVec::wrapping_from_i128(width, 20)).unwrap();
        let lower = cx.cmp(CmpOp::Sle, lo, x).unwrap();
        let upper = cx.cmp(CmpOp::Sle, x, hi).unwrap();
        let claim = cx.and(lower, upper).unwrap();
        let Outcome::Proved(Some(cert)) =
            valid_under(&mut cx, claim, Some(&signed), &raw()).unwrap()
        else {
            panic!("the signed interval must retain both sides of zero");
        };
        cert.check().unwrap();
        assert!(cx.declared_known(x).unwrap().is_none());
    }
}

#[test]
fn partial_constraints_on_expressions_and_contradictory_scopes_remain_exact() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap();
    let one = cx.one(Width::W8).unwrap();
    let shifted = cx.add(x, one).unwrap();
    let known = KnownBits::new(
        BitVec::from_u64(Width::W8, 1).unwrap(),
        BitVec::zero(Width::W8),
    )
    .unwrap();
    let mut assumptions = Assumptions::new();
    assumptions
        .assume(&mut cx, shifted, Facts::from_known(known))
        .unwrap();
    let low = cx.and(x, one).unwrap();
    let odd = cx.eq(low, one).unwrap();
    let Outcome::Proved(Some(cert)) =
        valid_under(&mut cx, odd, Some(&assumptions), &raw()).unwrap()
    else {
        panic!("an expression constraint must refer to that expression's value");
    };
    cert.check().unwrap();
    let mut contradiction = Assumptions::new();
    contradiction
        .assume(&mut cx, x, Facts::from_known(known))
        .unwrap();
    let opposite = KnownBits::new(
        BitVec::zero(Width::W8),
        BitVec::from_u64(Width::W8, 1).unwrap(),
    )
    .unwrap();
    contradiction
        .assume(&mut cx, x, Facts::from_known(opposite))
        .unwrap();
    let falsehood = cx.zero(Width::W1).unwrap();
    let Outcome::Proved(Some(cert)) =
        valid_under(&mut cx, falsehood, Some(&contradiction), &raw()).unwrap()
    else {
        panic!("contradictory original premises must be vacuous");
    };
    cert.check().unwrap();
}

#[test]
fn raw_scoped_word_masks_reduce_only_the_current_sampling_domain() {
    for spelling in [0, 1, 2] {
        let mut cx = Context::new();
        let source = cx.symbol("x", Width::W64).unwrap();
        let low = cx.extract(source, 0, Width::W32).unwrap();
        let high = cx.extract(source, 32, Width::W32).unwrap();
        let subject = if spelling == 0 {
            source
        } else {
            let joined = cx.concat(high, low).unwrap();
            if spelling == 1 {
                joined
            } else {
                cx.not(joined).unwrap()
            }
        };
        let known = KnownBits::new(
            BitVec::from_u64(Width::W64, u64::MAX ^ 3).unwrap(),
            BitVec::zero(Width::W64),
        )
        .unwrap();
        let facts = Facts::from_known(known);
        let mut assumptions = Assumptions::new();
        assumptions.assume(&mut cx, subject, facts).unwrap();
        let three = cx.constant_u64(Width::W64, 3).unwrap();
        let goal = cx.cmp(CmpOp::Ule, subject, three).unwrap();
        let cfg = Config::default()
            .with_simplify(false)
            .with_word_sampling(true)
            .with_sample_mode(SampleMode::Small)
            .with_samples(64)
            .with_max_nodes(0);
        let question = Question::valid_under(&mut cx, goal, Some(&assumptions), &cfg).unwrap();
        assert!(matches!(question.outcome(), Some(Outcome::Proved(None))));
        assert_eq!(question.stats().nodes, 0);
        assert!(question.stats().samples <= 64);
        let zero = cx.zero(Width::W64).unwrap();
        let false_goal = cx.eq(subject, zero).unwrap();
        let question =
            Question::valid_under(&mut cx, false_goal, Some(&assumptions), &cfg).unwrap();
        let Some(Outcome::Refuted(model)) = question.outcome() else {
            panic!("the bounded scope has nonzero values");
        };
        let value = cx.eval(&[subject], &model[..]).unwrap()[0];
        assert!(facts.contains(&value));
        assert!(!value.is_zero());
        let unrestricted = Question::valid(&mut cx, goal, &cfg).unwrap();
        assert!(!matches!(unrestricted.outcome(), Some(Outcome::Proved(_))));
        assert!(cx.declared_known(source).unwrap().is_none());
    }
}

#[test]
fn sampling_original_constraint_masks_preserves_overlapping_byte_sources() {
    let mut cx = Context::new();
    let bytes = (0..3)
        .map(|i| cx.symbol(format!("byte{i}"), Width::W8).unwrap())
        .collect::<Vec<_>>();
    let left = cx.concat(bytes[1], bytes[0]).unwrap();
    let right = cx.concat(bytes[2], bytes[1]).unwrap();
    let width = Width::W16;
    let unknown_low_two = Facts::from_known(
        KnownBits::new(
            BitVec::from_u64(width, 0xfffc).unwrap(),
            BitVec::zero(width),
        )
        .unwrap(),
    );
    let low_two_zero = Facts::from_known(
        KnownBits::new(
            BitVec::from_u64(width, 0xfcff).unwrap(),
            BitVec::zero(width),
        )
        .unwrap(),
    );
    let mut assumptions = Assumptions::new();
    assumptions.assume(&mut cx, left, unknown_low_two).unwrap();
    assumptions.assume(&mut cx, right, low_two_zero).unwrap();
    let key = cx.constant_u64(width, 0x303).unwrap();
    let combined = cx.or(left, right).unwrap();
    let goal = cx.cmp(CmpOp::Ule, combined, key).unwrap();
    let cfg = Config::default()
        .with_simplify(false)
        .with_word_sampling(true)
        .with_sample_mode(SampleMode::Small)
        .with_samples(64)
        .with_max_nodes(0);
    let q = Question::valid_under(&mut cx, goal, Some(&assumptions), &cfg).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
    assert_eq!(q.stats().nodes, 0);
    let zero = cx.zero(width).unwrap();
    let false_goal = cx.eq(combined, zero).unwrap();
    let q = Question::valid_under(&mut cx, false_goal, Some(&assumptions), &cfg).unwrap();
    let Some(Outcome::Refuted(model)) = q.outcome() else {
        panic!("overlapping words have a real nonzero model");
    };
    let values = cx.eval(&[left, right, false_goal], &model[..]).unwrap();
    assert!(unknown_low_two.contains(&values[0]));
    assert!(low_two_zero.contains(&values[1]));
    assert_eq!(
        (values[0].to_u64().unwrap() >> 8) & 255,
        values[1].to_u64().unwrap() & 255
    );
    assert!(values[2].is_zero());
}

#[test]
fn scoped_sampling_keeps_late_refutations_and_certificates_on_the_original_path() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    let facts = Facts::from_known(
        KnownBits::new(
            BitVec::from_u64(Width::W64, u64::MAX ^ 255).unwrap(),
            BitVec::zero(Width::W64),
        )
        .unwrap(),
    );
    let mut assumptions = Assumptions::new();
    assumptions.assume(&mut cx, x, facts).unwrap();
    let max = cx.constant_u64(Width::W64, 255).unwrap();
    let almost = cx.cmp(CmpOp::Ult, x, max).unwrap();
    let cfg = Config::default()
        .with_simplify(false)
        .with_word_sampling(true)
        .with_sample_mode(SampleMode::Small)
        .with_samples(64)
        .with_max_nodes(0)
        .with_enumeration_work(0);
    let partial = Question::valid_under(&mut cx, almost, Some(&assumptions), &cfg).unwrap();
    assert!(matches!(partial.outcome(), Some(Outcome::Unknown(_))));
    let full =
        Question::valid_under(&mut cx, almost, Some(&assumptions), &cfg.with_samples(256)).unwrap();
    let Some(Outcome::Refuted(model)) = full.outcome() else {
        panic!("the last scoped input is a real refutation");
    };
    assert_eq!(cx.eval(&[x], &model[..]).unwrap()[0].to_u64(), Some(255));
    let bounded = cx.cmp(CmpOp::Ule, x, max).unwrap();
    let checked = Question::valid_under(
        &mut cx,
        bounded,
        Some(&assumptions),
        &cfg.with_samples(256).with_certificate(true),
    )
    .unwrap();
    assert!(matches!(checked.outcome(), Some(Outcome::Unknown(_))));
}

#[test]
fn scoped_sampling_reads_original_masks_after_global_declarations_are_withdrawn() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    cx.declare_known(x, KnownBits::constant(&BitVec::zero(Width::W64)))
        .unwrap();
    let facts = Facts::from_known(
        KnownBits::new(
            BitVec::from_u64(Width::W64, u64::MAX ^ 3).unwrap(),
            BitVec::zero(Width::W64),
        )
        .unwrap(),
    );
    let mut assumptions = Assumptions::new();
    assumptions.assume(&mut cx, x, facts).unwrap();
    cx.declare_known(x, KnownBits::unknown(Width::W64)).unwrap();
    let zero = cx.zero(Width::W64).unwrap();
    let goal = cx.eq(x, zero).unwrap();
    let cfg = Config::default()
        .with_simplify(false)
        .with_word_sampling(true)
        .with_sample_mode(SampleMode::Small)
        .with_samples(64)
        .with_max_nodes(0);
    let q = Question::valid_under(&mut cx, goal, Some(&assumptions), &cfg).unwrap();
    let Some(Outcome::Refuted(model)) = q.outcome() else {
        panic!("derived old declarations must not freeze the source");
    };
    let value = cx.eval(&[x], &model[..]).unwrap()[0];
    assert!(facts.contains(&value));
    assert!(!value.is_zero());
}

#[test]
fn simplification_does_not_reuse_propagated_bits_from_withdrawn_declarations() {
    for boolean_seed in [false, true] {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        cx.declare_known(
            x,
            KnownBits::new(
                BitVec::from_u64(Width::W8, 0x10).unwrap(),
                BitVec::zero(Width::W8),
            )
            .unwrap(),
        )
        .unwrap();
        let odd = Facts::from_known(
            KnownBits::new(
                BitVec::zero(Width::W8),
                BitVec::from_u64(Width::W8, 1).unwrap(),
            )
            .unwrap(),
        );
        let mut assumptions = Assumptions::new();
        if boolean_seed {
            let one = cx.one(Width::W8).unwrap();
            let low = cx.and(x, one).unwrap();
            let odd_predicate = cx.eq(low, one).unwrap();
            assumptions.assume_true(&mut cx, odd_predicate).unwrap();
        } else {
            assumptions.assume(&mut cx, x, odd).unwrap();
        }
        cx.declare_known(x, KnownBits::unknown(Width::W8)).unwrap();
        let high = cx.constant_u64(Width::W8, 0x10).unwrap();
        let masked = cx.and(x, high).unwrap();
        let zero = cx.zero(Width::W8).unwrap();
        let claim = cx.eq(masked, zero).unwrap();
        let cfg = Config::default()
            .with_word_sampling(true)
            .with_sample_mode(SampleMode::Small)
            .with_samples(256)
            .with_max_nodes(0);
        let q = Question::valid_under(&mut cx, claim, Some(&assumptions), &cfg).unwrap();
        let Some(Outcome::Refuted(model)) = q.outcome() else {
            panic!(
                "old globally zero bits must not become scoped theorems: {:?}",
                q.outcome()
            );
        };
        let value = cx.eval(&[x], &model[..]).unwrap()[0];
        assert!(odd.contains(&value));
        assert!(cx.eval(&[claim], &model[..]).unwrap()[0].is_zero());
        let current = cx.facts_under(x, &assumptions).unwrap().unwrap().0;
        assert!(current.contains(&BitVec::from_u64(Width::W8, 17).unwrap()));
    }
}

#[test]
fn lifted_equality_decides_shared_computations_before_blasting() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W16).unwrap();
    let y = cx.symbol("y", Width::W16).unwrap();
    let one = cx.one(Width::W16).unwrap();
    let polynomial = |cx: &mut Context, mut v| {
        for _ in 0..5 {
            let square = cx.mul(v, v).unwrap();
            v = cx.add(square, one).unwrap();
        }
        v
    };
    let a = polynomial(&mut cx, x);
    let b = polynomial(&mut cx, y);
    let alias = cx.eq(x, y).unwrap();
    let agree = cx.eq(a, b).unwrap();
    let odd_bit = cx.and(x, one).unwrap();
    let odd = cx.eq(odd_bit, one).unwrap();
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, odd).unwrap();
    let cfg = Config::default()
        .with_simplify_fuel(32)
        .with_max_nodes(256)
        .with_samples(0)
        .with_escalation(false)
        .with_sweeping(false)
        .with_opaque_checks(false)
        .with_max_conflicts(64)
        .with_max_propagations(1000);
    let both = cx.and(alias, agree).unwrap();
    let p = cx.un(UnOp::Not, both).unwrap();
    let Outcome::Refuted(m) = valid_under(&mut cx, p, Some(&scope), &cfg).unwrap() else {
        panic!("only the alias and original premise need a circuit");
    };
    let values = cx.eval(&[odd, alias, p], &m[..]).unwrap();
    assert!(!values[0].is_zero() && !values[1].is_zero() && values[2].is_zero());

    let different = cx.un(UnOp::Not, agree).unwrap();
    let bad = cx.and(alias, different).unwrap();
    let implication = cx.un(UnOp::Not, bad).unwrap();
    let q = Question::valid_under(&mut cx, implication, Some(&scope), &cfg).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
    assert_eq!(q.stats().nodes, 0);

    // The same premise supplied by the caller rather than as a conjunct.
    scope.assume_true(&mut cx, alias).unwrap();
    let q = Question::valid_under(&mut cx, agree, Some(&scope), &cfg).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
    assert_eq!(q.stats().nodes, 0);
}

#[test]
fn scoped_congruence_respects_immediates_and_shared_work_cap() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W16).unwrap();
    let y = cx.symbol("y", Width::W16).unwrap();
    let mut scope = Assumptions::new();
    let eq = cx.eq(x, y).unwrap();
    scope.assume_true(&mut cx, eq).unwrap();
    let lo = cx.extract(x, 0, Width::W8).unwrap();
    let hi = cx.extract(y, 8, Width::W8).unwrap();
    let wrong = cx.eq(lo, hi).unwrap();
    let also_lo = cx.extract(y, 0, Width::W8).unwrap();
    let same = cx.eq(lo, also_lo).unwrap();
    let wrong = cx.id(wrong).unwrap();
    let same = cx.id(same).unwrap();
    let mut units = vec![wrong, same];
    let mut fuel = crate::engine::Allowance::new(crate::engine::Budget::fuel(1).with_pass_work(8));
    assert!(split::prune_congruent(&cx, &scope, &mut units, &mut fuel));
    assert_eq!(units, [wrong, same]);
    assert_eq!(fuel.spent().pass_work, 1);
    let mut fuel = crate::engine::Allowance::new(crate::engine::Budget::fuel(4));
    assert!(split::prune_congruent(&cx, &scope, &mut units, &mut fuel));
    assert_eq!(units, [wrong]);
}

#[test]
fn lone_guarded_word_keeps_compound_siblings_on_the_joint_path() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap();
    let flag = cx.symbol("flag", Width::W1).unwrap();
    let mut v = x;
    for _ in 0..18 {
        let square = cx.mul(v, v).unwrap();
        v = cx.add(square, x).unwrap();
    }
    let zero = cx.zero(Width::W8).unwrap();
    let hit = cx.eq(v, zero).unwrap();
    let g = flag.index();
    let h = hit.index();
    assert_eq!(
        lone_guarded_word(&cx, &[g, h, h]),
        Some(GuardedWord::OperandFirst)
    );
    assert_eq!(lone_guarded_word(&cx, &[h]), None);
    let other = cx.extract(v, 2, Width::W1).unwrap();
    assert_eq!(lone_guarded_word(&cx, &[g, h, other.index()]), None);

    let guarded = cx.and(flag, hit).unwrap();
    let claim = cx.not(guarded).unwrap();
    for escalation in [false, true] {
        let cfg = Config::default()
            .with_samples(0)
            .with_escalation(escalation);
        let Outcome::Refuted(model) = valid(&mut cx, claim, &cfg).unwrap() else {
            panic!("zero and a set flag refute the guarded comparison");
        };
        assert!(cx.eval(&[claim], &model[..]).unwrap()[0].is_zero());
    }
}

#[test]
fn a_guarded_bit_uses_the_lifted_input_bound_before_spending_its_fuel() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap();
    let y = cx.symbol("y", Width::W8).unwrap();
    let payload = cx.symbol("payload", Width::W8).unwrap();
    let mut costly = x;
    for _ in 0..18 {
        let square = cx.mul(costly, costly).unwrap();
        costly = cx.add(square, x).unwrap();
    }
    let nine = cx.constant_u64(Width::W8, 9).unwrap();
    let four = cx.constant_u64(Width::W8, 4).unwrap();
    let bound = cx.cmp(CmpOp::Ult, y, nine).unwrap();
    let word = cx.select(bound, payload, costly).unwrap();
    let bit = cx.and(word, four).unwrap();
    let set = cx.eq(bit, four).unwrap();
    let clear = cx.not(set).unwrap();
    let known = cx.eq(payload, four).unwrap();
    let guards = cx.and(known, bound).unwrap();
    let bad = cx.and(guards, clear).unwrap();
    let claim = cx.not(bad).unwrap();
    let cfg = Config::default()
        .with_samples(0)
        .with_escalation(false)
        .with_simplify_fuel(256)
        .with_max_nodes(0);
    let q = Question::valid(&mut cx, claim, &cfg).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
    assert!(q.stats().simplification.decided);

    let neighbor = cx.and(guards, set).unwrap();
    let false_claim = cx.not(neighbor).unwrap();
    let Outcome::Refuted(model) = valid(&mut cx, false_claim, &cfg.with_max_nodes(4096)).unwrap()
    else {
        panic!("the guards are feasible and force the selected bit");
    };
    assert!(cx.eval(&[false_claim], &model[..]).unwrap()[0].is_zero());
}

#[test]
fn a_completed_word_trial_does_not_rewalk_the_original_comparison() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W32).unwrap();
    let y = cx.symbol("y", Width::W32).unwrap();
    let two = cx.constant_u64(Width::W32, 2).unwrap();
    let mut word = x;
    for _ in 0..20 {
        // A deep, shared expansion of x + 20*y.
        let bits = cx.xor(word, y).unwrap();
        let both = cx.and(word, y).unwrap();
        let carry = cx.mul(two, both).unwrap();
        word = cx.add(bits, carry).unwrap();
    }
    let k = cx.constant_u64(Width::W32, 17).unwrap();
    let claim = cx.eq(word, k).unwrap();
    let cfg = Config::default().with_simplify_fuel(16384).with_samples(0);
    let mut q = Question::valid(&mut cx, claim, &cfg).unwrap();
    // The completed word and its comparison cost under 2k; walking the original
    // comparison a second time costs over 18k. Leave headroom for pass changes.
    assert!(q.stats().simplification.spent.pass_work < 8192);
    let Outcome::Refuted(model) = q.solve(&mut cx, cfg.limits()).unwrap() else {
        panic!("this word is not always 17");
    };
    assert!(cx.eval(&[claim], &model[..]).unwrap()[0].is_zero());
}

#[test]
fn selected_word_comparisons_keep_width_and_guard_polarity() {
    let mut cx = Context::new();
    let w = Width::new(129).unwrap();
    let g = cx.symbol("g", Width::W1).unwrap();
    let ng = cx.not(g).unwrap();
    let high = cx
        .constant(&BitVec::from_limbs(w, &[0, 0, 1]).unwrap())
        .unwrap();
    let zero = cx.zero(w).unwrap();
    let s = cx.select(g, zero, high).unwrap();
    let inverted = cx.not(s).unwrap();
    let masked = cx.and(inverted, high).unwrap();
    let x = cx.symbol("x", w).unwrap();
    let y = cx.symbol("y", w).unwrap();
    let shared = cx.select(g, y, x).unwrap();
    for (op, guard) in [(CmpOp::Eq, g), (CmpOp::Ne, ng)] {
        let test = cx.cmp(op, masked, high).unwrap();
        assert_eq!(
            split::selected_comparison(&mut cx, test.index()).unwrap(),
            Some(guard.index())
        );
        let test = cx.cmp(op, shared, x).unwrap();
        let rest = cx.cmp(op, y, x).unwrap();
        let expected = if op == CmpOp::Eq {
            cx.or(ng, rest)
        } else {
            cx.and(g, rest)
        }
        .unwrap();
        assert_eq!(
            split::selected_comparison(&mut cx, test.index()).unwrap(),
            Some(expected.index())
        );
    }
}

#[test]
fn empty_scope_uses_the_same_word_trial_and_deadline() {
    use crate::engine::{Clock, Deadline};
    use std::cell::Cell;

    struct Ticks(Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            let at = self.0.get();
            self.0.set(at + 1);
            at
        }
    }

    let cfg = Config::default()
        .with_samples(0)
        .with_enumeration_work(0)
        .with_algebra_work(0)
        .with_simplify_fuel(32768)
        .with_max_nodes(1)
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_escalation(false);
    let scope = Assumptions::new();
    let attempt = |scope: Option<&Assumptions>, limit| {
        let mut cx = Context::new();
        let p = cx
            .parse(
                "(popcnt(x & y) == popcnt(x | y)) == (x == y)",
                &ParseOptions::width(Width::W32),
            )
            .unwrap();
        let clock = Ticks(Cell::new(0));
        let env = Env {
            deadline: Some(Deadline::new(&clock, limit).with_check_every(1)),
            ..Env::process()
        };
        let q = Question::build(&mut cx, p, scope, &[], &cfg, env).unwrap();
        let cost = q.stats().simplification;
        assert_eq!(cost.spent, cost.spent.min(&cfg.simplify_budget));
        let proved = match q.outcome() {
            Some(Outcome::Proved(None)) => true,
            Some(Outcome::Unknown(Unknown::Deadline)) => false,
            other => panic!("unexpected word outcome {other:?}"),
        };
        assert_eq!(proved, clock.0.get() <= limit);
        (proved, cost.spent, clock.0.get())
    };
    for limit in [0, 1, 2, 4, 8, 32, u64::MAX] {
        let bare = attempt(None, limit);
        assert_eq!(bare, attempt(Some(&scope), limit));
        if limit == u64::MAX {
            assert!(bare.0);
        }
    }
}

#[test]
fn a_scoped_word_theorem_does_not_transfer_to_an_empty_scope() {
    let mut cx = Context::new();
    let options = ParseOptions::width(Width::W4);
    let odd = cx.parse("trunc<1>(z)", &options).unwrap();
    let claim = cx
        .parse("(x*(x+z)==y*(y+z)) == ((x==y)|(x+y==-z))", &options)
        .unwrap();
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, odd).unwrap();
    let empty = Assumptions::new();
    let cfg = Config::default().with_simplify_fuel(32768);
    for scoped in [true, false, true, false] {
        let a = if scoped { &scope } else { &empty };
        let mut q = Question::valid_under(&mut cx, claim, Some(a), &cfg).unwrap();
        match q.solve(&mut cx, cfg.limits()).unwrap() {
            Outcome::Proved(_) if scoped => {}
            Outcome::Refuted(m) if !scoped => {
                let v = cx.eval(&[claim, odd], &m[..]).unwrap();
                assert!(v[0].is_zero() && v[1].is_zero());
            }
            other => panic!("unexpected result with scoped={scoped}: {other:?}"),
        }
    }
}
