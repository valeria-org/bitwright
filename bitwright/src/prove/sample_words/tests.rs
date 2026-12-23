use super::*;
use crate::prove::{Limits, Outcome, Question};
use crate::testutil::{Gen, Rng, ref_bin};
use bitwright_ref as reference;

#[test]
fn products_on_the_same_low_bits_need_a_joint_solution() {
    let mut cx = Context::new();
    for cube in [1, 27] {
        let goal = cx
            .parse(
                &format!("let v = trunc<5>(x:64); ~((v*v == 9) & (v*v*v == {cube}) & (y:64 != 0))"),
                &crate::ParseOptions::default(),
            )
            .unwrap();
        let possible = (0u64..32).any(|x| x * x % 32 == 9 && x * x * x % 32 == cube);
        let trial = try_sample_post_simplify(
            &mut cx,
            goal.index(),
            &[],
            None,
            &Config::default().with_samples(64),
        )
        .unwrap();
        if possible {
            let model = trial.model.expect("shared low bits satisfy both products");
            assert!(cx.eval(&[goal], &model[..]).unwrap()[0].is_zero());
        } else {
            assert!(trial.complete && trial.model.is_none());
            let limited = try_sample_post_simplify(
                &mut cx,
                goal.index(),
                &[],
                None,
                &Config::default().with_samples(1),
            )
            .unwrap();
            assert!(!limited.complete && limited.model.is_none());
        }
    }
}

#[test]
fn a_leaf_samples_its_path_within_node_and_cone_credit() {
    let mut cx = Context::new();
    let opts = crate::ParseOptions::default();
    let leaf = cx.parse("y:64 == 0", &opts).unwrap();
    let path = cx
        .parse("let low = trunc<7>(x:64); low * low == 25", &opts)
        .unwrap();
    let constraint = cx.parse("trunc<1>(y:64) != 0", &opts).unwrap();
    let scope = [constraint.index(), path.index()];
    let cfg = Config::default().with_samples(64);
    assert!(try_sample_with_limit(&mut cx, leaf.index(), &scope, None, &cfg, 2, 4096).is_none());
    let p = Program::compile(&mut cx, leaf.index(), &scope, None).unwrap();
    let path_term = [(p.constraints[1], true)];
    assert!(analyze_small_cones(&p, &path_term, 1).1.is_empty());
    assert!(!analyze_small_cones(&p, &path_term, 4096).1.is_empty());
    let model = try_sample_with_limit(&mut cx, leaf.index(), &scope, None, &cfg, 32, 4096)
        .unwrap()
        .model
        .unwrap();
    let values = cx.eval(&[leaf, path, constraint], &model[..]).unwrap();
    assert!(values[0].is_zero() && !values[1].is_zero() && !values[2].is_zero());
}

#[test]
fn single_word_sampling_finds_both_signed_wrap_boundaries() {
    let mut cx = Context::new();
    for predicate in ["x:64 <=s x + 1", "x:64 - 1 <=s x"] {
        let root = cx
            .parse(predicate, &crate::ParseOptions::default())
            .unwrap();
        let cfg = Config::default().with_samples(64);
        let trial = try_sample(&mut cx, root.index(), &[], None, &cfg).unwrap();
        let model = trial.model.expect("a signed wrap has one counterexample");
        assert_eq!(
            cx.eval(&[root], &model[..]).unwrap(),
            [BitVec::from_bool(false)]
        );
    }
}

#[test]
fn signed_wrap_in_a_selected_payload_has_a_witness_in_one_batch() {
    let mut cx = Context::new();
    let root = cx
        .parse(
            "let %0 = select(tag:64 != 0x7fffffffffffffff, x:64, 0); %0 <=s %0 + 1",
            &crate::ParseOptions::default(),
        )
        .unwrap();
    let trial = try_sample(
        &mut cx,
        root.index(),
        &[],
        None,
        &Config::default().with_samples(64),
    )
    .unwrap();
    assert_eq!(trial.samples, 64);
    let model = trial.model.expect("wrap in the selected arm");
    assert!(cx.eval(&[root], &model[..]).unwrap()[0].is_zero());
}

/// The word sampler alone: no enumeration of small domains, which would decide first.
fn ordered_config(mode: SampleMode, samples: u32) -> Config {
    Config::default()
        .with_simplify(false)
        .with_word_sampling(true)
        .with_sample_mode(mode)
        .with_samples(samples)
        .with_max_nodes(0)
        .with_enumeration_work(0)
}

#[test]
fn rare_guard_witness_respects_scoped_facts_before_building_the_circuit() {
    let mut cx = Context::new();
    let x = cx.symbol("tag", Width::W64).unwrap();
    let y = cx.symbol("payload", Width::W64).unwrap();
    let label = cx.constant_u64(Width::W64, 0xa283_fc03_19b7_6d11).unwrap();
    let guard = cx.eq(x, label).unwrap();
    let mut mixed = y;
    for i in 1..80 {
        let k = cx.constant_u64(Width::W64, i).unwrap();
        mixed = cx.xor(mixed, k).unwrap();
        mixed = cx.add(mixed, x).unwrap();
    }
    let zero = cx.zero(Width::W64).unwrap();
    let claim = cx.eq(mixed, zero).unwrap();
    let mut facts = Assumptions::new();
    facts.assume_true(&mut cx, guard).unwrap();
    let cfg = Config::default().with_samples(128).with_max_nodes(0);
    let q = Question::valid_under(&mut cx, claim, Some(&facts), &cfg).unwrap();
    let Some(Outcome::Refuted(model)) = q.outcome() else {
        panic!("no guarded witness")
    };
    assert_eq!(
        cx.eval(&[guard, claim], &model[..]).unwrap(),
        [BitVec::from_bool(true), BitVec::from_bool(false)]
    );
    assert!(!q.stats().simplification.ran);
    assert!(q.stats().samples <= 64);
}

#[test]
fn computed_interval_uses_a_scoped_batch_without_taking_the_last_circuit_batch() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W16).unwrap();
    let rot = cx.constant_u64(Width::W16, 5).unwrap();
    let mut word = x;
    for i in 1..64 {
        let k = cx.constant_u64(Width::W16, i).unwrap();
        word = cx.bin(BinOp::RotL, word, rot).unwrap();
        word = cx.xor(word, x).unwrap();
        word = cx.add(word, k).unwrap();
    }
    // At the legal point x = 0xd341 this word is 19314. Neither interval
    // endpoint is a label to assign to x.
    let lo = cx.constant_u64(Width::W16, 19313).unwrap();
    let hi = cx.constant_u64(Width::W16, 19315).unwrap();
    let lower = cx.cmp(CmpOp::Ult, lo, word).unwrap();
    let upper = cx.cmp(CmpOp::Ult, word, hi).unwrap();
    let inside = cx.and(lower, upper).unwrap();
    let claim = cx.not(inside).unwrap();
    let odd = cx.bit(x, 0).unwrap();
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, odd).unwrap();
    let cfg = Config::default().with_samples(128).with_max_nodes(0);
    let q = Question::valid_under(&mut cx, claim, Some(&scope), &cfg).unwrap();
    assert!(q.stats().simplification.ran);
    // Within this strict interval the computed word can only equal 19314.
    // A bit-test scope admits the same early batch without an interval spine.
    let middle = cx.constant_u64(Width::W16, 19314).unwrap();
    let differs = cx.cmp(CmpOp::Ne, word, middle).unwrap();
    for claim in [claim, differs] {
        let q =
            Question::valid_under(&mut cx, claim, Some(&scope), &cfg.with_samples(192)).unwrap();
        let Some(Outcome::Refuted(model)) = q.outcome() else {
            panic!("expected an in-range odd witness");
        };
        assert_eq!(
            cx.eval(&[odd, inside], &model[..]).unwrap(),
            [BitVec::from_bool(true), BitVec::from_bool(true)]
        );
        assert!(!q.stats().simplification.ran);
        assert_eq!(q.stats().samples, 128);
    }
}

#[test]
fn small_selected_word_has_a_witness_away_from_its_fallback() {
    let mut cx = Context::new();
    let claim = cx.parse(
        "select((a:64 == 0x1234567000) & (b:64 == 0x7654321000), data:64, fallback:64) == fallback",
        &crate::ParseOptions::default(),
    ).unwrap();
    let cfg = Config::default().with_samples(128).with_max_nodes(0);
    let q = Question::valid(&mut cx, claim, &cfg).unwrap();
    let Some(Outcome::Refuted(model)) = q.outcome() else {
        panic!("lost rare select arm")
    };
    assert_eq!(
        cx.eval(&[claim], &model[..]).unwrap(),
        [BitVec::from_bool(false)]
    );
}

#[test]
fn compact_guard_repairs_an_equality_to_a_computed_word() {
    let mut cx = Context::new();
    let claim = cx
        .parse(
            "~((tag:64 == ((data:64 ^ 0x91e2f01084dd938b) + 17)) & extract<20, 1>(data))",
            &crate::ParseOptions::default(),
        )
        .unwrap();
    let (tested, Some(model)) = guard_samples(&mut cx, claim.index(), 64).unwrap() else {
        panic!("could not match the computed word");
    };
    assert!(tested <= 64);
    assert_eq!(
        cx.eval(&[claim], &model[..]).unwrap(),
        [BitVec::from_bool(false)]
    );
}

#[test]
fn low_even_product_repair_does_not_constrain_the_free_high_bits() {
    let mut cx = Context::new();
    // The mask forces ones above the 24 bits observed by the product.
    // Multiplication on either side of a truncation still acts modulo 2^24.
    let claim = cx.parse(
        "~((trunc<32>((x:64 | 0xff000000) * 0xadf30371a575ff37) * 0x371b5100 == 0x53a28700) & (key:64 == 0x9f7b3571))",
        &crate::ParseOptions::default(),
    ).unwrap();
    let (tested, Some(model)) = guard_samples(&mut cx, claim.index(), 64).unwrap() else {
        panic!("could not match the product residue");
    };
    assert!(tested <= 64);
    assert_eq!(
        cx.eval(&[claim], &model[..]).unwrap(),
        [BitVec::from_bool(false)]
    );
}

#[test]
fn xor_labels_share_their_anchor_in_a_single_sample() {
    let mut cx = Context::new();
    let claim = cx
        .parse(
            "~(((a:64 ^ b:64) + 77 == 0) & (c:64 ^ d:64 == 29) & (b ^ d == 123) \
                & ((u:64 ^ v:64 ^ 97 | u ^ w:64 ^ 81) == 0) & (v ^ q:64 == 35))",
            &crate::ParseOptions::default(),
        )
        .unwrap();
    let (tested, model) = guard_samples(&mut cx, claim.index(), 64).unwrap();
    assert!(tested <= 64);
    let witness = model.expect("both XOR components should be satisfied");
    assert!(cx.eval(&[claim], &witness[..]).unwrap()[0].is_zero());
}

#[test]
fn contradictory_xor_cycle_cannot_be_a_counterexample() {
    let mut cx = Context::new();
    let claim = cx
        .parse(
            "~((x:64 ^ y:64 == 10) & (y ^ z:64 == 15) & (x ^ z == 4))",
            &crate::ParseOptions::default(),
        )
        .unwrap();
    let (tested, model) = guard_samples(&mut cx, claim.index(), 64).unwrap();
    assert_eq!(tested, 64);
    assert!(model.is_none());
}

#[test]
fn unreachable_product_residue_is_only_a_sampling_miss() {
    let mut cx = Context::new();
    let claim = cx
        .parse(
            "~((x:32 * 12 == 2) & (key:32 == 7321))",
            &crate::ParseOptions::default(),
        )
        .unwrap();
    let (tested, model) = guard_samples(&mut cx, claim.index(), 64).unwrap();
    assert_eq!(tested, 64);
    assert!(model.is_none());
}

fn large_selector(cx: &mut Context, tag: crate::Expr) -> crate::Expr {
    let mut hash = tag;
    for i in 1..80 {
        let k = cx.constant_u64(Width::W64, i).unwrap();
        hash = cx.xor(hash, k).unwrap();
        hash = cx.add(hash, tag).unwrap();
    }
    cx.bit(hash, 13).unwrap()
}

#[test]
fn ordinary_payload_lanes_leave_a_circuit_batch_on_a_miss() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    let y = cx.symbol("y", Width::W64).unwrap();
    let guard = large_selector(&mut cx, x);
    let sum = cx.add(x, y).unwrap();
    let carry = cx.and(x, y).unwrap();
    let twice = cx.add(carry, carry).unwrap();
    let half = cx.xor(x, y).unwrap();
    let expanded = cx.add(half, twice).unwrap();
    let selected = cx.select(guard, expanded, sum).unwrap();
    let claim = cx.eq(selected, sum).unwrap();
    for (budget, samples) in [(128, 64), (192, 128)] {
        let (used, model) = guard_samples(&mut cx, claim.index(), budget).unwrap();
        assert_eq!(used, samples);
        assert!(model.is_none());
    }
}

#[test]
fn large_guard_batch_includes_signed_endpoints() {
    let mut cx = Context::new();
    let tag = cx.symbol("tag", Width::W64).unwrap();
    let x = cx.symbol("x", Width::W64).unwrap();
    let y = cx.symbol("y", Width::W64).unwrap();
    let guard = large_selector(&mut cx, tag);
    let word = cx.select(guard, x, y).unwrap();
    let one = cx.constant_u64(Width::W64, 1).unwrap();
    let before = cx.sub(word, one).unwrap();
    let after = cx.add(word, one).unwrap();
    for (lo, hi) in [(before, word), (word, after)] {
        let root = cx.cmp(CmpOp::Sle, lo, hi).unwrap();
        let (lanes, witness) = guard_samples(&mut cx, root.index(), 64).unwrap();
        assert!(lanes <= 6);
        let model = witness.expect("signed wrap at selected word's endpoint");
        assert!(cx.eval(&[root], &model[..]).unwrap()[0].is_zero());
    }
}

#[test]
fn masked_offset_guard_repairs_the_selected_word_in_the_existing_batch() {
    let mut cx = Context::new();
    let tag = cx.symbol("tag", Width::W64).unwrap();
    let left = cx.symbol("left", Width::W64).unwrap();
    let right = cx.symbol("right", Width::W64).unwrap();
    // Forcing an input of the selector instead of the selected word cannot solve
    // the masked comparison.
    let selector = large_selector(&mut cx, tag);
    let word = cx.select(selector, left, right).unwrap();
    let offset = cx.constant_u64(Width::W64, 0x7ab3_0239_ffff_ef11).unwrap();
    let biased = cx.add(word, offset).unwrap();
    let slice = cx.extract(biased, 17, Width::W32).unwrap();
    let extended = cx.zext(slice, Width::W64).unwrap();
    let mask = cx.constant_u64(Width::W64, 0xebf5_bdbf).unwrap();
    let masked = cx.and(extended, mask).unwrap();
    let label = cx.constant_u64(Width::W64, 0x8351_319a).unwrap();
    let claim = cx.ne(masked, label).unwrap();

    let (lanes, Some(model)) = guard_samples(&mut cx, claim.index(), 64).unwrap() else {
        panic!("masked selector lost its witness");
    };
    assert!(lanes <= 9);
    assert_eq!(
        cx.eval(&[masked], &model[..]).unwrap()[0].to_u64(),
        Some(0x8351_319a)
    );
}

#[test]
fn interval_witness_can_repair_an_addend_hidden_by_boolean_arithmetic() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    let y = cx.symbol("y", Width::W64).unwrap();
    let sel = large_selector(&mut cx, x);
    let part = cx.select(sel, x, y).unwrap();
    let shared = cx.and(x, part).unwrap();
    let either = cx.or(x, part).unwrap();
    let sum = cx.add(shared, either).unwrap();
    let k = cx.constant_u64(Width::W64, 0x8254_ab92_9324_5011).unwrap();
    let end = cx.constant_u64(Width::W64, 0x8254_ab92_9324_5015).unwrap();
    let lower = cx.cmp(CmpOp::Ule, k, sum).unwrap();
    let upper = cx.cmp(CmpOp::Ult, sum, end).unwrap();
    let inside = cx.and(lower, upper).unwrap();
    let claim = cx.not(inside).unwrap();
    let cfg = Config::default().with_samples(128).with_max_nodes(0);
    let q = Question::valid(&mut cx, claim, &cfg).unwrap();
    let Some(Outcome::Refuted(model)) = q.outcome() else {
        panic!("no range witness")
    };
    assert_eq!(
        cx.eval(&[claim], &model[..]).unwrap(),
        [BitVec::from_bool(false)]
    );
    assert!(!q.stats().simplification.ran);
}

#[test]
fn equality_witness_can_repair_a_hidden_negative_addend() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    let y = cx.symbol("y", Width::W64).unwrap();
    let s = large_selector(&mut cx, x);
    let part = cx.select(s, x, y).unwrap();
    let both = cx.and(x, part).unwrap();
    let either = cx.or(x, part).unwrap();
    let k = cx.constant_u64(Width::W64, 0xf022_6a4d_ab32_83cf).unwrap();
    let diff = cx.sub(k, both).unwrap();
    let claim = cx.ne(diff, either).unwrap();
    let (_, Some(model)) = guard_samples(&mut cx, claim.index(), 64).unwrap() else {
        panic!("no equality witness")
    };
    assert_eq!(
        cx.eval(&[claim], &model[..]).unwrap(),
        [BitVec::from_bool(false)]
    );
}

#[test]
fn signed_interval_uses_a_reachable_interior_word() {
    let mut cx = Context::new();
    let tag = cx.symbol("tag", Width::W64).unwrap();
    let left = cx.symbol("left", Width::W64).unwrap();
    let right = cx.symbol("right", Width::W64).unwrap();
    let selector = large_selector(&mut cx, tag);
    let word = cx.select(selector, left, right).unwrap();
    let offset = cx.constant_u64(Width::W64, 0x6d3b_bae7).unwrap();
    let word = cx.add(word, offset).unwrap();
    let mask = cx.constant_u64(Width::W64, !15).unwrap();
    let word = cx.and(word, mask).unwrap();
    // Both boundary literals are impossible. The single aligned word strictly
    // between them can be reached from either side of this signed interval.
    let interior = 0xeb38_0000_0000_2370;
    let lo = cx.constant_u64(Width::W64, interior - 7).unwrap();
    let hi = cx.constant_u64(Width::W64, interior + 5).unwrap();
    let below = cx.cmp(CmpOp::Sle, word, lo).unwrap();
    let above = cx.cmp(CmpOp::Sle, hi, word).unwrap();
    let claim = cx.or(below, above).unwrap();

    let (lanes, Some(model)) = guard_samples(&mut cx, claim.index(), 64).unwrap() else {
        panic!("no signed interval witness");
    };
    assert!(lanes <= 9);
    let replay = cx.eval(&[word, claim], &model[..]).unwrap();
    assert_eq!(replay[0].to_u64(), Some(interior));
    assert_eq!(replay[1], BitVec::from_bool(false));
}

#[test]
fn bounded_product_range_uses_the_other_factors_lane_value() {
    let mut cx = Context::new();
    let claim = cx
        .parse(
            "let v = (x:64 * (y:64 | 1)) + 19; \
             (v <u 0x123456789abcdef0) | (0x123456789abcdef8 <u v)",
            &crate::ParseOptions::default(),
        )
        .unwrap();
    let (tested, model) = guard_samples(&mut cx, claim.index(), 64).unwrap();
    assert!(tested <= 64);
    let model = model.expect("a reachable word in the narrow product interval");
    assert!(cx.eval(&[claim], &model[..]).unwrap()[0].is_zero());
}

#[test]
fn one_batch_meets_offset_bit_tests_with_different_carries() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    let mut required = cx.constant_u64(Width::W1, 1).unwrap();
    for bit in (12..28).rev() {
        let offset = cx.constant_u64(Width::W64, (1 << bit) - 37).unwrap();
        let biased = cx.add(x, offset).unwrap();
        let mut test = cx.extract(biased, bit, Width::W1).unwrap();
        if bit % 3 != 0 {
            test = cx.not(test).unwrap();
        }
        required = cx.and(required, test).unwrap();
    }
    let claim = cx.not(required).unwrap();
    let (used, model) = guard_samples(&mut cx, claim.index(), 64).unwrap();
    assert!(used <= 64);
    let model = model.expect("each distinct position can be repaired from low to high");
    assert!(cx.eval(&[claim], &model[..]).unwrap()[0].is_zero());
}

fn division_recomposition(cx: &mut Context, x: crate::Expr, y: crate::Expr) -> crate::Expr {
    let quotient = cx.bin(BinOp::UDiv, x, y).unwrap();
    let product = cx.mul(quotient, y).unwrap();
    let remainder = cx.bin(BinOp::URem, x, y).unwrap();
    let sum = cx.add(product, remainder).unwrap();
    cx.eq(sum, x).unwrap()
}

#[test]
fn complete_ordered_word_domains_prove_without_a_circuit() {
    for mode in [SampleMode::Small, SampleMode::Words] {
        let mut cx = Context::new();
        let width = Width::new(4).unwrap();
        let x = cx.symbol("x", width).unwrap();
        let y = cx.symbol("y", width).unwrap();
        let p = division_recomposition(&mut cx, x, y);
        // Includes division by zero: the quotient times zero vanishes and the remainder
        // is the dividend. Every pair in the Cartesian product must be checked.
        let cfg = ordered_config(mode, 1024);
        let trial = try_sample(&mut cx, p.index(), &[], None, &cfg).unwrap();
        assert!(trial.complete);
        assert!(trial.model.is_none());
        assert!(trial.samples >= 256);
        let q = Question::valid(&mut cx, p, &cfg).unwrap();
        assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
        assert_eq!(q.stats().nodes, 0);
        assert_eq!(q.stats().samples, trial.samples);
        let control = cfg
            .with_word_sampling(false)
            .with_sample_mode(SampleMode::Small);
        let q = Question::valid(&mut cx, p, &control).unwrap();
        assert!(matches!(q.outcome(), Some(Outcome::Unknown(_))));
    }
}

#[test]
fn exhausting_individual_and_diagonal_streams_does_not_prove_the_joint_domain() {
    let mut cx = Context::new();
    let width = Width::new(4).unwrap();
    let x = cx.symbol("x", width).unwrap();
    let y = cx.symbol("y", width).unwrap();
    let fifteen = cx.constant_u64(width, 15).unwrap();
    let fourteen = cx.constant_u64(width, 14).unwrap();
    let px = cx.ne(x, fifteen).unwrap();
    let py = cx.ne(y, fourteen).unwrap();
    let p = cx.or(px, py).unwrap();
    let cfg = ordered_config(SampleMode::Words, 256);
    let trial = try_sample(&mut cx, p.index(), &[], None, &cfg).unwrap();
    assert!(!trial.complete);
    assert!(trial.model.is_none());
    let q = Question::valid(&mut cx, p, &cfg).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Unknown(_))));
    let mut q = Question::valid(&mut cx, p, &cfg.with_samples(1024)).unwrap();
    let Outcome::Refuted(model) = q.solve(&mut cx, Limits::conflicts(0)).unwrap() else {
        panic!("the joint stream must reach (15, 14)");
    };
    assert!(cx.eval(&[p], &model[..]).unwrap()[0].is_zero());
    assert_eq!(q.stats().nodes, 0);
}

#[test]
fn partial_random_and_large_domains_do_not_become_word_proofs() {
    for (width, mode, samples) in [
        (8, SampleMode::Small, 192),
        (8, SampleMode::Words, 192),
        (8, SampleMode::Random, 256),
        (32, SampleMode::Small, 256),
        (32, SampleMode::Words, 256),
        (64, SampleMode::Words, 256),
        (8, SampleMode::Small, 0),
    ] {
        let mut cx = Context::new();
        let width = Width::new(width).unwrap();
        let x = cx.symbol("x", width).unwrap();
        let three = cx.constant_u64(width, 3).unwrap();
        let p = division_recomposition(&mut cx, x, three);
        let cfg = ordered_config(mode, samples);
        let trial = try_sample(&mut cx, p.index(), &[], None, &cfg).unwrap();
        assert!(!trial.complete, "width={width:?}, mode={mode:?}");
        assert_eq!(trial.samples, u64::from(samples));
        let q = Question::valid(&mut cx, p, &cfg).unwrap();
        assert!(matches!(q.outcome(), Some(Outcome::Unknown(_))));
    }
}

#[test]
fn declared_sparse_high_bits_are_enumerated_and_constraints_are_checked() {
    for mode in [SampleMode::Small, SampleMode::Words] {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W64).unwrap();
        let unknown = 1 | (1 << 7) | (1 << 63);
        let ones = 0x1234_0000;
        cx.declare_known(
            x,
            crate::KnownBits::new(
                BitVec::from_u64(Width::W64, !(unknown | ones)).unwrap(),
                BitVec::from_u64(Width::W64, ones).unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
        let three = cx.constant_u64(Width::W64, 3).unwrap();
        let p = division_recomposition(&mut cx, x, three);
        let cfg = ordered_config(mode, 256);
        let q = Question::valid(&mut cx, p, &cfg).unwrap();
        assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
        assert_eq!(q.stats().samples, 64);
        // The predicate fails exactly at the highest legal assignment. A constraint
        // excluding that point must be evaluated, and cannot silently discard others.
        let largest = cx.constant_u64(Width::W64, unknown | ones).unwrap();
        let p = cx.ne(x, largest).unwrap();
        let mut assumptions = crate::Assumptions::new();
        assumptions.assume_true(&mut cx, p).unwrap();
        let q = Question::valid_under(&mut cx, p, Some(&assumptions), &cfg).unwrap();
        assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
        let q = Question::valid(&mut cx, p, &cfg).unwrap();
        let Some(Outcome::Refuted(model)) = q.outcome() else {
            panic!("all three unknown bits must be varied, including bit 63");
        };
        assert!(cx.eval(&[p], &model[..]).unwrap()[0].is_zero());
    }
}

#[test]
fn complete_word_enumeration_does_not_replace_a_requested_certificate() {
    let mut cx = Context::new();
    let width = Width::new(2).unwrap();
    let x = cx.symbol("x", width).unwrap();
    let three = cx.constant_u64(width, 3).unwrap();
    let p = division_recomposition(&mut cx, x, three);
    let cfg = ordered_config(SampleMode::Small, 64).with_certificate(true);
    let q = Question::valid(&mut cx, p, &cfg).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Unknown(_))));
    let mut q = Question::valid(&mut cx, p, &cfg.with_max_nodes(100_000)).unwrap();
    let Outcome::Proved(Some(cert)) = q.solve(&mut cx, Limits::conflicts(10_000)).unwrap() else {
        panic!("certificate path must use the original circuit");
    };
    cert.check().unwrap();
}

#[test]
fn complete_decisions_match_independent_generated_truth_tables() {
    let mut decisions = [0usize; 2];
    for seed in 0..128 {
        let mut cx = Context::new();
        let mut generator = Gen {
            rng: Rng(0x434f_5645_5241_4745 + seed),
            max_w: 3,
            vars: Vec::new(),
        };
        let (p, reference) = generator.expr(&mut cx, 1, 4);
        let input_bits: u16 = generator.vars.iter().map(|(_, width)| width).sum();
        if input_bits > 12 {
            continue;
        }
        let mut valid = true;
        for assignment in 0..1u64 << input_bits {
            let mut offset = 0;
            let env: Vec<_> = generator
                .vars
                .iter()
                .map(|(_, width)| {
                    let value = (assignment >> offset) & mask(*width);
                    offset += width;
                    reference::Bits::from_u128(*width, u128::from(value))
                })
                .collect();
            valid &= reference.eval(&env).unwrap().bit(0);
        }
        decisions[usize::from(valid)] += 1;
        for mode in [SampleMode::Small, SampleMode::Words] {
            let cfg = ordered_config(mode, (1 << input_bits) * 10);
            let q = Question::valid(&mut cx, p, &cfg).unwrap();
            match q.outcome().unwrap() {
                Outcome::Proved(None) => assert!(valid, "{}", cx.display(p)),
                Outcome::Refuted(model) => {
                    assert!(!valid, "{}", cx.display(p));
                    let env: Vec<_> = generator
                        .vars
                        .iter()
                        .map(|(name, width)| {
                            let value = model
                                .iter()
                                .find(|(key, _)| key == &SymbolKey::from(name.as_str()))
                                .map_or(0, |(_, value)| value.to_u64().unwrap());
                            reference::Bits::from_u128(*width, u128::from(value))
                        })
                        .collect();
                    assert!(!reference.eval(&env).unwrap().bit(0));
                }
                other => panic!("complete small domain left undecided: {other:?}"),
            }
            assert_eq!(q.stats().nodes, 0);
        }
    }
    assert!(decisions[0] >= 10 && decisions[1] >= 10, "{decisions:?}");
}

#[test]
fn scalar_integer_ops_match_independent_small_exhaustive_and_wide_boundaries() {
    for w in [1u16, 2, 3, 4, 5, 8, 16, 31, 32, 63, 64] {
        let values: Vec<u64> = if w <= 5 {
            (0..1u64 << w).collect()
        } else {
            vec![
                0,
                1,
                mask(w),
                1 << (w - 1),
                mask(w) >> 1,
                0xaaaa_aaaa_aaaa_aaaa & mask(w),
                0x5555_5555_5555_5555 & mask(w),
            ]
        };
        for &a in &values {
            for &b in &values {
                for op in BinOp::ALL {
                    let want = reference::bin(
                        ref_bin(op),
                        &reference::Bits::from_u128(w, u128::from(a)),
                        &reference::Bits::from_u128(w, u128::from(b)),
                    );
                    let got = binary(op, a, b, w) & mask(w);
                    for bit in 0..w {
                        assert_eq!(
                            got >> bit & 1 != 0,
                            want.bit(bit),
                            "w={w}, op={op:?}, a={a:#x}, b={b:#x}, bit={bit}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn compiled_shared_integer_programs_match_generic_evaluation() {
    let mut generator = Gen {
        rng: Rng(0x574f5244),
        max_w: 64,
        vars: Vec::new(),
    };
    for round in 0..256 {
        let mut cx = Context::new();
        let width = [1, 3, 8, 16, 31, 32, 63, 64][round % 8];
        let (root, _) = generator.expr(&mut cx, width, 4);
        let mut program = Program::compile(&mut cx, root.index(), &[], None).unwrap();
        if round % 2 == 0 {
            program.prioritize_words();
        }
        let inputs: Vec<_> = (0..program.inputs).map(|_| generator.rng.next()).collect();
        let mut values = vec![0; program.ops.len()];
        for lane in 0..64 {
            program.evaluate(&inputs, lane, &mut values);
            let env: Vec<_> = program
                .symbols
                .iter()
                .map(|s| {
                    (
                        s.key.clone(),
                        BitVec::from_u64(s.width, Program::symbol_value(s, &inputs, lane)).unwrap(),
                    )
                })
                .collect();
            assert_eq!(
                values[program.goal],
                cx.eval(&[root], &env[..]).unwrap()[0].to_u64().unwrap(),
                "{}",
                cx.display(root)
            );
        }
    }
}

#[test]
fn wide_shifted_slices_preserve_both_word_boundaries() {
    let mut cx = Context::new();
    let opts = crate::ParseOptions::width(Width::W64);
    let x = 0x2468ace09bdef135_1098765432abcdefu128;
    let hi_key = SymbolKey::from("hi");
    for sh in [0u32, 1, 23, 63, 64, 65, 93, 127, 128, 129] {
        for (op, shifted) in [
            ("<<", x.checked_shl(sh).unwrap_or(0)),
            (">>u", x.checked_shr(sh).unwrap_or(0)),
        ] {
            for (off, len) in [(0, 64), (5, 37), (31, 64), (63, 9), (64, 64), (126, 2)] {
                let src = format!("extract<{off},{len}>(concat(hi, lo) {op} {sh})");
                let goal = cx.parse(&src, &opts).unwrap();
                let (p, _) = Program::lower(&mut cx, goal.index(), &[], MAX_NODES).unwrap();
                let mut values = vec![0; p.ops.len()];
                p.evaluate_with(
                    |s| {
                        if p.symbols[s].key == hi_key {
                            (x >> 64) as u64
                        } else {
                            x as u64
                        }
                    },
                    &mut values,
                );
                assert_eq!(values[p.goal], (shifted >> off) as u64 & mask(len), "{src}");
            }
        }
    }
}

#[test]
fn compiler_bounds_deep_dags_and_skips_wide_and_float_operations() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    let mut chain = x;
    for _ in 0..10_000 {
        chain = cx.add(chain, x).unwrap();
    }
    assert!(Program::compile(&mut cx, chain.index(), &[], None).is_none());
    let wide = cx.symbol("wide", Width::new(65).unwrap()).unwrap();
    let low = cx.extract(wide, 0, Width::W64).unwrap();
    assert!(Program::compile(&mut cx, low.index(), &[], None).is_none());
    let format = crate::fp::FpFormat::F32;
    let a = cx.symbol("a", Width::W32).unwrap();
    let b = cx.symbol("b", Width::W32).unwrap();
    let eq = cx.fp_cmp(format, crate::fp::FpCmpOp::Eq, a, b).unwrap();
    assert!(Program::compile(&mut cx, eq.index(), &[], None).is_some());
    // Wide (> 64-bit) floating-point operations still fall back off the 64-bit word sampler.
    let f128 = crate::fp::FpFormat::F128;
    let wa = cx.symbol("wa", Width::W128).unwrap();
    let wb = cx.symbol("wb", Width::W128).unwrap();
    let weq = cx.fp_cmp(f128, crate::fp::FpCmpOp::Eq, wa, wb).unwrap();
    assert!(Program::compile(&mut cx, weq.index(), &[], None).is_none());
}

#[test]
fn word_coordinate_order_preserves_overlapping_inputs_and_fixed_bits() {
    let mut cx = Context::new();
    let width = Width::new(2).unwrap();
    let a = cx.symbol("a", width).unwrap();
    let b = cx.symbol("b", width).unwrap();
    let c = cx.symbol("c", width).unwrap();
    cx.declare_known(
        b,
        crate::KnownBits::new(BitVec::zero(width), BitVec::from_u64(width, 2).unwrap()).unwrap(),
    )
    .unwrap();
    let low = cx.concat(b, a).unwrap();
    let high = cx.concat(c, b).unwrap();
    let root = cx.concat(high, low).unwrap();
    let natural = Program::compile(&mut cx, root.index(), &[], None).unwrap();
    let mut words = Program::compile(&mut cx, root.index(), &[], None).unwrap();
    words.prioritize_words();
    assert_eq!(natural.inputs, 5);
    assert_eq!(words.inputs, natural.inputs);
    let mut sets = Vec::new();
    for program in [&natural, &words] {
        let inputs: Vec<_> = (0..program.inputs).map(|k| small_sample(0, k)).collect();
        let mut set = std::collections::BTreeSet::new();
        let mut values = vec![0; program.ops.len()];
        for lane in 0..64 {
            let model: Vec<_> = program
                .symbols
                .iter()
                .map(|s| {
                    (
                        s.key.clone(),
                        BitVec::from_u64(s.width, Program::symbol_value(s, &inputs, lane)).unwrap(),
                    )
                })
                .collect();
            program.evaluate(&inputs, lane, &mut values);
            assert_eq!(
                values[program.goal],
                cx.eval(&[root], &model[..]).unwrap()[0].to_u64().unwrap()
            );
            assert_eq!(
                model
                    .iter()
                    .find(|(key, _)| *key == SymbolKey::from("b"))
                    .unwrap()
                    .1
                    .bit(1),
                Some(true)
            );
            set.insert(
                model
                    .iter()
                    .map(|(_, value)| value.to_u64().unwrap())
                    .collect::<Vec<_>>(),
            );
        }
        assert_eq!(set.len(), 32);
        sets.push(set);
    }
    assert_eq!(sets[0], sets[1]);
}

#[test]
fn independent_streams_are_bounded_and_keep_shared_inputs_single_valued() {
    let mut cx = Context::new();
    let a = cx.symbol("a", Width::W8).unwrap();
    let b = cx.symbol("b", Width::W8).unwrap();
    let c = cx.symbol("c", Width::W8).unwrap();
    let first = cx.concat(b, a).unwrap();
    let second = cx.concat(c, b).unwrap();
    let sum = cx.add(first, second).unwrap();
    let mut p = Program::compile(&mut cx, sum.index(), &[], None).unwrap();
    p.prioritize_words();
    assert_eq!(p.word_groups.len(), 2);
    let streams = p.streams();
    assert!(streams.len() <= 10);
    let mut values = vec![0; p.ops.len()];
    for mapping in streams {
        let inputs: Vec<_> = mapping
            .iter()
            .map(|bit| bit.map_or(0, |k| small_sample(0, k)))
            .collect();
        for lane in 0..64 {
            p.evaluate(&inputs, lane, &mut values);
            let model: Vec<_> = p
                .symbols
                .iter()
                .map(|s| {
                    (
                        s.key.clone(),
                        BitVec::from_u64(s.width, Program::symbol_value(s, &inputs, lane)).unwrap(),
                    )
                })
                .collect();
            assert_eq!(
                values[p.goal],
                cx.eval(&[sum], &model[..]).unwrap()[0].to_u64().unwrap()
            );
        }
    }
}

fn exhaustive_config(bits: u8) -> Config {
    Config::default()
        .with_simplify(false)
        .with_samples(0)
        .with_exhaustive_inputs(bits)
}

#[test]
fn exhaustive_decisions_carry_independent_circuit_certificates() {
    let mut cx = Context::new();
    let w = Width::W16;
    let x = cx.symbol("x", w).unwrap();
    let square = cx.mul(x, x).unwrap();
    // 0x1234 is not a square modulo 2^16.
    let k = cx.constant_u64(w, 0x1234).unwrap();
    let p = cx.ne(square, k).unwrap();
    let q = Question::valid(&mut cx, p, &exhaustive_config(16)).unwrap();
    assert!(matches!(q.outcome(), Some(Outcome::Proved(None))));
    assert_eq!(q.stats().samples, 1 << 16);
    assert_eq!(q.stats().nodes, 0, "decided before blasting");
    let cfg = exhaustive_config(16).with_certificate(true);
    let q = Question::valid(&mut cx, p, &cfg).unwrap();
    let Some(Outcome::Proved(Some(cert))) = q.outcome() else {
        panic!("{:?}", q.outcome());
    };
    let exhaustion = cert.exhaustion.as_ref().expect("an exhaustion certificate");
    assert_eq!(exhaustion.inputs(), 16);
    assert!(cert.clauses.is_empty() && cert.proof.is_empty());
    cert.check().unwrap();
    // Below the domain, the question stays open for the search.
    let q = Question::valid(&mut cx, p, &exhaustive_config(15)).unwrap();
    assert!(q.outcome().is_none());
    assert_eq!(q.stats().samples, 0);

    // 9 is a square: the first root in enumeration order is reported and replayed.
    let nine = cx.constant_u64(w, 9).unwrap();
    let p = cx.ne(square, nine).unwrap();
    for certificate in [false, true] {
        let q = Question::valid(&mut cx, p, &cfg.with_certificate(certificate)).unwrap();
        let Some(Outcome::Refuted(model)) = q.outcome() else {
            panic!("{:?}", q.outcome());
        };
        assert_eq!(model[0].1.to_u64(), Some(3));
        assert_eq!(q.stats().samples, 4);
    }
    // Under assumptions excluding every root, it holds; the certificate checks the
    // constraint inside the circuit, over the whole domain.
    let three = cx.constant_u64(w, 3).unwrap();
    let small = cx.ult(x, three).unwrap();
    let mut assumptions = crate::Assumptions::new();
    assumptions.assume_true(&mut cx, small).unwrap();
    let q = Question::valid_under(&mut cx, p, Some(&assumptions), &cfg).unwrap();
    let Some(Outcome::Proved(Some(cert))) = q.outcome() else {
        panic!("{:?}", q.outcome());
    };
    assert_eq!(cert.exhaustion.as_ref().unwrap().inputs(), 16);
    cert.check().unwrap();
}

#[test]
fn exhaustive_decisions_match_independent_generated_truth_tables() {
    let mut decisions = [0usize; 2];
    let mut certified = 0;
    for seed in 0..160 {
        let mut cx = Context::new();
        let mut generator = Gen {
            rng: Rng(0x4558_4841_5553_5449 + seed),
            max_w: 6,
            vars: Vec::new(),
        };
        let (p, reference) = generator.expr(&mut cx, 1, 4);
        let input_bits: u16 = generator.vars.iter().map(|(_, width)| width).sum();
        if input_bits > 14 {
            continue;
        }
        let mut valid = true;
        for assignment in 0..1u64 << input_bits {
            let mut offset = 0;
            let env: Vec<_> = generator
                .vars
                .iter()
                .map(|(_, width)| {
                    let value = (assignment >> offset) & mask(*width);
                    offset += width;
                    reference::Bits::from_u128(*width, u128::from(value))
                })
                .collect();
            valid &= reference.eval(&env).unwrap().bit(0);
        }
        decisions[usize::from(valid)] += 1;
        for certificate in [false, true] {
            let cfg = exhaustive_config(14).with_certificate(certificate);
            let mut q = Question::valid(&mut cx, p, &cfg).unwrap();
            let outcome = match q.outcome() {
                Some(o) => o.clone(),
                // Outside the word program's operations: the ordinary path decides it.
                None => q.solve(&mut cx, Limits::conflicts(100_000)).unwrap(),
            };
            match outcome {
                Outcome::Proved(cert) => {
                    assert!(valid, "{}", cx.display(p));
                    assert_eq!(cert.is_some(), certificate);
                    if let Some(cert) = cert {
                        cert.check().unwrap();
                        certified += usize::from(cert.exhaustion.is_some());
                    }
                }
                Outcome::Refuted(model) => {
                    assert!(!valid, "{}", cx.display(p));
                    let env: Vec<_> = generator
                        .vars
                        .iter()
                        .map(|(name, width)| {
                            let value = model
                                .iter()
                                .find(|(key, _)| key == &SymbolKey::from(name.as_str()))
                                .map_or(0, |(_, value)| value.to_u64().unwrap());
                            reference::Bits::from_u128(*width, u128::from(value))
                        })
                        .collect();
                    assert!(!reference.eval(&env).unwrap().bit(0));
                }
                other => panic!("complete small domain left undecided: {other:?}"),
            }
        }
    }
    assert!(decisions[0] >= 10 && decisions[1] >= 10, "{decisions:?}");
    assert!(certified >= 10, "{certified}");
}

#[test]
fn scoped_seed_bits_shrink_both_the_enumeration_and_its_certificate() {
    let mut cx = Context::new();
    let w = Width::W16;
    let x = cx.symbol("x", w).unwrap();
    // The scope fixes the high byte to 0x12 directly on the symbol, a seed mask.
    let mut assumptions = crate::Assumptions::new();
    let high = crate::KnownBits::new(
        BitVec::from_u64(w, 0xed00).unwrap(),
        BitVec::from_u64(w, 0x1200).unwrap(),
    )
    .unwrap();
    assumptions
        .assume(&mut cx, x, crate::Facts::from_known(high))
        .unwrap();
    let cfg = exhaustive_config(8).with_certificate(true);
    let floor = cx.constant_u64(w, 0x1200).unwrap();
    let p = cx.uge(x, floor).unwrap();
    let q = Question::valid_under(&mut cx, p, Some(&assumptions), &cfg).unwrap();
    assert_eq!(q.stats().samples, 256);
    let Some(Outcome::Proved(Some(cert))) = q.outcome() else {
        panic!("{:?}", q.outcome());
    };
    // The circuit honours the same scoped domain: eight inputs, not sixteen.
    assert_eq!(cert.exhaustion.as_ref().unwrap().inputs(), 8);
    cert.check().unwrap();
    // A bound that fails inside the scope is refuted there, and only there.
    let floor = cx.constant_u64(w, 0x1280).unwrap();
    let p = cx.uge(x, floor).unwrap();
    let q = Question::valid_under(&mut cx, p, Some(&assumptions), &cfg).unwrap();
    let Some(Outcome::Refuted(model)) = q.outcome() else {
        panic!("{:?}", q.outcome());
    };
    assert_eq!(model[0].1.to_u64(), Some(0x1200));
}

#[test]
fn nested_shift_counts_and_lost_product_bits_are_replayed() {
    for w in [16, 32, 64] {
        let opts = crate::ParseOptions::width(Width::new(w).unwrap());
        for form in [
            "x * (y >>u (x << x)) == ((x*y) >>u (x << x))",
            "x * (y >>u (x << y)) == ((x*y) >>u (x << y))",
            "y * (x >>u (x << y)) == x * (y >>u (x << y))",
        ] {
            let mut cx = Context::new();
            let goal = cx.parse(form, &opts).unwrap();
            let trial = try_sample_post_simplify(
                &mut cx,
                goal.index(),
                &[],
                None,
                &Config::default().with_samples(64),
            )
            .unwrap();
            let model = trial.model.expect("a right shift lost a product bit");
            assert!(cx.eval(&[goal], &model[..]).unwrap()[0].is_zero());
        }
    }
}
