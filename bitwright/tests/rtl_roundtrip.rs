#![cfg(feature = "prove")]

use bitwright::rtl::aiger::Aiger;
use bitwright::rtl::btor2::{emit_btor2, parse_btor2};
use bitwright::rtl::verify::{BmcConfig, KIndConfig, VerifyResult, bmc, k_induction};
use bitwright::rtl::{StateVar, TransitionSystem};
use bitwright::{BitVec, Context, Width};

#[test]
fn aiger_retains_independent_free_bits_even_with_colliding_labels() {
    let mut cx = Context::new();
    let mut ts = TransitionSystem::new();
    let w = Width::new(2).unwrap();
    let q = cx.symbol("q", w).unwrap();
    // This existing input collides with the label for q's first free bit.
    let input = cx.symbol("q.free[0]", Width::W1).unwrap();
    ts.add_input("q.free[0]", input);
    ts.add_constraint(cx.not(input).unwrap());
    ts.add_state(StateVar {
        name: "q".into(),
        symbol: q,
        init: Some(cx.zero(w).unwrap()),
        next: None,
    });
    let one = cx.one(w).unwrap();
    ts.add_bad("q_is_one", cx.eq(q, one).unwrap());
    let config = KIndConfig::default().with_max_k(1);
    assert!(matches!(
        k_induction(&mut cx, &ts, &config).unwrap(),
        VerifyResult::Unsafe { depth: 1, .. }
    ));
    let aig = Aiger::from_transition_system(&mut cx, &ts, 1024).unwrap();
    let aig = Aiger::parse_binary(&aig.to_binary().unwrap()).unwrap();
    let mut imported = Context::new();
    let roundtrip = aig.to_transition_system(&mut imported).unwrap();
    assert!(matches!(
        k_induction(&mut imported, &roundtrip, &config).unwrap(),
        VerifyResult::Unsafe { depth: 1, .. }
    ));
}

#[test]
fn btor2_applies_initial_constraints_only_in_the_first_frame() {
    for hold in [true, false] {
        let mut cx = Context::new();
        let mut ts = TransitionSystem::new();
        let s = cx.symbol("__bitwright_initial", Width::W1).unwrap();
        let clear = cx.not(s).unwrap();
        ts.add_state(StateVar {
            name: "__bitwright_initial".into(),
            symbol: s,
            init: None,
            next: Some(if hold { s } else { clear }),
        });
        ts.add_init_constraint(clear).add_bad("set", s);
        let text = emit_btor2(&mut cx, &ts).unwrap();
        let mut imported = Context::new();
        let roundtrip = parse_btor2(&mut imported, &text).unwrap();
        let result = k_induction(
            &mut imported,
            &roundtrip,
            &KIndConfig::default().with_max_k(2),
        )
        .unwrap();
        if hold {
            assert!(matches!(result, VerifyResult::Safe { .. }), "{result:?}");
        } else {
            assert!(
                matches!(result, VerifyResult::Unsafe { depth: 1, .. }),
                "{result:?}"
            );
        }
    }
}

#[test]
fn bmc_replays_unconstrained_array_contents_after_initialization() {
    let mut cx = Context::new();
    let ts = parse_btor2(
        &mut cx,
        "\
1 sort bitvec 1
2 sort array 1 1
3 zero 1
4 state 2 mem
5 init 2 4 3
6 read 1 4 3
7 bad 6",
    )
    .unwrap();
    let result = bmc(&mut cx, &ts, &BmcConfig::default().with_max_depth(1)).unwrap();
    let VerifyResult::Unsafe { depth: 1, trace } = result else {
        panic!("{result:?}")
    };
    let zero = BitVec::zero(Width::W1);
    assert!(trace.steps[0].array_states[0].1.get(&zero).is_zero());
    assert!(trace.steps[1].array_states[0].1.get(&zero).is_ones());
    assert_eq!(trace.bad_index, Some(0));
}
