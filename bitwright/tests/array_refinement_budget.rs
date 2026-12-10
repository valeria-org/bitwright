#![cfg(feature = "prove")]

use bitwright::prove::{
    Config, Incremental, IncrementalAnswer as Answer, Limits, Outcome, Question, Unknown,
};
use bitwright::{Context, Error, UnOp, Width};

#[test]
fn an_array_disequality_respects_its_witness_budget() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(128)?;
    let a = cx.array_symbol("a", w, w)?;
    let b = cx.array_symbol("b", w, w)?;
    let eq = cx.array_eq(a, b)?;
    let ne = cx.un(UnOp::Not, eq)?;
    let limits = Limits::conflicts(10_000);
    let mut inc = Incremental::new(16);

    for _ in 0..2 {
        assert!(matches!(
            inc.solve(&mut cx, &[ne], limits)?,
            Answer::Unknown(Unknown::TooLarge { .. })
        ));
        // Only the constant and the abstract equality exist. A failed witness is never
        // encoded and a retry does not strand any fresh inputs.
        assert_eq!(inc.nodes(), 2);
    }
    assert!(matches!(inc.solve(&mut cx, &[eq], limits)?, Answer::Sat(_)));
    let config = Config::default()
        .with_simplify(false)
        .with_samples(0)
        .with_max_nodes(16);
    assert!(matches!(
        bitwright::prove::valid(&mut cx, eq, &config)?,
        Outcome::Unknown(Unknown::TooLarge { .. })
    ));

    let mut question = Question::valid(&mut cx, eq, &config.with_max_nodes(897))?;
    assert!(matches!(
        question.solve(&mut cx, limits)?,
        Outcome::Refuted(_)
    ));
    assert_eq!(question.stats().nodes, 897);

    let mut inc = Incremental::new(897);
    assert!(matches!(inc.solve(&mut cx, &[ne], limits)?, Answer::Sat(_)));
    assert_eq!(inc.nodes(), 897);
    let model = inc.array_model().unwrap();
    assert!(!model[0].1.extensional_eq(&model[1].1));
    Ok(())
}

#[test]
fn equal_read_indices_stop_before_emitting_an_incomplete_lemma() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W32;
    let a = cx.array_symbol("a", w, Width::W1)?;
    let i = cx.symbol("i", w)?;
    let j = cx.symbol("j", w)?;
    let zero = cx.zero(w)?;
    let i0 = cx.eq(i, zero)?;
    let j0 = cx.eq(j, zero)?;
    let j_nonzero = cx.un(UnOp::Not, j0)?;
    let ri = cx.array_select(a, i)?;
    let rj = cx.array_select(a, j)?;
    let ne = cx.cmp(bitwright::CmpOpExt::Ne, ri, rj)?;
    let preds = [i0, j0, ne];
    let limits = Limits::conflicts(10_000);
    let mut sizing = Incremental::new(4096);
    assert!(matches!(
        sizing.solve(&mut cx, &preds, Limits::conflicts(0))?,
        Answer::Unknown(Unknown::Budget { .. })
    ));
    let cap = sizing.nodes() + 8;
    let mut inc = Incremental::new(cap);
    assert!(matches!(
        inc.solve(&mut cx, &preds, limits)?,
        Answer::Unknown(Unknown::TooLarge { .. })
    ));
    assert_eq!(inc.nodes(), cap);
    assert!(matches!(
        inc.solve(&mut cx, &[i0, j_nonzero, ne], limits)?,
        Answer::Sat(_)
    ));
    assert!(matches!(
        sizing.solve(&mut cx, &preds, limits)?,
        Answer::Unsat(_)
    ));
    Ok(())
}
