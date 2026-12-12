//! Circuit-size and lifetime guarantees for product consumers.
#![cfg(feature = "prove")]

use bitwright::prove::{
    self, Config, Incremental, IncrementalAnswer as Answer, Limits, Outcome, Unknown,
};
use bitwright::{BitVec, Context, Error, Expr, KnownBits, UnOp, Width};

fn sat(inc: &mut Incremental, cx: &mut Context, predicates: &[Expr]) -> Result<(), Error> {
    let answer = inc.solve(cx, predicates, Limits::conflicts(100))?;
    let Answer::Sat(model) = answer else {
        panic!("failed to find a witness: {answer:?}");
    };
    assert!(
        cx.eval(predicates, model.as_slice())?
            .iter()
            .all(BitVec::is_ones)
    );
    Ok(())
}

#[test]
fn product_zero_has_linear_size_including_all_operand_bits() -> Result<(), Error> {
    for bits in [1, 2, 7, 16, 32, 63, 128, 257, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let p = cx.mul(x, y)?;
        let zero = cx.zero(w)?;
        let eq = cx.eq(p, zero)?;
        // Two input words, at most three gates per column and one constant.
        let mut inc = Incremental::new(5 * usize::from(bits) + 1);
        sat(&mut inc, &mut cx, &[eq])?;
        let initial = inc.nodes();
        let ne = cx.not(eq)?;
        sat(&mut inc, &mut cx, &[ne])?;
        assert_eq!(inc.nodes(), initial);
    }
    Ok(())
}

#[test]
fn extended_byte_products_need_only_two_zero_tests_above_the_wrap_boundary() -> Result<(), Error> {
    for bits in [15, 16, 32, 64, 512] {
        for signed in [true, false] {
            let w = Width::new(bits)?;
            let mut cx = Context::new();
            let x = cx.symbol("x", Width::W8)?;
            let y = cx.symbol("y", Width::W8)?;
            let a = cx.sext(x, w)?;
            let b = if signed {
                cx.sext(y, w)?
            } else {
                cx.zext(y, w)?
            };
            let p = cx.mul(a, b)?;
            let wide = cx.sext(p, Width::W512)?;
            let zero = cx.zero(Width::W512)?;
            let eq = cx.eq(wide, zero)?;
            let mut inc = Incremental::new(32);
            sat(&mut inc, &mut cx, &[eq])?;
            let z = cx.zero(Width::W8)?;
            let x0 = cx.eq(x, z)?;
            let y0 = cx.eq(y, z)?;
            let either = cx.or(x0, y0)?;
            let claim = cx.eq(eq, either)?;
            let cfg = Config::default()
                .with_simplify(false)
                .with_samples(0)
                .with_certificate(true)
                .with_max_nodes(100);
            let Outcome::Proved(Some(proof)) = prove::valid(&mut cx, claim, &cfg)? else {
                panic!("missing certificate at {bits} bits")
            };
            proof.check().unwrap();
        }
    }
    Ok(())
}

#[test]
fn small_refused_questions_resume_without_caching_a_partial_product() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W16;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let p = cx.mul(x, y)?;
    let zero = cx.zero(w)?;
    let eq = cx.eq(p, zero)?;
    let window = cx.extract(p, 4, Width::W8)?;
    let byte = cx.constant_u64(Width::W8, 37)?;
    let slice = cx.eq(window, byte)?;
    let word = cx.constant_u64(w, 37 * 16)?;
    let full = cx.eq(p, word)?;
    let limits = Limits::conflicts(10_000);
    for first in [eq, slice] {
        let mut fresh = Incremental::new(4096);
        sat(&mut fresh, &mut cx, &[first])?;
        let size = fresh.nodes();
        let mut inc = Incremental::new(4096).with_question_nodes(size - 2);
        assert!(
            matches!(inc.solve(&mut cx,&[first],limits)?, Answer::Unknown(Unknown::TooLarge {nodes}) if nodes == size-1)
        );
        inc = inc.with_question_nodes(1);
        sat(&mut inc, &mut cx, &[first])?;
        assert_eq!(inc.nodes(), size);
        assert_eq!(inc.nodes_of(&cx, &[first])?, size - 1);
        inc = inc.with_question_nodes(4096);
        let one = cx.one(w)?;
        let fixed_x = cx.eq(x, one)?;
        let fixed_y = cx.eq(y, word)?;
        sat(&mut inc, &mut cx, &[fixed_x, fixed_y, full, slice])?;
        assert!(matches!(
            inc.solve(&mut cx, &[eq, full], limits)?,
            Answer::Unsat(_)
        ));
        sat(&mut inc, &mut cx, &[eq])?;
    }
    Ok(())
}

#[test]
fn declarations_and_other_consumers_keep_the_full_product_semantics() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let product = cx.mul(x, y)?;
    let zero = cx.zero(w)?;
    let low = cx.constant_u64(w, 15)?;
    let holes = cx.constant_u64(w, 0x55)?;
    let low_product = cx.and(product, low)?;
    let sparse_product = cx.and(product, holes)?;
    let neg = cx.un(UnOp::Neg, low_product)?;
    let eq = cx.eq(product, zero)?;
    let low_eq = cx.eq(neg, zero)?;
    let sparse_eq = cx.eq(sparse_product, zero)?;
    let offset = cx.extract(product, 4, Width::W4)?;
    let hi_zero = cx.zero(Width::W4)?;
    let hi_eq = cx.eq(offset, hi_zero)?;
    let both = cx.and(eq, hi_eq)?;
    // The full product in the last predicate shares the same cone with a slice.
    for queries in [[low_eq, sparse_eq, eq, both], [both, eq, sparse_eq, low_eq]] {
        let mut inc = Incremental::new(2048);
        for (u, v) in [(16, 16), (2, 8), (3, 3), (7, 6), (15, 17), (0, 1)] {
            let a = BitVec::from_u64(w, u).unwrap();
            let b = BitVec::from_u64(w, v).unwrap();
            cx.declare_known(x, KnownBits::constant(&a))?;
            cx.declare_known(y, KnownBits::constant(&b))?;
            for q in queries {
                let mask = if q == low_eq {
                    15
                } else if q == sparse_eq {
                    0x55
                } else {
                    255
                };
                let expected = (u * v) & mask == 0;
                let answer = inc.solve(&mut cx, &[q], Limits::conflicts(1000))?;
                assert!(
                    matches!(
                        (expected, answer),
                        (true, Answer::Sat(_)) | (false, Answer::Unsat(_))
                    ),
                    "{} at {u} * {v}",
                    cx.display(q)
                );
            }
        }
        cx.declare_known(x, KnownBits::unknown(w))?;
        cx.declare_known(y, KnownBits::unknown(w))?;
        sat(&mut inc, &mut cx, &[eq])?;
    }
    Ok(())
}

#[test]
fn joined_slices_share_one_prefix_and_a_later_query_can_read_above_it() -> Result<(), Error> {
    for w in [Width::W16, Width::W128, Width::W512] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let product = cx.mul(x, y)?;
        let mask = cx.constant_u64(w, 255)?;
        let low = cx.and(product, mask)?;
        let window = cx.extract(product, 4, Width::W8)?;
        let k = cx.constant_u64(w, 37)?;
        let two = cx.constant_u64(Width::W8, 2)?;
        let p = cx.eq(low, k)?;
        let q = cx.eq(window, two)?;
        let both = cx.and(p, q)?;
        let ceiling = 2 * usize::from(w.bits()) + 1024;
        let mut fresh = Incremental::new(ceiling);
        sat(&mut fresh, &mut cx, &[both])?;
        let nodes = fresh.nodes();
        let mut inc = Incremental::new(4096).with_question_nodes(nodes - 8);
        assert!(matches!(
            inc.solve(&mut cx, &[both], Limits::conflicts(100))?,
            Answer::Unknown(Unknown::TooLarge { .. })
        ));
        inc = inc.with_question_nodes(8);
        sat(&mut inc, &mut cx, &[both])?;
        assert_eq!(inc.nodes(), nodes);
        if w == Width::W16 {
            inc = inc.with_question_nodes(4096);
            let one = cx.one(w)?;
            let word = cx.constant_u64(w, 0x8025)?;
            let a = cx.eq(x, one)?;
            let b = cx.eq(y, word)?;
            let full = cx.eq(product, word)?;
            sat(&mut inc, &mut cx, &[a, b, both, full])?;
        }
    }
    Ok(())
}

#[test]
fn a_mask_or_slice_requests_only_the_product_prefix_including_carries() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W512;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let product = cx.mul(x, y)?;
    let mask = cx.constant_u64(w, 255)?;
    let low = cx.and(product, mask)?;
    let offset = cx.extract(product, 4, Width::W8)?;
    for v in [low, offset] {
        let k = cx.constant_u64(cx.width(v)?, 37)?;
        let p = cx.eq(v, k)?;
        sat(&mut Incremental::new(2048), &mut cx, &[p])?;
    }
    // Ask both multiplication encodings to certify a nonzero-offset slice.
    let x12 = cx.trunc(x, Width::new(12)?)?;
    let y12 = cx.trunc(y, Width::new(12)?)?;
    let small = cx.mul(x12, y12)?;
    let expected = cx.extract(small, 4, Width::W8)?;
    for carry in [false, true] {
        let cfg = Config::default()
            .with_simplify(false)
            .with_samples(0)
            .with_certificate(true)
            .with_carry_save_multiplication(carry)
            .with_max_conflicts(100)
            .with_max_nodes(3000);
        let Outcome::Proved(Some(proof)) = prove::equal(&mut cx, offset, expected, &cfg)? else {
            panic!("slice proof missing")
        };
        proof.check().unwrap();
    }
    Ok(())
}
