//! Exercise the terminal quadratic proposal with other searches disabled.
#![cfg(feature = "prove")]

use bitwright::solve::{Config, DecidedBy, Solver, Status};
use bitwright::{BinOp, BitVec, Context, Error, Expr, ParseOptions, Width, prove};

fn solver() -> Solver {
    Solver::new(
        Config::default()
            .with_probes(1)
            .with_quick(None)
            .with_halves(false)
            .with_affine_bits(false)
            .with_hensel(false)
            .with_solve_equations(false)
            .with_prove(
                prove::Config::default()
                    .with_simplify(false)
                    .with_max_nodes(1)
                    .with_max_conflicts(0)
                    .with_enumeration_work(0),
            ),
    )
}

fn shifted(cx: &mut Context, w: Width, unit: u64, bits: u16) -> Result<Expr, Error> {
    let a = BitVec::wrapping_from_u64(w, unit);
    let b = BitVec::wrapping_from_u64(w, bits.into());
    cx.constant(&BitVec::apply_bin(BinOp::Shl, &a, &b)?)
}

fn check(cx: &mut Context, goal: Expr) -> Result<(), Error> {
    let mut s = solver();
    s.assert(cx, goal)?;
    assert_eq!(s.check(cx)?, Status::Sat, "{}", cx.display(goal));
    assert_eq!(s.decided_by(), Some(DecidedBy::Probe));
    assert_eq!(s.value(cx, goal)?, Some(BitVec::from_bool(true)));
    Ok(())
}

#[test]
fn both_translated_diagonals_and_odd_order_neighbors() -> Result<(), Error> {
    for bits in [8, 19, 37, 64, 65, 97, 129, 257, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let o = ParseOptions::width(w);
        // Keep at least five unit bits after normalization. The axis
        // factors 7 and 13 are distinct from both diagonal factors.
        let k = (bits - 6) & !1;
        let lhs = cx.parse("let u=x-17; let v=y+21; 2*(7*u*u - 3*u*v + 13*v*v)", &o)?;
        for unit in [17, 23] {
            let rhs = shifted(&mut cx, w, unit, k + 1)?;
            let goal = cx.eq(lhs, rhs)?;
            check(&mut cx, goal)?;
        }
        // The form is odd on primitive pairs. Every represented nonzero
        // residue has even order after removing the factor two.
        let rhs = shifted(&mut cx, w, 1, k + 2)?;
        let impossible = cx.eq(lhs, rhs)?;
        let mut s = solver();
        s.assert(&cx, impossible)?;
        assert_ne!(s.check(&mut cx)?, Status::Sat);
        assert!(s.model().is_none());
    }
    Ok(())
}

#[test]
fn both_pivots_survive_renaming_and_even_leading_coefficients() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(97)?;
    let o = ParseOptions::width(w);
    // h = 2^28. The point (x,y) = (11,h) gives 9*h², including
    // the 2*h*y term. Completing the square in y first misses it.
    let target = shifted(&mut cx, w, 9, 63)?;
    for (x, y) in [("x", "y"), ("y", "x"), ("first", "second")] {
        let lhs = cx.parse(
            &format!("let u={x}-11; (5*u*u + 2*u*{y} + 7*{y}*{y} + 536870912*{y}) << 7"),
            &o,
        )?;
        let goal = cx.eq(target, lhs)?;
        check(&mut cx, goal)?;
    }
    // A zero linear part still needs the other pivot if the first
    // squared coefficient is even.
    let target = shifted(&mut cx, w, 7, 42)?;
    for text in ["2*x*x + 7*y*y", "7*x*x + 2*y*y"] {
        let lhs = cx.parse(text, &o)?;
        let goal = cx.eq(lhs, target)?;
        check(&mut cx, goal)?;
    }
    Ok(())
}

#[test]
fn centered_diagonal_factors_and_rank_one_linear_residuals() -> Result<(), Error> {
    for bits in [19, 66, 129, 257, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let o = ParseOptions::width(w);
        for text in [
            // Mixed coefficient even. The diagonal factors 2 and 18
            // each consume one low bit before choosing the step.
            "let u=x+11; let v=y-17; 3*u*u - 8*u*v + 7*v*v == 2",
            "let u=x+11; let v=y-17; 3*u*u - 8*u*v + 7*v*v == 18",
            // The square vanishes when y=18 and x=-16.
            "let u=x+5*y-74; 3*u*u+2*y == 36",
        ] {
            let goal = cx.parse(text, &o)?;
            check(&mut cx, goal)?;
        }
        for text in [
            // With both coordinates odd the form equals 2 mod 8.
            "let u=x+11; let v=y-17; 3*u*u - 8*u*v + 7*v*v == 6",
            // An even nonzero determinant cannot be dropped. The
            // residual 2*y*(y+1) is always zero modulo four.
            "x*x + 2*x*y + 3*y*y + 2*y == 2",
            // The linear coefficient must divide the target.
            "(x+y)*(x+y) + 4*y == 2",
        ] {
            let goal = cx.parse(text, &o)?;
            let mut s = solver();
            s.assert(&cx, goal)?;
            assert_ne!(s.check(&mut cx)?, Status::Sat);
            assert!(s.model().is_none());
        }
    }
    Ok(())
}

#[test]
fn observed_fields_allow_unit_carries_and_larger_steps() -> Result<(), Error> {
    for bits in [8, 19, 66, 129, 257, 512] {
        let w = Width::new(bits)?;
        let p = Width::new(bits - 2)?;
        let mut cx = Context::new();
        let o = ParseOptions::width(w);
        let full = BitVec::ones(w);
        let two = BitVec::wrapping_from_u64(w, 2);
        let low = BitVec::apply_bin(BinOp::LShr, &full, &two)?;
        let mask = cx.constant(&BitVec::apply_bin(BinOp::Sub, &low, &BitVec::one(w))?)?;
        let zero = cx.constant_u64(w, 0)?;
        let one = cx.constant_u64(w, 1)?;
        let field_zero = cx.constant_u64(p, 0)?;
        let field_two = cx.constant_u64(p, 2)?;
        let form = "let u=x+11; let v=y-17; 3*u*u-5*u*v+7*v*v";
        for gap in [2, 11] {
            let word = cx.parse(&format!("{form}-{gap}"), &o)?;
            // The first step h=1 crosses the gap. For the other word
            // h=2 is needed. In each case 3*h²-gap is exactly one.
            let masked = cx.bin(BinOp::And, word, mask)?;
            let goal = cx.eq(masked, zero)?;
            check(&mut cx, goal)?;
            let high = cx.extract(word, 2, p)?;
            let goal = cx.eq(field_zero, high)?;
            check(&mut cx, goal)?;
            if gap == 2 {
                let goal = cx.eq(high, field_two)?;
                check(&mut cx, goal)?;
            }
            // The right side sets an unobserved bit. Masking the literal
            // before checking it would change this unsatisfiable query.
            let invalid = cx.eq(masked, one)?;
            let mut s = solver();
            s.assert(&cx, invalid)?;
            assert_ne!(s.check(&mut cx)?, Status::Sat);
            assert!(s.model().is_none());
        }
    }
    Ok(())
}

#[test]
fn a_linked_root_does_not_displace_a_valid_axis_point() -> Result<(), Error> {
    for bits in [48, 67, 113] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let o = ParseOptions::width(w);
        for (goal, link, guard) in [
            ("x*x+y*y==4", "y==x-2", "x+y==2"),
            ("11*x*x+5*x*y+7*y*y==13", "x == -y", "(x&2)==0"),
        ] {
            let (goal, link, guard) = (
                cx.parse(goal, &o)?,
                cx.parse(link, &o)?,
                cx.parse(guard, &o)?,
            );
            let mut s = solver();
            s.assert(&cx, goal)?;
            s.assert(&cx, link)?;
            assert_eq!(s.check_assuming(&mut cx, &[guard])?, Status::Sat);
            for term in [goal, link, guard] {
                assert_eq!(s.value(&mut cx, term)?, Some(BitVec::from_bool(true)));
            }
        }
        let x = cx.symbol("x", w)?;
        cx.declare_known(
            x,
            bitwright::KnownBits::new(BitVec::wrapping_from_u64(w, 2), BitVec::zero(w)).unwrap(),
        )?;
        let mut s = solver();
        for text in ["11*x*x+5*x*y+7*y*y==13", "x == -y"] {
            let e = cx.parse(text, &o)?;
            s.assert(&cx, e)?;
        }
        assert_eq!(s.check(&mut cx)?, Status::Sat);
        assert_eq!(s.value(&mut cx, x)?, Some(BitVec::one(w)));
    }
    Ok(())
}

#[test]
fn linked_axes_recover_the_full_width_partner() -> Result<(), Error> {
    for (bits, form, unit, shift, link, neighbor) in [
        // The link gives v=-u. Truncating the reconstructed y to the
        // normalized 41 bits would discard the borrow in 4-x.
        (
            48,
            "let u=x+11; let v=y-15; (7*u*u - 5*u*v + 9*v*v) << 7",
            21,
            43,
            "y == 4-x",
            "y == 5-x",
        ),
        // v=u introduces a factor 128² after the first normalization.
        (
            113,
            "let u=x+10; let v=y-17; let z=u+127*v; (3*z*z) << 9",
            3,
            109,
            "x+27 == y",
            "x+91 == y",
        ),
    ] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let o = ParseOptions::width(w);
        let lhs = cx.parse(form, &o)?;
        let target = shifted(&mut cx, w, unit, shift)?;
        let goal = cx.eq(lhs, target)?;
        let link = cx.parse(link, &o)?;
        let neighbor = cx.parse(neighbor, &o)?;
        for pair in [[goal, link], [link, goal]] {
            let mut s = solver();
            for e in pair {
                s.assert(&cx, e)?;
            }
            assert_eq!(s.check(&mut cx)?, Status::Sat);
            assert_eq!(s.decided_by(), Some(DecidedBy::Probe));
            for e in pair {
                assert_eq!(s.value(&mut cx, e)?, Some(BitVec::from_bool(true)));
            }
        }
        let mut s = solver();
        s.assert(&cx, goal)?;
        assert_eq!(s.check_assuming(&mut cx, &[link])?, Status::Sat);
        assert_ne!(s.check_assuming(&mut cx, &[neighbor])?, Status::Sat);
        assert!(s.model().is_none());
    }
    Ok(())
}
