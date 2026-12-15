//! Try to separate two word equalities by changing one input at a time.
//! Samples suggest a model. Only evaluation of the original slice can accept it.

use super::{
    BinOp, BitVec, Context, Deadline, Error, Expr, Model, Repair, RepairResult, UnOp, ctz_bv,
    odd_inverse, satisfies_declared,
};
use crate::expr::OpCode;
use crate::facts::known::{bv_add, bv_and, bv_lshr, bv_shl, bv_xor, low_mask};

/// A value where exactly one of f + a*x and g + b*x vanishes modulo 2^W,
/// if there is one. The caller must still check the actual (possibly
/// nonlinear) expressions.
fn separating_root(f: &BitVec, a: &BitVec, g: &BitVec, b: &BitVec) -> Option<BitVec> {
    let width = f.width();
    let w = u32::from(width.bits());
    let (ka, kb) = (ctz_bv(a), ctz_bv(b));
    if f.is_zero() && g.is_zero() {
        // With a shared origin the roots are multiples of powers of two.
        // A zero slope has k = W and vanishes on the whole domain.
        return (ka != kb).then(|| bv_shl(&BitVec::one(width), w - ka.max(kb)));
    }

    // A slope with k trailing zeros has 2^k roots iff 2^k divides the
    // intercept. Prefer the narrower nonempty class (more fixed bits)
    // to keep a unique odd-slope proposal when one works.
    let left = (ka == 0 || ctz_bv(f) >= ka).then_some(w - ka);
    let right = (kb == 0 || ctz_bv(g) >= kb).then_some(w - kb);
    let (f, a, g, b, p) = if left >= right {
        (f, a, g, b, left?)
    } else {
        (g, b, f, a, right?)
    };
    let mul = |x: &BitVec, y: &BitVec| BitVec::bin_unchecked(BinOp::Mul, x, y);
    let k = w - p;
    let odd = bv_lshr(a, k);
    // For equal precisions, compare roots before inversion. Divide only
    // the slopes by 2^k so the products still use the full word modulus.
    if left == right && mul(g, &odd) == mul(f, &bv_lshr(b, k)) {
        return None;
    }
    let x = if f.is_zero() {
        BitVec::zero(width)
    } else {
        let neg = BitVec::un_unchecked(UnOp::Neg, &bv_lshr(f, k));
        bv_and(&mul(&neg, &odd_inverse(&odd)?), &low_mask(width, p))
    };
    if left != right && bv_add(g, &mul(b, &x)).is_zero() {
        // At a common root the other class is broader. Its first free bit
        // is fixed in the selected class. Toggle it to leave only the other
        // word zero.
        let bit = w - ka.max(kb);
        return Some(bv_xor(&x, &bv_shl(&BitVec::one(width), bit)));
    }
    Some(x)
}

impl Repair {
    pub(super) fn by_coordinate(
        mut self,
        cx: &mut Context,
        es: &[Expr],
        failed: Expr,
        deadline: Option<Deadline<'_>>,
    ) -> Result<RepairResult, Error> {
        use OpCode::{Eq, Ne, Xor};
        let root = cx.node(failed.index());
        if !matches!(root.op, Eq | Ne | Xor) || cx.wid(root.a) != 1 {
            return Ok(RepairResult::Miss);
        }
        let (l, r) = (cx.node(root.a), cx.node(root.b));
        if !matches!(l.op, Eq | Ne)
            || !matches!(r.op, Eq | Ne)
            // We want the two *equalities* to have different truth values.
            || (root.op == Eq) == (l.op == r.op)
            || cx.wid(l.a) <= 1
            || cx.wid(l.a) != cx.wid(r.a)
        {
            return Ok(RepairResult::Miss);
        }

        // Reserve one origin, then at most one sample, inversion and replay
        // per coordinate from the unused repair steps. This is the last trial.
        let width = cx.width(cx.handle(l.a))?;
        let expired = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        if self.model.len() > 4
            || self.steps < 1 + 3 * self.model.len() as u32
            || self.model.iter().any(|(_, v)| v.width() != width)
            || es.len() > super::REPAIRS
            // Extension calls, floats and arrays follow the core operations.
            || es.iter().any(|e| cx.meta[e.index() as usize].ops >= 1u128 << OpCode::Ext1o0 as u8)
        {
            return Ok(RepairResult::Miss);
        }
        // Poll only for admitted trials. The final evaluation can cross the
        // deadline even when its model is valid.
        let finish = |result| {
            if expired() {
                RepairResult::Deadline
            } else {
                result
            }
        };
        if expired() {
            return Ok(RepairResult::Deadline);
        }
        let words = [l.a, l.b, r.a, r.b];
        let difference = |cx: &mut Context, model: &Model| -> Result<_, Error> {
            // Repair already covers every symbol with at most four entries.
            let v = cx.eval_ids(&words, model.as_slice())?;
            Ok((
                BitVec::apply_bin(BinOp::Sub, &v[0], &v[1])?,
                BitVec::apply_bin(BinOp::Sub, &v[2], &v[3])?,
            ))
        };
        let zero = BitVec::zero(width);
        for (_, v) in &mut self.model {
            *v = zero;
        }
        let (f, g) = difference(cx, &self.model)?;
        let shared_zero = f.is_zero() && g.is_zero();
        for i in 0..self.model.len() {
            if expired() {
                return Ok(RepairResult::Deadline);
            }
            self.model[i].1 = BitVec::one(width);
            let (f1, g1) = difference(cx, &self.model)?;
            self.model[i].1 = zero;
            let (a, b) = if shared_zero {
                (f1, g1)
            } else {
                (
                    BitVec::apply_bin(BinOp::Sub, &f1, &f)?,
                    BitVec::apply_bin(BinOp::Sub, &g1, &g)?,
                )
            };
            let Some(root) = separating_root(&f, &a, &g, &b) else {
                continue;
            };
            self.model[i].1 = root;
            // The samples need not be affine or respect declared known bits.
            if expired() {
                return Ok(RepairResult::Deadline);
            }
            // Validate every declaration and assertion. This complete model
            // lets us check only the symbols of this slice, even in a large
            // persistent context.
            if self.model.iter().all(|(k, v)| satisfies_declared(cx, k, v))
                && cx
                    .eval(es, self.model.as_slice())?
                    .iter()
                    .all(|v| !v.is_zero())
            {
                return Ok(finish(RepairResult::Solved(self.model)));
            }
            self.model[i].1 = zero;
        }
        Ok(finish(RepairResult::Miss))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solve::{Config, DecidedBy, Solver, Status, complete};
    use crate::{KnownBits, ParseOptions, Width};

    fn attempt(
        cx: &mut Context,
        es: &[Expr],
        steps: u32,
        stop: Option<Deadline<'_>>,
    ) -> Option<Model> {
        let repair = Repair {
            model: complete(cx, es, &[]).unwrap(),
            fixed: vec![],
            partial: false,
            steps,
        };
        match repair.by_coordinate(cx, es, es[0], stop).unwrap() {
            RepairResult::Solved(m) => Some(m),
            RepairResult::Miss => None,
            RepairResult::Deadline if stop.is_some() => None,
            RepairResult::Deadline => panic!("no deadline was configured"),
        }
    }

    #[test]
    fn one_inverse_separates_exactly_the_distinct_affine_zero_sets() {
        for bits in 2..=4 {
            let width = Width::new(bits).unwrap();
            let n = 1u64 << bits;
            let value = |x| BitVec::wrapping_from_u64(width, x);
            for f in 0..n {
                for a in 0..n {
                    for g in 0..n {
                        for b in 0..n {
                            let differs = |x: u64| {
                                (f + a * x).is_multiple_of(n) != (g + b * x).is_multiple_of(n)
                            };
                            let root = separating_root(&value(f), &value(a), &value(g), &value(b));
                            match root {
                                Some(x) => assert!(differs(x.to_u64().unwrap())),
                                None => assert!(!(0..n).any(differs)),
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn even_slopes_leave_a_free_bit_at_wide_precisions() {
        for bits in [64, 65, 127, 128, 257, 512] {
            let width = Width::new(bits).unwrap();
            let value = |x| BitVec::wrapping_from_u64(width, x);
            let zero = value(0);
            let one = value(1);
            let w = u32::from(bits);
            let neg = |x| BitVec::un_unchecked(UnOp::Neg, &value(x));
            // 2*x = 6 and 4*x = 12 share the representative 3.
            let expected = bv_add(&value(3), &bv_shl(&one, w - 2));
            assert_eq!(
                separating_root(&neg(6), &value(2), &neg(12), &value(4)),
                Some(expected)
            );
            assert_eq!(
                separating_root(&neg(6), &value(2), &neg(18), &value(6)),
                None
            );
            assert_eq!(
                separating_root(&zero, &one, &zero, &value(2)),
                Some(bv_shl(&one, w - 1))
            );
            assert_eq!(separating_root(&zero, &zero, &zero, &one), Some(one));
            assert_eq!(separating_root(&one, &zero, &value(3), &value(4)), None);
        }
    }

    #[test]
    fn preserve_a_unique_root_allowed_by_a_sibling() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let e = cx
            .parse("((x & ~y) == 5) != (2 * (x & ~y) == 4)", &o)
            .unwrap();
        let odd = cx.parse("(x & 1) == 1", &o).unwrap();
        let m = attempt(&mut cx, &[e, odd], 100, None).unwrap();
        assert!(crate::solve::holds(&mut cx, &[e, odd], &m).unwrap());
    }

    #[test]
    fn shared_zero_requires_replay_and_obeys_declarations() {
        let mut cx = Context::new();
        let width = Width::new(127).unwrap();
        let o = ParseOptions::width(width);
        let x = cx.symbol("x", width).unwrap();
        let e = cx
            .parse("((x & ~y) == 0) != (2 * (x & ~y) == 0)", &o)
            .unwrap();
        let trap = cx
            .parse(
                "((x & ~(1 << 126)) == 0) != (2 * (x & ~(1 << 126)) == 0)",
                &o,
            )
            .unwrap();
        // Both predict the top bit. Clearing that bit in the second
        // predicate makes both tests true there.
        assert!(attempt(&mut cx, &[trap], 100, None).is_none());
        assert!(attempt(&mut cx, &[e], 6, None).is_none());
        let model = attempt(&mut cx, &[e], 7, None).unwrap();
        assert!(crate::solve::holds(&mut cx, &[e], &model).unwrap());
        let positive = cx.parse("x >=s 0", &o).unwrap();
        assert!(attempt(&mut cx, &[e, positive], 100, None).is_none());
        cx.declare_known(
            x,
            KnownBits::new(BitVec::smin(width), BitVec::zero(width)).unwrap(),
        )
        .unwrap();
        assert!(attempt(&mut cx, &[e], 100, None).is_none());
    }

    #[test]
    fn expired_coordinate_trial_neither_restarts_sampling_nor_keeps_a_model() {
        use crate::prove::Unknown;
        use std::cell::Cell;

        struct Ticks(Cell<u64>);
        impl crate::engine::Clock for Ticks {
            fn now_ticks(&self) -> u64 {
                self.0.set(self.0.get() + 1);
                self.0.get()
            }
        }

        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        // All ones solves the first query in the generic probe. The second
        // finds a model on its first coordinate, just before the last poll.
        let fallback = cx.parse("(5*(x&y) == -5) != (7*(x&y) == 40)", &o).unwrap();
        let direct = cx
            .parse("(5*((x^y)&~z) == 40) != (7*((x^y)&~z) == 40)", &o)
            .unwrap();
        let nonmatch = cx.parse("(x&y) == -1", &o).unwrap();
        let clock = Ticks(Cell::new(0));
        assert!(attempt(&mut cx, &[nonmatch], 100, Some(Deadline::new(&clock, 1))).is_none());
        assert_eq!(clock.0.get(), 0);

        let cfg = Config::default().with_quick(None).with_probes(1);
        for (e, limit) in [
            (fallback, 2),
            (fallback, 4),
            (fallback, 5),
            (direct, 4),
            (direct, 5),
        ] {
            let mut s = Solver::new(cfg.clone());
            s.assert(&cx, e).unwrap();
            let clock = Ticks(Cell::new(0));
            let stop = Deadline::new(&clock, limit);
            assert_eq!(
                s.check_within(&mut cx, &[], Some(stop)).unwrap(),
                Status::Unknown(Unknown::Deadline)
            );
            assert_eq!(clock.0.get(), limit);
            assert!(s.model().is_none());
            assert_eq!(s.check(&mut cx).unwrap(), Status::Sat);
            assert_eq!(s.decided_by(), Some(DecidedBy::Probe));
        }
    }

    #[test]
    fn changing_a_shared_input_repairs_both_word_tests() {
        for w in [
            Width::W64,
            Width::new(127).unwrap(),
            Width::new(257).unwrap(),
        ] {
            let mut cx = Context::new();
            let o = ParseOptions::width(w);
            let e = cx
                .parse(
                    "(5 * ((x ^ y) & ~z) == 40) != (7 * ((x ^ y) & ~z) == 40)",
                    &o,
                )
                .unwrap();
            let mut solver = Solver::new(
                Config::default()
                    .with_quick(None)
                    .with_halves(false)
                    .with_prove(
                        crate::prove::Config::default()
                            .with_simplify(false)
                            .with_max_nodes(1),
                    ),
            );
            solver.assert(&cx, e).unwrap();
            assert_eq!(solver.check(&mut cx).unwrap(), Status::Sat);
            assert_eq!(solver.decided_by(), Some(DecidedBy::Probe));
            assert_eq!(
                solver.value(&mut cx, e).unwrap(),
                Some(BitVec::from_bool(true))
            );
        }
    }

    #[test]
    fn sampled_odd_slopes_are_only_model_suggestions() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(127).unwrap());
        // At x=0,1 the slopes are 1,3. Zeroing the first at h makes both
        // words zero, contrary to the prediction. Try y next.
        let goal = |cx: &mut Context, extra| {
            cx.parse(
                &format!("(x == (1 << 125)) != ((x + 2 * (x & (x - 2)) {extra}) == (1 << 125))"),
                &o,
            )
            .unwrap()
        };
        let trap = goal(&mut cx, "");
        assert!(attempt(&mut cx, &[trap], 100, None).is_none());
        let open = goal(&mut cx, "+ y");
        let m = attempt(&mut cx, &[open], 100, None).unwrap();
        assert!(crate::solve::holds(&mut cx, &[open], &m).unwrap());
        let blocked = cx.parse("y == 0", &o).unwrap();
        assert!(attempt(&mut cx, &[open, blocked], 100, None).is_none());
        let y = cx.parse("y", &o).unwrap();
        let zero = BitVec::zero(cx.width(y).unwrap());
        cx.declare_known(y, KnownBits::constant(&zero)).unwrap();
        assert!(attempt(&mut cx, &[open], 100, None).is_none());
    }

    #[test]
    fn skipped_coordinates_and_empty_budgets_are_inconclusive() {
        struct Stop;
        impl crate::engine::Clock for Stop {
            fn now_ticks(&self) -> u64 {
                1
            }
        }
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let e = cx.parse("(3 * x == 12) ^ (x == 9)", &o).unwrap();
        assert!(attempt(&mut cx, &[e], 100, None).is_some());
        assert!(attempt(&mut cx, &[e], 0, None).is_none());
        assert!(attempt(&mut cx, &[e], 100, Some(Deadline::new(&Stop, 1))).is_none());
        for text in [
            "(3 * x == 12) == (x == 9)",
            "(2 * x == 6) != (6 * x == 18)",
            "(x + y + z + a + b == 7) != (x == 9)",
            "(trunc<8>(x) == 7:8) != (x == 9)",
        ] {
            let other = cx.parse(text, &o).unwrap();
            assert!(attempt(&mut cx, &[other], 100, None).is_none(), "{text}");
        }
    }
}
