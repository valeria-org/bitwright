//! Try to separate two word equalities by changing one input at a time.
//! Samples suggest a model. Only evaluation of the original slice can accept it.

use super::{
    BinOp, BitVec, Context, Deadline, Error, Expr, Model, Repair, UnOp, eval_in, holds, odd_inverse,
};
use crate::expr::OpCode;

impl Repair {
    pub(super) fn by_coordinate(
        mut self,
        cx: &mut Context,
        es: &[Expr],
        failed: Expr,
        deadline: Option<Deadline<'_>>,
    ) -> Result<Option<Model>, Error> {
        use OpCode::{Eq, Ne, Xor};
        let root = cx.node(failed.index());
        if !matches!(root.op, Eq | Ne | Xor) || cx.wid(root.a) != 1 {
            return Ok(None);
        }
        let (l, r) = (cx.node(root.a), cx.node(root.b));
        if !matches!(l.op, Eq | Ne)
            || !matches!(r.op, Eq | Ne)
            // We want the two *equalities* to have different truth values.
            || (root.op == Eq) == (l.op == r.op)
            || cx.wid(l.a) <= 1
            || cx.wid(l.a) != cx.wid(r.a)
        {
            return Ok(None);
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
            || expired()
        {
            return Ok(None);
        }
        let words = [l.a, l.b, r.a, r.b].map(|i| cx.handle(i));
        let difference = |cx: &mut Context, model: &Model| -> Result<_, Error> {
            let v = eval_in(cx, &words, model)?;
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
        if f.is_zero() && g.is_zero() {
            return Ok(None);
        }
        for i in 0..self.model.len() {
            if expired() {
                return Ok(None);
            }
            self.model[i].1 = BitVec::one(width);
            let (f1, g1) = difference(cx, &self.model)?;
            self.model[i].1 = zero;
            let a = BitVec::apply_bin(BinOp::Sub, &f1, &f)?;
            let b = BitVec::apply_bin(BinOp::Sub, &g1, &g)?;
            // For f+a*x, g+b*x an odd slope gives a unique root. At that
            // root the other word is nonzero iff g*a != f*b modulo 2^W.
            if BitVec::apply_bin(BinOp::Mul, &g, &a)? == BitVec::apply_bin(BinOp::Mul, &f, &b)? {
                continue;
            }
            let (base, slope) = if a.bit(0) == Some(true) {
                (f, a)
            } else {
                (g, b)
            };
            let Some(inv) = odd_inverse(&slope) else {
                continue;
            };
            let neg = BitVec::apply_un(UnOp::Neg, &base)?;
            self.model[i].1 = BitVec::apply_bin(BinOp::Mul, &neg, &inv)?;
            // The samples need not be affine or respect declared known bits.
            if !expired() && holds(cx, es, &self.model)? {
                return Ok(Some(self.model));
            }
            self.model[i].1 = zero;
        }
        Ok(None)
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
        repair.by_coordinate(cx, es, es[0], stop).unwrap()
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
        assert!(holds(&mut cx, &[open], &m).unwrap());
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
            "(2 * x == 6) != (4 * x == 8)",
            "(x + y + z + a + b == 7) != (x == 9)",
            "(trunc<8>(x) == 7:8) != (x == 9)",
        ] {
            let other = cx.parse(text, &o).unwrap();
            assert!(attempt(&mut cx, &[other], 100, None).is_none(), "{text}");
        }
    }
}
