//! Try a translated quadratic axis or separate two equalities on one input.
//! Only evaluation of the original slice can accept a proposed model.

use super::{
    BinOp, BitVec, Context, Deadline, Error, Expr, Model, Repair, RepairResult, UnOp, ctz_bv,
    fit_declared, odd_inverse,
};
use crate::engine::{Budget, budget::Meter, pass::WordQuadratic};
use crate::expr::OpCode;
use crate::facts::known::{bv_add, bv_and, bv_lshr, bv_shl, bv_xor, low_mask};

mod counts;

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
    /// One shared origin, then one sample, inversion and replay per input.
    fn coordinate_steps(&self) -> u32 {
        1 + 3 * self.model.len() as u32
    }

    fn small_slice(&self, cx: &Context, es: &[Expr], width: crate::Width) -> bool {
        self.model.len() <= 4
            && self.model.iter().all(|(_, v)| v.width() == width)
            && es.len() <= super::REPAIRS
            // Extension calls, floats and arrays follow the core operations.
            && es.iter().all(|e| cx.meta[e.index() as usize].ops < 1u128 << OpCode::Ext1o0 as u8)
    }

    /// Fill declared bits, including high bits discarded by a common
    /// factor or left free in a root class. This can change significant
    /// bits too, so always check the whole original slice afterwards.
    fn fit_and_replay(&mut self, cx: &mut Context, es: &[Expr]) -> Result<bool, Error> {
        if cx.declaration_revision != 0 {
            for (key, value) in &mut self.model {
                *value = fit_declared(cx, key, *value);
            }
        }
        Ok(cx
            .eval(es, self.model.as_slice())?
            .iter()
            .all(|v| !v.is_zero()))
    }

    fn translated_axis(
        mut self,
        cx: &mut Context,
        es: &[Expr],
        failed: Expr,
        deadline: Option<Deadline<'_>>,
    ) -> Result<RepairResult, Error> {
        let meta = cx.meta[failed.index() as usize];
        if meta.ops & (1u128 << OpCode::Mul as u8) == 0 {
            return Ok(RepairResult::Miss);
        }
        let mut n = cx.node(failed.index());
        if cx.is_const(n.a) {
            std::mem::swap(&mut n.a, &mut n.b);
        }
        // This terminal trial reserves one step for replay. A repair step
        // allows a whole DAG evaluation. Its height bounds the node count
        // from below, so even this smaller allowance fits the remaining work.
        let work = u64::from(self.steps.saturating_sub(1)) * u64::from(meta.height);
        if work < WordQuadratic::MIN_EMPTY_WORK || !cx.is_const(n.b) {
            return Ok(RepairResult::Miss);
        }
        let field = WordQuadratic::observation(cx, n.a, n.b);
        let word = field.as_ref().map_or(n.a, |p| p.0);
        if !WordQuadratic::standalone(cx, word) || !self.small_slice(cx, es, cx.width_of(word)) {
            return Ok(RepairResult::Miss);
        }
        let budget = Budget::ZERO.with_pass_work(work.min(WordQuadratic::MAX_AXIS_WORK));
        let mut meter = Meter::new(budget, deadline);
        let proposals = if let Some((source, mask, target)) = field {
            [
                WordQuadratic::field_model(cx, source, mask, target, &mut meter),
                None,
            ]
        } else {
            // Only offer the linked trial when the capped construction
            // allowance leaves a second full replay in the repair budget.
            let scope =
                if work.saturating_sub(u64::from(meta.height)) >= WordQuadratic::MAX_AXIS_WORK {
                    es
                } else {
                    &[]
                };
            WordQuadratic::axis_models(cx, n.a, n.b, scope, &mut meter).unwrap_or_default()
        };
        if meter.deadline_now().is_err() {
            return Ok(RepairResult::Deadline);
        }
        for proposal in proposals.into_iter().flatten() {
            for (id, value) in proposal {
                let Some((_, slot)) = self.model.iter_mut().find(|(k, v)| {
                    v.width() == value.width() && cx.find_symbol(k).is_some_and(|s| s.index() == id)
                }) else {
                    return Ok(RepairResult::Miss);
                };
                *slot = value;
            }
            let valid = self.fit_and_replay(cx, es)?;
            if meter.deadline_now().is_err() {
                return Ok(RepairResult::Deadline);
            }
            if valid {
                return Ok(RepairResult::Solved(self.model));
            }
        }
        Ok(RepairResult::Miss)
    }

    pub(super) fn by_coordinate(
        mut self,
        cx: &mut Context,
        es: &[Expr],
        failed: Expr,
        deadline: Option<Deadline<'_>>,
    ) -> Result<RepairResult, Error> {
        use OpCode::{Eq, Ne, Xor};
        let root = cx.node(failed.index());
        if !matches!(root.op, Eq | Ne | Xor) {
            return if root.op == OpCode::Not {
                self.by_boundary(cx, es, failed, deadline)
            } else {
                Ok(RepairResult::Miss)
            };
        }
        if cx.wid(root.a) != 1 {
            return if root.op == Eq {
                self.translated_axis(cx, es, failed, deadline)
            } else {
                Ok(RepairResult::Miss)
            };
        }
        if self.model.len() == 2
            && cx.meta[failed.index() as usize].ops & (1u128 << OpCode::Select as u8) != 0
        {
            match self.by_count_words(cx, es, failed, deadline)? {
                RepairResult::Miss => (),
                answer => return Ok(answer),
            }
        }
        let (l, r) = (cx.node(root.a), cx.node(root.b));
        if !matches!(l.op, Eq | Ne)
            || !matches!(r.op, Eq | Ne)
            // We want the two *equalities* to have different truth values.
            || (root.op == Eq) == (l.op == r.op)
            || cx.wid(l.a) <= 1
            || cx.wid(l.a) != cx.wid(r.a)
        {
            return self.by_boundary(cx, es, failed, deadline);
        }

        // Reserve one origin, then at most one sample, inversion and replay
        // per coordinate from the unused repair steps. This is the last trial.
        let width = cx.width(cx.handle(l.a))?;
        let expired = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        if !self.small_slice(cx, es, width) || self.steps < self.coordinate_steps() {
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
            if self.fit_and_replay(cx, es)? {
                return Ok(finish(RepairResult::Solved(self.model)));
            }
            // Projection can also change the other coordinates. Keep
            // every sample relative to the same unconstrained origin.
            for (_, v) in &mut self.model {
                *v = zero;
            }
        }
        Ok(finish(RepairResult::Miss))
    }
}

/// A single attempt to cross the first bit visible to one predicate.
/// All proposals must still satisfy the original assertions together.
struct Boundary {
    seed: BitVec,
    first: (u32, BitVec),
    second: Option<(u32, BitVec)>,
}

impl Boundary {
    fn read(cx: &Context, id: u32) -> Option<Self> {
        use OpCode::*;
        let n = cx.node(id);
        if cx.meta[id as usize].ops & (1u128 << Mul as u8) == 0 {
            return None;
        }
        if matches!(n.op, Ne | Xor) {
            for (lhs, rhs) in [(n.a, n.b), (n.b, n.a)] {
                let whole = cx.node(lhs);
                let mut part = cx.node(rhs);
                if whole.op != Eq || !cx.const_val(whole.b).is_some_and(|v| v.is_zero()) {
                    continue;
                }
                if part.op == Or {
                    let other = cx.node(part.b);
                    part = cx.node(part.a);
                    if part.op != Eq || other.op != Eq || cx.wid(part.a) != cx.wid(other.a) {
                        continue;
                    }
                }
                if part.op != Eq || !cx.const_val(part.b).is_some_and(|v| v.is_zero()) {
                    continue;
                }
                let low = cx.node(part.a);
                let w = cx.width_of(whole.a);
                let p = cx.width_of(part.a);
                if low.op == Extract
                    && low.b == 0
                    && cx.width_of(low.a) == w
                    && (w.bits().div_ceil(2)..w.bits()).contains(&p.bits())
                    && WordQuadratic::standalone(cx, whole.a)
                {
                    // Odd scale preserves the high bit modulo 2^p. Move
                    // just outside the proposed prefix, keeping p-1 zeros.
                    return Some(Self {
                        seed: BitVec::zero(w),
                        first: (part.a, BitVec::smin(p)),
                        second: None,
                    });
                }
            }
        }
        if n.op != Not {
            return None;
        }
        let gate = cx.node(n.a);
        if gate.op != Or {
            return None;
        }
        let (a, b) = (cx.node(gate.a), cx.node(gate.b));
        let premise = match (a.op, b.op) {
            (Ne, Eq) => a,
            (Eq, Ne) => b,
            _ => return None,
        };
        let (a, b) = (cx.node(premise.a), cx.node(premise.b));
        let (scale, shift) = match (a.op, b.op) {
            (Mul, Shl) => (a, b),
            (Shl, Mul) => (b, a),
            _ => return None,
        };
        // For k*U = V<<d, the lowest nonzero U at odd k is 2^d.
        // Set V to k and leave other enabling masks at all ones.
        let masked = cx.node(scale.a);
        if masked.op != And {
            return None;
        }
        let k = cx.const_val(scale.b)?;
        let d = u16::try_from(cx.const_val(shift.b)?.to_u64()?).ok()?;
        if k.bit(0) != Some(true)
            || d == 0
            || d >= k.width().bits()
            || !cx.const_val(masked.b)?.bit(d)?
        {
            return None;
        }
        let u = bv_shl(&BitVec::one(k.width()), u32::from(d));
        Some(Self {
            seed: BitVec::ones(k.width()),
            first: (scale.a, u),
            second: Some((shift.a, k)),
        })
    }
}

impl Repair {
    fn by_boundary(
        mut self,
        cx: &mut Context,
        es: &[Expr],
        failed: Expr,
        deadline: Option<Deadline<'_>>,
    ) -> Result<RepairResult, Error> {
        let Some(plan) = Boundary::read(cx, failed.index()) else {
            return Ok(RepairResult::Miss);
        };
        if self.steps < 2 || !self.small_slice(cx, es, plan.seed.width()) {
            return Ok(RepairResult::Miss);
        }
        let expired = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        // Keep one step for replay, and bound the combined inverse walk.
        self.steps = (self.steps - 1).min(16);
        self.fixed.clear();
        for (_, v) in &mut self.model {
            *v = plan.seed;
        }
        for (i, t) in std::iter::once(plan.first).chain(plan.second) {
            if expired() {
                return Ok(RepairResult::Deadline);
            }
            let expr = cx.handle(i);
            let ok = self.set(cx, expr, t)?;
            if expired() {
                return Ok(RepairResult::Deadline);
            }
            if !ok {
                return Ok(RepairResult::Miss);
            }
        }
        let valid = self.fit_and_replay(cx, es)?;
        Ok(if expired() {
            RepairResult::Deadline
        } else if valid {
            RepairResult::Solved(self.model)
        } else {
            RepairResult::Miss
        })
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
    fn translated_axes_obey_the_repair_budget_and_original_scope() {
        let mut cx = Context::new();
        let width = Width::new(37).unwrap();
        let o = ParseOptions::width(width);
        let x = cx.symbol("x", width).unwrap();
        // 32*(7*X² - 3*X*Y + 13*Y²), X=x-17, Y=y+21. The target
        // requires both X and Y divisible by 2^13. Neither original
        // axis through zero contains a model.
        let lhs = "224*x*x - 96*x*y + 416*y*y - 9632*x + 19104*y + 282464";
        let e = cx.parse(&format!("27917287424 == {lhs}"), &o).unwrap();
        let impossible = cx.parse(&format!("{lhs} == 4294967296"), &o).unwrap();
        let blocked = cx.parse("x == 0", &o).unwrap();
        assert!(attempt(&mut cx, &[e], 1, None).is_none());
        assert!(attempt(&mut cx, &[impossible], 100, None).is_none());
        let model = attempt(&mut cx, &[e], 100, None).unwrap();
        assert!(crate::solve::holds(&mut cx, &[e], &model).unwrap());
        assert!(attempt(&mut cx, &[e, blocked], 100, None).is_none());
        // Removing the common 32 leaves five high bits unconstrained.
        let high = KnownBits::new(BitVec::zero(width), BitVec::smin(width)).unwrap();
        cx.declare_known(x, high).unwrap();
        let model = attempt(&mut cx, &[e], 100, None).unwrap();
        assert!(crate::solve::holds(&mut cx, &[e], &model).unwrap());
        assert!(attempt(&mut cx, &[e, blocked], 100, None).is_none());
        cx.declare_known(x, KnownBits::constant(&BitVec::zero(width)))
            .unwrap();
        assert!(attempt(&mut cx, &[e], 100, None).is_none());
    }

    #[test]
    fn translated_square_observes_only_the_remaining_unit_bits() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(97).unwrap());
        // After removing the common 2^7, only two unit bits survive.
        let lhs = "1152 * (x + 11*y - 9) * (x + 11*y - 9)";
        let e = cx
            .parse(&format!("{lhs} == 39614081257132168796771975168"), &o)
            .unwrap();
        let bad = cx
            .parse(&format!("{lhs} == 118842243771396506390315925504"), &o)
            .unwrap();
        let model = attempt(&mut cx, &[e], 100, None).unwrap();
        assert!(crate::solve::holds(&mut cx, &[e], &model).unwrap());
        assert!(attempt(&mut cx, &[bad], 100, None).is_none());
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
    fn declared_bits_are_fitted_for_replay_only() {
        let mut cx = Context::new();
        let w = Width::new(127).unwrap();
        let o = ParseOptions::width(w);
        let x = cx.symbol("x", w).unwrap();
        let y = cx.symbol("y", w).unwrap();
        let z = cx.symbol("z", w).unwrap();
        let e = cx.parse("let t=(x|y)&~z; (t==0)!=(2*t==0)", &o).unwrap();
        let blocked = cx.parse("z==0", &o).unwrap();
        let zero = BitVec::zero(w);
        cx.declare_known(z, KnownBits::new(zero, BitVec::one(w)).unwrap())
            .unwrap();
        for frozen in [x, y] {
            // When the frozen symbol is tried first, its trial fails.
            // Retaining the projected z=1 would erase the next unit sample.
            cx.declare_known(frozen, KnownBits::constant(&zero))
                .unwrap();
            assert!(attempt(&mut cx, &[e], 9, None).is_none());
            let model = attempt(&mut cx, &[e], 10, None).unwrap();
            assert!(crate::solve::holds(&mut cx, &[e], &model).unwrap());
            assert!(attempt(&mut cx, &[e, blocked], 10, None).is_none());
            cx.declare_known(frozen, KnownBits::unknown(w)).unwrap();
        }
        // The only separating bit of t is now masked out.
        cx.declare_known(z, KnownBits::new(zero, BitVec::smin(w)).unwrap())
            .unwrap();
        assert!(attempt(&mut cx, &[e], 10, None).is_none());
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
        // Include expiry just after the translated model's final evaluation.
        let axis = cx.parse("5*(x+7)*(x+7) == 5120", &o).unwrap();
        let mut trial = Solver::new(cfg.clone());
        trial.assert(&cx, axis).unwrap();
        let stop = Deadline::new(&clock, u64::MAX);
        assert_eq!(
            trial.check_within(&mut cx, &[], Some(stop)).unwrap(),
            Status::Sat
        );
        assert_eq!(trial.decided_by(), Some(DecidedBy::Probe));
        let last = clock.0.get();
        assert!(last >= 3);
        for (e, limit) in [
            (axis, last),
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
    fn replay_outside_a_projected_root() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(17).unwrap());
        for (slope, expect) in [(19, true), (35, false)] {
            let formula = format!(
                "let l=x+(-3)*y-5; let r=x+(-{slope})*y-21; (11*l*r==0)!=((trunc<13>(-7*l)==0:13)|(trunc<13>(13*r)==0:13))"
            );
            let e = cx.parse(&formula, &o).unwrap();
            let model = attempt(&mut cx, &[e], 20, None);
            assert_eq!(model.is_some(), expect);
            if let Some(model) = model {
                assert!(crate::solve::holds(&mut cx, &[e], &model).unwrap());
            }
        }
    }

    #[test]
    fn replay_first_shifted_mask_bit() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(16).unwrap());
        let blocked = cx.parse("r==0", &o).unwrap();
        for (shift, expect) in [(7, true), (8, false)] {
            let formula = format!(
                "let u=(x^y)&0xa5a5; let v=(z+2)<<8; ~((5*u!=v)|((-15*u+((r&u)<<{shift}))==(-3*v)))"
            );
            let e = cx.parse(&formula, &o).unwrap();
            let model = attempt(&mut cx, &[e], 20, None);
            assert_eq!(model.is_some(), expect);
            if let Some(model) = model {
                assert!(crate::solve::holds(&mut cx, &[e], &model).unwrap());
            }
            assert!(attempt(&mut cx, &[e, blocked], 20, None).is_none());
        }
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
