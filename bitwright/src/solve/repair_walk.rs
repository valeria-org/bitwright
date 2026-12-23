//! Bounded word-level model repair. A failed inverse may try another operand.
//! Keep those alternatives on an explicit stack so a long expression uses
//! the same call stack as one step, even with optimizations disabled.

use super::{
    BinOp, BitVec, CmpOp, Context, Error, Expr, Repair, UnOp, odd_inverse, satisfies_declared,
};
use crate::View;

enum Goal {
    Make(Expr, bool),
    Set(Expr, BitVec),
    Done(bool),
}

/// Which value to try on either side of a comparison. Non-strict bounds
/// are met by equality. Reverse the operands to negate an ordering.
enum Relation {
    Equal,
    Different,
    Less { signed: bool },
}

impl Relation {
    fn adjacent(&self, x: BitVec, above: bool) -> Option<BitVec> {
        let w = x.width();
        let op = match *self {
            Self::Equal => return Some(x),
            Self::Different => BinOp::Add,
            Self::Less { signed } => {
                let (min, max) = if signed {
                    (BitVec::smin(w), BitVec::smax(w))
                } else {
                    (BitVec::zero(w), BitVec::ones(w))
                };
                match above {
                    true if x != max => BinOp::Add,
                    false if x != min => BinOp::Sub,
                    _ => return None,
                }
            }
        };
        BitVec::apply_bin(op, &x, &BitVec::one(w)).ok()
    }
}

enum Frame {
    // Successful left operand requires a second, then a check on the first.
    Both(Expr, Expr, bool, usize),
    Low(Expr, BitVec, Expr, BitVec, usize),
    Check(Expr, BitVec, usize),
    // Try the right operand on failure.
    Either(Expr, bool, usize),
    Compare(Relation, Expr, Expr),
    Binary(BinOp, Expr, Expr, BitVec),
    RestorePartial,
}

#[derive(Default)]
struct Path {
    pending: Vec<Frame>,
    // Each write appends one fixed symbol. Restoring the previous value
    // and popping that entry also handles two writes to the same symbol.
    undo: Vec<(usize, BitVec)>,
    // A masked write preserves the unused bits of its operand.
    partial: bool,
}

impl Path {
    fn part(&mut self, e: Expr, target: BitVec) -> Goal {
        if !self.partial {
            self.partial = true;
            self.pending.push(Frame::RestorePartial);
        }
        Goal::Set(e, target)
    }

    fn rollback(&mut self, repair: &mut Repair, mark: usize) -> Goal {
        for (i, old) in self.undo.drain(mark..).rev() {
            repair.model[i].1 = old;
            repair.fixed.pop();
        }
        Goal::Done(false)
    }
}

impl Repair {
    pub(super) fn make(&mut self, cx: &mut Context, e: Expr, want: bool) -> Result<bool, Error> {
        let mut path = Path::default();
        let mut goal = Goal::Make(e, want);
        loop {
            goal = match goal {
                Goal::Done(ok) => {
                    let Some(frame) = path.pending.pop() else {
                        return Ok(ok);
                    };
                    self.resume(cx, frame, ok, &mut path)?
                }
                // A failed descent must still unwind checks and undo writes.
                _ if self.steps == 0 => Goal::Done(false),
                Goal::Make(a, truth) => {
                    self.steps -= 1;
                    self.predicate(cx, a, truth, &mut path)?
                }
                Goal::Set(a, value) => {
                    self.steps -= 1;
                    self.assign(cx, a, value, &mut path)?
                }
            };
        }
    }

    fn ensure(&self, cx: &mut Context, e: Expr, want: bool) -> Result<Goal, Error> {
        Ok(if self.value(cx, e)?.is_zero() != want {
            Goal::Done(true)
        } else {
            Goal::Make(e, want)
        })
    }

    fn resume(
        &mut self,
        cx: &mut Context,
        frame: Frame,
        ok: bool,
        path: &mut Path,
    ) -> Result<Goal, Error> {
        Ok(match frame {
            Frame::Both(a, b, want, mark) => {
                if !ok {
                    return Ok(path.rollback(self, mark));
                }
                path.pending
                    .push(Frame::Check(a, BitVec::from_bool(want), mark));
                self.ensure(cx, b, want)?
            }
            Frame::Low(e, target, lo, low, mark) => {
                if !ok {
                    return Ok(path.rollback(self, mark));
                }
                path.pending.push(Frame::Check(e, target, mark));
                path.part(lo, low)
            }
            Frame::Check(e, target, mark) => {
                if ok && self.value(cx, e)? == target {
                    Goal::Done(true)
                } else {
                    path.rollback(self, mark)
                }
            }
            Frame::RestorePartial => {
                path.partial = false;
                Goal::Done(ok)
            }
            _ if ok => Goal::Done(true),
            Frame::Either(b, want, mark) => {
                path.rollback(self, mark);
                Goal::Make(b, want)
            }
            Frame::Compare(relation, l, r) => match relation.adjacent(self.value(cx, l)?, true) {
                Some(t) => Goal::Set(r, t),
                None => Goal::Done(false),
            },
            Frame::Binary(op, a, b, target) => {
                let av = self.value(cx, a)?;
                let through_b = match op {
                    BinOp::Add => BitVec::apply_bin(BinOp::Sub, &target, &av),
                    BinOp::Sub => BitVec::apply_bin(BinOp::Sub, &av, &target),
                    _ => BitVec::apply_bin(BinOp::Xor, &target, &av),
                };
                match through_b {
                    Ok(t) => Goal::Set(b, t),
                    Err(_) => Goal::Done(false),
                }
            }
        })
    }

    fn predicate(
        &self,
        cx: &mut Context,
        e: Expr,
        want: bool,
        path: &mut Path,
    ) -> Result<Goal, Error> {
        Ok(match cx.view(e)? {
            View::Un(UnOp::Not, a) => Goal::Make(a, !want),
            View::Bin(op @ (BinOp::And | BinOp::Or), a, b) => {
                let mark = path.undo.len();
                if (op == BinOp::And) == want {
                    path.pending.push(Frame::Both(a, b, want, mark));
                    self.ensure(cx, a, want)?
                } else if self.value(cx, a)?.is_zero() != want
                    || self.value(cx, b)?.is_zero() != want
                {
                    Goal::Done(true)
                } else {
                    path.pending.push(Frame::Either(b, want, mark));
                    Goal::Make(a, want)
                }
            }
            View::Cmp(op, l, r) => {
                if self.value(cx, e)?.is_zero() != want {
                    return Ok(Goal::Done(true));
                }
                let (relation, swap) = match (op, want) {
                    (CmpOp::Eq, true) | (CmpOp::Ne, false) => (Relation::Equal, false),
                    (CmpOp::Eq, false) | (CmpOp::Ne, true) => (Relation::Different, false),
                    (CmpOp::Ule | CmpOp::Sle, true) | (CmpOp::Ult | CmpOp::Slt, false) => {
                        (Relation::Equal, !want)
                    }
                    (CmpOp::Ult, true) | (CmpOp::Ule, false) => {
                        (Relation::Less { signed: false }, !want)
                    }
                    (CmpOp::Slt, true) | (CmpOp::Sle, false) => {
                        (Relation::Less { signed: true }, !want)
                    }
                };
                let (l, r) = if swap { (r, l) } else { (l, r) };
                let below = relation.adjacent(self.value(cx, r)?, false);
                path.pending.push(Frame::Compare(relation, l, r));
                match below {
                    Some(t) => Goal::Set(l, t),
                    None => Goal::Done(false),
                }
            }
            _ => Goal::Set(e, BitVec::from_bool(want)),
        })
    }

    fn assign(
        &mut self,
        cx: &mut Context,
        e: Expr,
        target: BitVec,
        path: &mut Path,
    ) -> Result<Goal, Error> {
        let w = target.width();
        let bin = |op: BinOp, a: &BitVec, b: &BitVec| BitVec::apply_bin(op, a, b).ok();
        // (Of one width: the operands of one operator.)
        let and = |a: &BitVec, b: &BitVec| BitVec::apply_bin(BinOp::And, a, b).unwrap_or(*a);
        let or = |a: &BitVec, b: &BitVec| BitVec::apply_bin(BinOp::Or, a, b).unwrap_or(*a);
        let not = |a: &BitVec| BitVec::apply_un(UnOp::Not, a).unwrap_or(*a);
        Ok(match cx.view(e)? {
            View::Const(v) => Goal::Done(v == target),
            View::Sym(id) => {
                let Some(key) = cx.symbol_key(id).cloned() else {
                    return Ok(Goal::Done(false));
                };
                if !satisfies_declared(cx, &key, &target) {
                    return Ok(Goal::Done(false));
                }
                let Some((i, slot)) = self
                    .model
                    .iter_mut()
                    .enumerate()
                    .find(|(_, (k, _))| *k == key)
                else {
                    return Ok(Goal::Done(false));
                };
                // A second value is one that keeps what the first was given for (a mask, an
                // extract and a shift change the bits they read and leave the others); a
                // third is not tried.
                let given = self.fixed.iter().filter(|k| **k == key).count();
                if given >= 2 || (given == 1 && !path.partial) {
                    return Ok(Goal::Done(slot.1 == target));
                }
                path.undo.push((i, slot.1));
                slot.1 = target;
                self.fixed.push(key);
                Goal::Done(true)
            }
            View::Un(op @ (UnOp::Not | UnOp::Neg), a) => match BitVec::apply_un(op, &target) {
                Ok(t) => Goal::Set(a, t),
                Err(_) => Goal::Done(false),
            },
            View::Bin(op @ (BinOp::Add | BinOp::Sub | BinOp::Xor), a, b) => {
                // Through either operand, the other as it is now.
                let bv = self.value(cx, b)?;
                let through_a = match op {
                    BinOp::Add => bin(BinOp::Sub, &target, &bv),
                    BinOp::Sub => bin(BinOp::Add, &target, &bv),
                    _ => bin(BinOp::Xor, &target, &bv),
                };
                path.pending.push(Frame::Binary(op, a, b, target));
                if let Some(t) = through_a
                    && cx.as_const(a)?.is_none()
                {
                    Goal::Set(a, t)
                } else {
                    Goal::Done(false)
                }
            }
            View::Bin(BinOp::Mul, a, b) => {
                let (c, x) = match (cx.as_const(a)?, cx.as_const(b)?) {
                    (Some(c), None) => (c, b),
                    (None, Some(c)) => (c, a),
                    _ => return Ok(Goal::Done(false)),
                };
                let Some(inv) = odd_inverse(&c) else {
                    return Ok(Goal::Done(false));
                };
                match bin(BinOp::Mul, &target, &inv) {
                    Some(t) => Goal::Set(x, t),
                    None => Goal::Done(false),
                }
            }
            View::Bin(op @ (BinOp::And | BinOp::Or), a, b) => {
                // A mask: the bits it lets through as asked, the others as they are.
                let (m, x) = match (cx.as_const(a)?, cx.as_const(b)?) {
                    (Some(m), None) => (m, b),
                    (None, Some(m)) => (m, a),
                    _ => return Ok(Goal::Done(false)),
                };
                let through = if op == BinOp::And { m } else { not(&m) };
                let fits = if op == BinOp::And {
                    and(&target, &not(&m)).is_zero()
                } else {
                    and(&target, &m) == m
                };
                if !fits {
                    return Ok(Goal::Done(false));
                }
                let xv = self.value(cx, x)?;
                let t = or(&and(&target, &through), &and(&xv, &not(&through)));
                path.part(x, t)
            }
            View::Bin(op @ (BinOp::Shl | BinOp::LShr), a, k) => {
                let Some(k) = cx.as_const(k)? else {
                    return Ok(Goal::Done(false));
                };
                // The bits shifted in are zero in the target, or there is no such operand;
                // the bits shifted out stay as they are.
                let back = if op == BinOp::Shl {
                    BinOp::LShr
                } else {
                    BinOp::Shl
                };
                let Some(t) = bin(back, &target, &k) else {
                    return Ok(Goal::Done(false));
                };
                if bin(op, &t, &k) != Some(target) {
                    return Ok(Goal::Done(false));
                }
                let av = self.value(cx, a)?;
                let Some(kept) = bin(op, &BitVec::ones(w), &k).and_then(|m| bin(back, &m, &k))
                else {
                    return Ok(Goal::Done(false));
                };
                path.part(a, or(&and(&t, &kept), &and(&av, &not(&kept))))
            }
            View::Zext(a) | View::Sext(a) => {
                let narrow = cx.width(a)?;
                let Ok(t) = target.trunc(narrow) else {
                    return Ok(Goal::Done(false));
                };
                let back = if matches!(cx.view(e)?, View::Zext(_)) {
                    t.zext(w)
                } else {
                    t.sext(w)
                };
                if back.ok() != Some(target) {
                    return Ok(Goal::Done(false));
                }
                Goal::Set(a, t)
            }
            View::Extract { lo, src } => {
                // The source as it is, with these bits as asked.
                let sv = self.value(cx, src)?;
                let sw = sv.width();
                let (Ok(wide), Ok(ones)) = (target.zext(sw), BitVec::ones(w).zext(sw)) else {
                    return Ok(Goal::Done(false));
                };
                let by = BitVec::wrapping_from_u64(sw, u64::from(lo));
                let (Some(field), Some(place)) =
                    (bin(BinOp::Shl, &wide, &by), bin(BinOp::Shl, &ones, &by))
                else {
                    return Ok(Goal::Done(false));
                };
                path.part(src, or(&and(&sv, &not(&place)), &field))
            }
            View::Concat { hi, lo } => {
                let (hw, lw) = (cx.width(hi)?, cx.width(lo)?);
                let (Ok(h), Ok(l)) = (target.extract(lw.bits(), hw), target.extract(0, lw)) else {
                    return Ok(Goal::Done(false));
                };
                path.pending
                    .push(Frame::Low(e, target, lo, l, path.undo.len()));
                path.part(hi, h)
            }
            View::Select { cond, then, els } => {
                let c = self.value(cx, cond)?;
                Goal::Set(if c.is_zero() { els } else { then }, target)
            }
            // Only a comparison can switch back to predicate repair here.
            // Passing an unsupported one-bit leaf back to Make would
            // alternate between the same two goals until the budget ran out.
            View::Cmp(..) => Goal::Make(e, !target.is_zero()),
            _ => Goal::Done(false),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        FpFormat, Width,
        fp::FpCmpOp,
        solve::{REPAIR_STEPS, complete},
    };

    fn attempt(cx: &mut Context, e: Expr) -> Repair {
        Repair {
            model: complete(cx, &[e], &[]).unwrap(),
            fixed: vec![],
            steps: REPAIR_STEPS,
        }
    }

    #[test]
    fn unsupported_predicate_leaves_the_budget_for_an_alternative() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W32).unwrap();
        let z = cx.symbol("z", Width::W32).unwrap();
        let lt = cx.fp_cmp(FpFormat::F32, FpCmpOp::Lt, x, z).unwrap();
        assert!(matches!(cx.view(lt).unwrap(), View::Fp { .. }));
        let y = cx.symbol("y", Width::W1).unwrap();
        let either = cx.bin(BinOp::Or, lt, y).unwrap();
        let mut r = attempt(&mut cx, either);
        assert!(!r.make(&mut cx, lt, true).unwrap());
        assert_eq!(r.steps, REPAIR_STEPS - 2);
        assert!(r.fixed.is_empty());
        assert!(r.make(&mut cx, either, true).unwrap());
        assert!(!r.value(&mut cx, either).unwrap().is_zero());
    }

    #[test]
    fn a_long_chain_of_inverses_obeys_the_step_limit() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W32).unwrap();
        let one = cx.one(Width::W32).unwrap();
        let mask = cx.constant_u64(Width::W32, 13).unwrap();
        let mut word = x;
        for _ in 0..120 {
            word = cx.bin(BinOp::Add, word, one).unwrap();
            word = cx.bin(BinOp::Xor, word, mask).unwrap();
        }
        let e = cx.cmp(CmpOp::Eq, word, one).unwrap();
        let mut r = attempt(&mut cx, e);
        r.steps = 200;
        assert!(!r.make(&mut cx, e, true).unwrap());
        assert_eq!(r.steps, 0);
        assert!(r.fixed.is_empty());
        r.steps = REPAIR_STEPS;
        assert!(r.make(&mut cx, e, true).unwrap());
        assert!(!r.value(&mut cx, e).unwrap().is_zero());
        assert_eq!(r.fixed.len(), 1);
    }

    #[test]
    fn a_failed_concatenation_restores_both_writes_and_previous_fixes() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let one = cx.one(Width::W8).unwrap();
        let prev = cx.cmp(CmpOp::Eq, y, one).unwrap();
        let pair = cx.concat(x, x).unwrap();
        let mismatch = cx.constant_u64(Width::W16, 0xabcd).unwrap();
        let bad = cx.cmp(CmpOp::Eq, pair, mismatch).unwrap();
        let both = cx.bin(BinOp::And, prev, bad).unwrap();
        let mut r = attempt(&mut cx, both);
        assert!(r.make(&mut cx, prev, true).unwrap());
        let model = r.model.clone();
        let fixed = r.fixed.clone();
        for steps in [3, REPAIR_STEPS] {
            r.steps = steps;
            assert!(!r.make(&mut cx, bad, true).unwrap());
            assert_eq!(r.model, model);
            assert_eq!(r.fixed, fixed);
        }
        let mut r = attempt(&mut cx, both);
        assert!(!r.make(&mut cx, both, true).unwrap());
        assert!(r.fixed.is_empty());
        assert!(r.model.iter().all(|(_, v)| v.is_zero()));
    }
}
