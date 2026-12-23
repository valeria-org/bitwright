//! Try one more model when independent integer guards would reject
//! otherwise useful floating-point seeds. Choose a value satisfying
//! simple bounds on each free word and replay the whole assignment.
//! No constraint is removed and a failed hint proves nothing.

use super::{BitVec, Chain, Context, Counter, Expr, IdMap, IdSet, Meter, OpCode, Seed, prove};
use crate::{BinOp, CmpOp, Width};

// Signed and unsigned comparisons are each monotone within either
// half. Their conjunction can leave a separate interval in each half.
struct Domain([Option<[BitVec; 2]>; 2]);

impl Domain {
    fn new(w: Width) -> Self {
        Self([
            Some([BitVec::zero(w), BitVec::smax(w)]),
            Some([BitVec::smin(w), BitVec::ones(w)]),
        ])
    }

    fn keep(&mut self, cmp: CmpOp, k: BitVec, first: bool, positive: bool) {
        let accepts = |v: &BitVec| {
            let (a, b) = if first { (v, &k) } else { (&k, v) };
            BitVec::cmp_unchecked(cmp, a, b) == positive
        };
        // If exactly one endpoint passes, the cut lies inside this
        // interval. A strict comparison moves it inward by one.
        let edge = |op| {
            if accepts(&k) {
                k
            } else {
                BitVec::bin_unchecked(op, &k, &BitVec::one(k.width()))
            }
        };
        for span in &mut self.0 {
            let Some([lo, hi]) = span else {
                continue;
            };
            match (accepts(lo), accepts(hi)) {
                (true, true) => {}
                (false, false) => *span = None,
                (false, true) => *lo = edge(BinOp::Add),
                (true, false) => *hi = edge(BinOp::Sub),
            }
        }
    }

    fn pick(self) -> Option<BitVec> {
        let [pos, neg] = self.0;
        if let Some([lo, hi]) = pos
            && !hi.is_zero()
        {
            return Some(lo.max(BitVec::one(lo.width())));
        }
        neg.map(|[_, hi]| hi).or_else(|| pos.map(|[lo, _]| lo))
    }
}

impl Chain {
    pub(super) fn bounded_words(
        &mut self,
        cx: &Context,
        es: &[Expr],
        meter: &mut Meter<'_>,
    ) -> Option<prove::Model> {
        const ORDER: u128 = (1 << OpCode::Ult as u8)
            | (1 << OpCode::Ule as u8)
            | (1 << OpCode::Slt as u8)
            | (1 << OpCode::Sle as u8);
        if !es
            .iter()
            .any(|e| cx.meta[e.index() as usize].ops & ORDER != 0)
        {
            return None;
        }
        let mut stack: Vec<_> = es.iter().map(|e| (e.index(), true)).collect();
        let mut seen = IdSet::default();
        let mut hints = IdMap::default();
        while let Some((id, pos)) = stack.pop() {
            meter.visit().ok()?;
            if !seen.insert((id, pos)) {
                continue;
            }
            if seen.len() > 128 {
                return None;
            }
            let n = cx.node(id);
            if n.op == OpCode::Not {
                stack.push((n.a, !pos));
            } else if n.op == if pos { OpCode::And } else { OpCode::Or } {
                stack.extend([(n.a, pos), (n.b, pos)]);
            } else if matches!(n.op, OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle) {
                let first = cx.node(n.a).op == OpCode::Sym;
                let (x, k) = if first { (n.a, n.b) } else { (n.b, n.a) };
                if cx.node(x).op != OpCode::Sym {
                    continue;
                }
                let Some(k) = cx.const_val(k) else {
                    continue;
                };
                let x = self.root(x);
                if self.rhs.contains_key(&x) {
                    continue;
                }
                meter.charge(Counter::PassWork, 16).ok()?;
                hints
                    .entry(x)
                    .or_insert_with(|| Domain::new(k.width()))
                    .keep(n.op.as_cmp()?, k, first, pos);
                if hints.len() > 16 {
                    return None;
                }
            }
        }
        if hints.is_empty() {
            return None;
        }
        self.value.clear();
        let mut changed = false;
        for (x, domain) in hints {
            let v = domain.pick()?;
            changed |= v != BitVec::one(v.width());
            self.value.insert(x, v);
        }
        if !changed && self.seeds.is_empty() {
            return None;
        }
        for &alias in self.parent.keys() {
            if let Some(&v) = self.value.get(&self.root(alias)) {
                self.value.insert(alias, v);
            }
        }
        meter.deadline_now().ok()?;
        for e in es {
            if self.eval(cx, e.index(), Seed::Nonzero, 0, meter)?.is_zero() {
                return None;
            }
        }
        meter.deadline_now().ok()?;
        self.model(cx)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CmpOpExt, Error, FpFormat, RoundingMode,
        fp::{FpOp, FpTest},
    };

    #[test]
    fn intersections_match_enumeration_across_the_sign_bit() -> Result<(), Error> {
        for bits in 1..=3 {
            let w = Width::new(bits)?;
            let n = 1u64 << bits;
            let mut tests = Vec::new();
            for cmp in [CmpOp::Ult, CmpOp::Ule, CmpOp::Slt, CmpOp::Sle] {
                for first in [false, true] {
                    for pos in [false, true] {
                        for k in 0..n {
                            tests.push((cmp, BitVec::wrapping_from_u64(w, k), first, pos));
                        }
                    }
                }
            }
            for &a in &tests {
                for &b in &tests {
                    let mut domain = Domain::new(w);
                    for (cmp, k, first, pos) in [a, b] {
                        domain.keep(cmp, k, first, pos);
                    }
                    let mut allowed = Vec::new();
                    for i in 0..n {
                        let x = BitVec::wrapping_from_u64(w, i);
                        if [a, b].into_iter().all(|(cmp, k, first, pos)| {
                            let (l, r) = if first { (x, k) } else { (k, x) };
                            BitVec::cmp_unchecked(cmp, &l, &r) == pos
                        }) {
                            allowed.push(x);
                        }
                    }
                    let pick = domain.pick();
                    assert_eq!(pick.is_none(), allowed.is_empty());
                    if let Some(x) = pick {
                        assert!(allowed.contains(&x));
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn free_integer_aliases_and_nonzero_divisors_need_a_joint_seed() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let div = cx.fp(FpOp::Div(RoundingMode::Rne), f, &[x, x])?;
        let definition = cx.cmp(CmpOpExt::Eq, y, div)?;
        let nan = cx.fp_test(f, FpTest::Nan, y)?;
        let ok = cx.not(nan)?;
        let w = Width::new(257)?;
        let a = cx.symbol("a", w)?;
        let b = cx.symbol("b", w)?;
        let alias = cx.cmp(CmpOpExt::Eq, a, b)?;
        let lo = cx.constant(&BitVec::smin(w))?;
        let hi = cx.constant(&BitVec::wrapping_from_i128(w, -5))?;
        let lower = cx.cmp(CmpOpExt::Ult, lo, a)?;
        let upper = cx.cmp(CmpOpExt::Slt, b, hi)?;
        let roots = [definition, alias, lower, upper, ok];
        let mut cfg = prove::Config::default();
        let initial = cfg.simplify_budget;
        let model = super::super::attempt(&cx, &roots, &mut cfg, None).unwrap();
        assert!(cx.eval(&roots, &model[..])?.iter().all(|v| !v.is_zero()));
        let work = initial.pass_work - cfg.simplify_budget.pass_work;
        assert!(work < 1024);
        cfg.simplify_budget = initial.with_pass_work(work - 1);
        assert!(super::super::attempt(&cx, &roots, &mut cfg, None).is_none());
        let opposite = cx.not(upper)?;
        let inconsistent = [definition, alias, lower, upper, opposite, ok];
        assert!(
            super::super::attempt(&cx, &inconsistent, &mut prove::Config::default(), None)
                .is_none()
        );
        Ok(())
    }
}
