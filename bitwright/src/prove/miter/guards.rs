//! Refute a conjunction of guards and a mismatch between conditional words.
//!
//! Every concrete assignment extends to this Boolean circuit. A predicate
//! outside the Boolean fragment has a free input, shared wherever it occurs.
//! Equality follows the two words through common concatenations and aligned
//! branches. When different branches are selected we permit either result.
//! Only a refutation can decide the original problem.

use super::{Aig, Config, Context, Counter, Expr, FALSE, L, Meter, OpCode, TRUE, diagram};
use crate::{engine::Deadline, hash::IdMap};

struct Guards<'a, 'b, 'c> {
    cx: &'a Context,
    meter: &'b mut Meter<'c>,
    g: Aig,
    predicates: IdMap<u32, L>,
    differences: IdMap<(u32, u32), L>,
    steps: u32,
}

impl Guards<'_, '_, '_> {
    fn visit(&mut self, depth: u8) -> Option<()> {
        self.steps = self.steps.checked_sub(1)?;
        if depth >= 32 || self.g.refused_gate() {
            return None;
        }
        self.meter.visit().ok()?;
        self.meter.charge(Counter::PassWork, 4).ok()
    }

    fn predicate(&mut self, id: u32, depth: u8) -> Option<L> {
        self.visit(depth)?;
        if let Some(&v) = self.predicates.get(&id) {
            return Some(v);
        }
        use OpCode::*;
        let n = self.cx.node(id);
        if n.width != 1 {
            return None;
        }
        let v = match n.op {
            Const => {
                if self.cx.const_val(id)?.is_zero() {
                    FALSE
                } else {
                    TRUE
                }
            }
            Not => self.predicate(n.a, depth + 1)? ^ 1,
            And | Or | Xor => {
                let a = self.predicate(n.a, depth + 1)?;
                let b = self.predicate(n.b, depth + 1)?;
                match n.op {
                    And => self.g.and(a, b),
                    Or => self.g.or(a, b),
                    _ => self.g.xor(a, b),
                }
            }
            Select => {
                let c = self.predicate(n.a, depth + 1)?;
                let t = self.predicate(n.b, depth + 1)?;
                let e = self.predicate(n.c, depth + 1)?;
                self.g.mux(c, t, e)
            }
            Eq | Ne => self.differs(n.a, n.b, depth + 1)? ^ L::from(n.op == Eq),
            _ => self.g.input(),
        };
        self.predicates.insert(id, v);
        Some(v)
    }
    fn differs(&mut self, x: u32, y: u32, depth: u8) -> Option<L> {
        self.visit(depth)?;
        if x == y {
            return Some(FALSE);
        }
        let key = (x.min(y), x.max(y));
        if let Some(&v) = self.differences.get(&key) {
            return Some(v);
        }
        let a = self.cx.node(x);
        let b = self.cx.node(y);
        if a.width != b.width {
            return None;
        }
        use OpCode::*;
        let result = if a.width == 1 {
            let p = self.predicate(x, depth + 1)?;
            let q = self.predicate(y, depth + 1)?;
            self.g.xor(p, q)
        } else if a.op == Concat && b.op == Concat && self.cx.wid(a.b) == self.cx.wid(b.b) {
            let h = self.differs(a.a, b.a, depth + 1)?;
            let l = self.differs(a.b, b.b, depth + 1)?;
            self.g.or(h, l)
        } else if a.op == Select && b.op == Select {
            let p = self.predicate(a.a, depth + 1)?;
            let q = self.predicate(b.a, depth + 1)?;
            let t = self.differs(a.b, b.b, depth + 1)?;
            let e = self.differs(a.c, b.c, depth + 1)?;
            let same = self.g.mux(p, t, e);
            if p == q {
                same
            } else {
                let crossed = self.g.xor(p, q);
                let free = self.g.input();
                self.g.mux(crossed, free, same)
            }
        } else {
            self.g.input()
        };
        self.differences.insert(key, result);
        Some(result)
    }

    fn run(&mut self, es: &[Expr], cap: usize) -> Option<bool> {
        self.meter.deadline_now().ok()?;
        self.g.limit_nodes(cap);
        let mut conjunction = TRUE;
        for e in es {
            let q = self.predicate(e.index(), 0)?;
            conjunction = self.g.and(conjunction, q);
        }
        if self.g.refused_gate() {
            return None;
        }
        let steps = self.meter.left_in(|b| b.pass_work).min(200_000);
        diagram::refute(&self.g, &[conjunction], cap, steps, self.meter)
    }
}

pub(crate) fn refute(
    cx: &Context,
    es: &[Expr],
    cfg: &mut Config,
    deadline: Option<Deadline<'_>>,
) -> bool {
    if !cfg.simplify
        || cfg.certificate
        || cfg.max_conflicts == 0
        || cfg.max_propagations == 0
        || !(2..=64).contains(&es.len())
        || cfg.max_nodes < 32
        || !es.iter().any(|e| cx.node(e.index()).op == OpCode::Select)
        || !es.iter().any(|e| {
            let n = cx.node(e.index());
            n.op == OpCode::Ne && cx.wid(n.a) > 1
        })
    {
        return false;
    }
    let mut meter = Meter::new(cfg.simplify_budget, deadline);
    let mut g = Guards {
        cx,
        meter: &mut meter,
        g: Aig::new(),
        predicates: IdMap::default(),
        differences: IdMap::default(),
        steps: 4096,
    };
    let proved = g.run(es, cfg.max_nodes.min(16_384)) == Some(true);
    cfg.simplify_budget = cfg.simplify_budget.saturating_sub(&meter.spent);
    proved && meter.deadline_now().is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BitVec, Error, Width, engine::Budget};

    fn guard(cx: &mut Context, c: Expr, d: Expr, p: Expr) -> Result<Expr, Error> {
        let yes = cx.bool(true)?;
        let then = cx.select(d, yes, p)?;
        let other = cx.not(p)?;
        cx.select(c, then, other)
    }

    #[test]
    fn mismatch_must_remain_possible_on_crossed_branches() -> Result<(), Error> {
        let mut cx = Context::new();
        let c = cx.symbol("c", Width::W1)?;
        let d = cx.symbol("d", Width::W1)?;
        let p = cx.symbol("p", Width::W1)?;
        let q = cx.symbol("q", Width::W1)?;
        let x = cx.symbol("x", Width::W8)?;
        let y = cx.symbol("y", Width::W8)?;
        let gp = guard(&mut cx, c, d, p)?;
        let gq = guard(&mut cx, c, d, q)?;
        let masked = cx.and(c, d)?;
        let np = cx.select(p, x, y)?;
        let nq = cx.select(q, x, y)?;
        let a = cx.select(masked, x, np)?;
        let b = cx.select(masked, x, nq)?;
        let both = cx.concat(a, y)?;
        let equal = cx.concat(b, y)?;
        let wrong = cx.concat(nq, y)?;
        for (rhs, expected) in [(equal, true), (wrong, false)] {
            let diff = cx.ne(both, rhs)?;
            let assertions = [gp, gq, diff];
            assert_eq!(
                refute(&cx, &assertions, &mut Config::default(), None),
                expected
            );
            for mut cfg in [
                Config::default().with_certificate(true),
                Config::default().with_simplify(false),
                Config::default().with_simplify_budget(Budget::ZERO),
                Config::default().with_max_nodes(4),
            ] {
                assert!(!refute(&cx, &assertions, &mut cfg, None));
            }
            // When c and d hold, p and q are both unconstrained.
            let mut witness = false;
            for flags in 0..16u64 {
                for xv in [0, 1] {
                    let flag = |i: u32| BitVec::from_bool(flags & (1 << i) != 0);
                    let env = [
                        ("c".into(), flag(0)),
                        ("d".into(), flag(1)),
                        ("p".into(), flag(2)),
                        ("q".into(), flag(3)),
                        ("x".into(), BitVec::from_u64(Width::W8, xv)?),
                        ("y".into(), BitVec::zero(Width::W8)),
                    ];
                    witness |= cx.eval(&assertions, &env[..])?.iter().all(|v| !v.is_zero());
                }
            }
            assert_ne!(witness, expected);
        }
        Ok(())
    }
}
