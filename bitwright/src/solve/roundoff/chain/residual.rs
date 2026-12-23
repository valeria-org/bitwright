//! Try to make a bounded absolute floating-point residual small. A
//! changing sign suggests nearby inputs, even when the expression is
//! discontinuous. It never certifies a root or a contradiction.

use super::super::{
    bias,
    interval::{bits, rank},
    small,
};
use super::{
    BitVec, Chain, Context, Counter, Deadline, Expr, FpFormat, FpOp, IdSet, LIMIT, Meter, OpCode,
    Seed, prove,
};
use crate::{ArrayModel, ArraySymbolId, ConcreteArray};

mod adjacent;

type Proposal = (prove::Model, ArrayModel);

#[derive(Clone, Copy)]
struct Target {
    f: FpFormat,
    term: u32,
    threshold: i64,
    input: u32,
    lower: i64,
    upper: i64,
}

fn target(cx: &Context, es: &[Expr]) -> Option<Target> {
    let (term, f, threshold) = es.iter().find_map(|e| {
        let id = e.index();
        let d = cx.fp_desc(id)?;
        if d.op != FpOp::Lt || !small(d.format) {
            return None;
        }
        let n = cx.node(id);
        let k = rank(d.format, &cx.const_val(n.b)?)?;
        let a = cx.node(n.a);
        if k <= 0 || a.op != OpCode::And {
            return None;
        }
        let mask = BitVec::smax(d.format.width());
        let (_, t) = [(a.a, a.b), (a.b, a.a)]
            .into_iter()
            .find(|&(m, _)| cx.const_val(m).as_ref() == Some(&mask))?;
        Some((t, d.format, k))
    })?;
    // Bounds just define a search interval. Negated comparisons need
    // not exclude NaNs. They are never used as proof assumptions.
    let mut input = None;
    let (mut lower, mut upper) = (i64::MIN, i64::MAX);
    for e in es {
        let root = cx.node(e.index());
        let pos = root.op != OpCode::Not;
        let id = if pos { e.index() } else { root.a };
        let Some(d) = cx.fp_desc(id) else {
            continue;
        };
        if d.format != f || !matches!(d.op, FpOp::Lt | FpOp::Le) {
            continue;
        }
        let n = cx.node(id);
        for (x, k, high) in [(n.a, n.b, pos), (n.b, n.a, !pos)] {
            if !matches!(
                cx.node(x).op,
                OpCode::Sym | OpCode::ArrSelect | OpCode::Concat
            ) {
                continue;
            }
            if let Some(v) = cx.const_val(k).and_then(|b| rank(f, &b))
                && *input.get_or_insert(x) == x
            {
                if high {
                    upper = upper.min(v);
                } else {
                    lower = lower.max(v);
                }
            }
        }
    }
    (lower != i64::MIN && upper != i64::MAX && lower < upper).then_some(Target {
        term,
        f,
        threshold,
        input: input?,
        lower,
        upper,
    })
}

// One raw word can represent several concrete cells. A candidate is
// usable only if every repeated cell receives a consistent value.
fn memory(cx: &Context, input: u32, word: BitVec) -> Option<ArrayModel> {
    if cx.node(input).op == OpCode::Sym {
        return Some(Vec::new());
    }
    let raw = word.to_u64()?;
    let mut stack = vec![input];
    let mut memory = None;
    let mut offset = 0;
    while let Some(i) = stack.pop() {
        let n = cx.node(i);
        if n.op == OpCode::Concat {
            stack.extend([n.a, n.b]);
            continue;
        }
        if n.op != OpCode::ArrSelect || cx.node(n.a).op != OpCode::ArrSym {
            return None;
        }
        let symbol = ArraySymbolId(cx.node(n.a).a);
        let index = cx.const_val(n.b)?;
        let cell = BitVec::wrapping_from_u64(cx.width_of(i), raw >> offset);
        offset += cx.wid(i);
        let (key, array) = memory.get_or_insert_with(|| {
            (
                symbol,
                ConcreteArray::constant(index.width(), BitVec::zero(cell.width())),
            )
        });
        if *key != symbol
            || array
                .entries
                .insert(index, cell)
                .is_some_and(|old| old != cell)
        {
            return None;
        }
    }
    let (id, mut array) = memory?;
    array.entries.retain(|_, v| !v.is_zero());
    Some(vec![(cx.array_symbol_key(id)?.clone(), array)])
}

fn satisfies(
    cx: &Context,
    es: &[Expr],
    chain: &mut Chain,
    seed: Seed,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    for e in es {
        if chain.eval(cx, e.index(), seed, 0, meter)?.is_zero() {
            return Some(false);
        }
    }
    meter
        .charge(Counter::PassWork, 8 * chain.value.len() as u64)
        .ok()?;
    Some(true)
}

struct Search<'a, 'b, 'c> {
    cx: &'a Context,
    es: &'a [Expr],
    meter: &'b mut Meter<'c>,
    target: Target,
    chain: Chain,
    left: usize,
    winner: Option<Proposal>,
}

impl Search<'_, '_, '_> {
    // Return a sign to continue searching. Stop on a candidate or on
    // any failed evaluation, exhausted budget or expired deadline.
    fn point(&mut self, x: i64) -> Option<bool> {
        self.left = self.left.checked_sub(1)?;
        self.meter.deadline_now().ok()?;
        let t = self.target;
        let v = bits(t.f, x);
        let seed = Seed::Near(t.input, v);
        self.chain.value.clear();
        self.chain.value.insert(t.input, v);
        let value = self.chain.eval(self.cx, t.term, seed, 0, self.meter)?;
        let r = rank(t.f, &value)?;
        if r.abs() < t.threshold && satisfies(self.cx, self.es, &mut self.chain, seed, self.meter)?
        {
            self.winner = Some((self.chain.model(self.cx)?, memory(self.cx, t.input, v)?));
            return None;
        }
        Some(r < 0)
    }

    fn line(&mut self, origin: i64, end: i64) -> Option<()> {
        if origin == end {
            return Some(());
        }
        let mut a = origin;
        let mut sign = self.point(a)?;
        // Geometric increments near a unit magnitude or a closer
        // domain boundary, followed by the far endpoint. A signed
        // numerical rank gives a finite discrete bisection interval.
        let p = self.target.f.sb() - 1;
        for shift in p.saturating_sub(9)..=p + 1 {
            let b = if shift > p {
                end
            } else if end > origin {
                origin.saturating_add(1i64 << shift).min(end)
            } else {
                origin.saturating_sub(1i64 << shift).max(end)
            };
            let other = self.point(b)?;
            if sign != other {
                let mut high = b;
                loop {
                    let mid = a.midpoint(high);
                    if mid == a || mid == high {
                        break;
                    }
                    if self.point(mid)? == sign {
                        a = mid;
                    } else {
                        high = mid;
                    }
                }
            }
            if b == end {
                break;
            }
            a = b;
            sign = other;
        }
        Some(())
    }

    fn walk(&mut self) -> Option<()> {
        let t = self.target;
        let one = i64::from(bias(t.f)) << (t.f.sb() - 1);
        let a = one.clamp(t.lower, t.upper);
        let b = (-one).clamp(t.lower, t.upper);
        self.line(a, t.upper)?;
        self.line(a, t.lower)?;
        if a != b {
            self.line(b, t.lower)?;
            self.line(b, t.upper)?;
        }
        Some(())
    }
}

fn prepare(cx: &Context, es: &[Expr], input: u32, meter: &mut Meter<'_>) -> Option<Chain> {
    // Bound the complete DAG, including inactive branches, before
    // constructing any candidate. Only one actual array is seeded.
    let mut stack: Vec<_> = es.iter().map(|e| e.index()).collect();
    let mut seen = IdSet::default();
    let mut array = None;
    while let Some(id) = stack.pop() {
        meter.visit().ok()?;
        if !seen.insert(id) {
            continue;
        }
        if seen.len() > LIMIT {
            return None;
        }
        let n = cx.node(id);
        if n.op == OpCode::ArrSym && *array.get_or_insert(id) != id {
            return None;
        }
        stack.extend(n.children());
    }
    if array.is_none() != (cx.node(input).op == OpCode::Sym) {
        return None;
    }
    let mut chain = Chain::default();
    chain.collect(cx, es, meter)?;
    Some(chain)
}

fn search(cx: &Context, es: &[Expr], target: Target, meter: &mut Meter<'_>) -> Option<Proposal> {
    let chain = prepare(cx, es, target.input, meter)?;
    let mut s = Search {
        cx,
        es,
        meter,
        target,
        chain,
        left: 96,
        winner: None,
    };
    let _ = s.walk();
    s.winner
}

pub(in crate::solve::roundoff) fn candidate(
    cx: &Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
) -> Option<Proposal> {
    if !cfg.simplify
        || cfg.certificate
        || cfg.strict
        || cfg.proved_words
        || !(2..=64).contains(&es.len())
    {
        return None;
    }
    let residual = es
        .iter()
        .any(|e| {
            cx.node(e.index()).op == OpCode::FLt
                && cx.meta[e.index() as usize].ops & (1 << OpCode::FAdd as u8) != 0
        })
        .then(|| target(cx, es))
        .flatten();
    let limit = if residual.is_some() {
        32768
    } else if adjacent::eligible(cx, es) {
        adjacent::WORK
    } else {
        return None;
    };
    let budget = cfg.simplify_budget;
    let mut meter = Meter::new(budget.with_pass_work(budget.pass_work.min(limit)), deadline);
    let result = if let Some(target) = residual {
        search(cx, es, target, &mut meter)
    } else {
        adjacent::sample(cx, es, &mut meter)
    };
    cfg.simplify_budget = cfg.simplify_budget.saturating_sub(&meter.spent);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Error, RoundingMode, Width,
        engine::{Budget, Clock},
    };

    struct Ticks(core::cell::Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            let t = self.0.get();
            self.0.set(t + 1);
            t
        }
    }

    fn problem(cx: &mut Context, x: Expr, m: RoundingMode) -> Result<[Expr; 3], Error> {
        let f = FpFormat::F32;
        let zero = cx.constant(&f.zero(false))?;
        let two = cx.constant(&BitVec::from_f32(2.0))?;
        let k = cx.constant(&BitVec::from_f32(1.1875 * 1.1875))?;
        let epsilon = cx.constant_u64(f.width(), 1)?;
        let lower = cx.fp(FpOp::Le, f, &[zero, x])?;
        let upper = cx.fp(FpOp::Le, f, &[x, two])?;
        let square = cx.fp(FpOp::Mul(m), f, &[x, x])?;
        let delta = cx.fp_sub(f, m, square, k)?;
        let error = cx.fp_abs(f, delta)?;
        let close = cx.fp(FpOp::Lt, f, &[error, epsilon])?;
        Ok([lower, upper, close])
    }

    #[test]
    fn residual_candidates_obey_deadlines_budgets_and_all_assertions() -> Result<(), Error> {
        let mut cx = Context::new();
        let x = cx.symbol("x", FpFormat::F32.width())?;
        let reject = cx.constant_u64(Width::W1, 0)?;
        for mode in RoundingMode::ALL {
            let es = problem(&mut cx, x, mode)?;
            let mut cfg = prove::Config::default();
            let before = cfg.simplify_budget;
            let (m, a) = candidate(&cx, &es, &mut cfg, None).expect("a dyadic witness");
            assert!(a.is_empty());
            assert!(
                crate::solve::holds_with_arrays_until(&mut cx, &es, &m, &a, None)? == Some(true)
            );
            let work = before.pass_work - cfg.simplify_budget.pass_work;
            assert!((1..=32768).contains(&work));
            let mut again = prove::Config::default();
            assert!(candidate(&cx, &es, &mut again, None).is_some());
            assert_eq!(cfg.simplify_budget, again.simplify_budget);
            let mut excluded = es.to_vec();
            excluded.push(reject);
            assert!(candidate(&cx, &excluded, &mut prove::Config::default(), None).is_none());
            for mut disabled in [
                prove::Config {
                    strict: true,
                    ..Default::default()
                },
                prove::Config {
                    certificate: true,
                    ..Default::default()
                },
                prove::Config {
                    proved_words: true,
                    ..Default::default()
                },
                prove::Config {
                    simplify: false,
                    ..Default::default()
                },
                prove::Config {
                    simplify_budget: Budget::ZERO,
                    ..Default::default()
                },
                prove::Config {
                    simplify_budget: before.with_pass_work(work - 1),
                    ..Default::default()
                },
            ] {
                assert!(candidate(&cx, &es, &mut disabled, None).is_none());
            }
            let clock = Ticks(core::cell::Cell::new(0));
            let deadline = Deadline {
                clock: &clock,
                at: 3,
                check_every: 1,
            };
            assert!(candidate(&cx, &es, &mut prove::Config::default(), Some(deadline)).is_none());
            assert!(clock.0.get() > 3);
        }
        Ok(())
    }

    #[test]
    fn proposed_array_words_require_consistent_static_cells() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.array_symbol("a", Width::W1, Width::W16)?;
        let low = cx.constant_u64(Width::W1, 0)?;
        let high = cx.constant_u64(Width::W1, 1)?;
        let l = cx.array_select(a, low)?;
        let h = cx.array_select(a, high)?;
        let word = cx.concat(h, l)?;
        let repeated = cx.concat(l, l)?;
        let target = BitVec::from_f32(1.1875);
        assert!(memory(&cx, repeated.index(), target).is_none());
        assert!(memory(&cx, repeated.index(), BitVec::zero(Width::W32)).is_some());
        let index = cx.symbol("index", Width::W1)?;
        let dynamic = cx.array_select(a, index)?;
        let mixed = cx.concat(dynamic, l)?;
        assert!(memory(&cx, mixed.index(), target).is_none());
        for mode in RoundingMode::ALL {
            let es = problem(&mut cx, word, mode)?;
            let (m, arrays) =
                candidate(&cx, &es, &mut prove::Config::default(), None).expect("array witness");
            assert_eq!(arrays.len(), 1);
            assert_eq!(
                crate::solve::holds_with_arrays_until(&mut cx, &es, &m, &arrays, None)?,
                Some(true)
            );
            let inconsistent = problem(&mut cx, repeated, mode)?;
            assert!(candidate(&cx, &inconsistent, &mut prove::Config::default(), None).is_none());
        }
        Ok(())
    }

    fn near(
        cx: &mut Context,
        x: Expr,
        rm: RoundingMode,
        above: bool,
        wide: bool,
    ) -> Result<[Expr; 2], Error> {
        let f = FpFormat::F32;
        let k = cx.constant(&BitVec::from_f32(1.5))?;
        let (g, y, b) = if wide {
            let g = FpFormat::F64;
            let y = cx.fp(FpOp::Convert { to: g, rm }, f, &[x])?;
            (g, y, cx.constant(&BitVec::from_f64(1.5))?)
        } else {
            (f, x, k)
        };
        let direction = if above {
            cx.fp(FpOp::Lt, g, &[b, y])?
        } else {
            let not_below = cx.fp(FpOp::Le, g, &[b, y])?;
            cx.not(not_below)?
        };
        let nan = cx.fp_test(f, crate::fp::FpTest::Nan, x)?;
        let branch = cx.or(nan, direction)?;
        let delta = cx.fp_sub(f, rm, x, k)?;
        let square = cx.fp(FpOp::Mul(rm), f, &[delta, delta])?;
        let cap = cx.constant(&BitVec::from_f32(3.0 * f32::EPSILON * f32::EPSILON))?;
        let close = cx.fp(FpOp::Lt, f, &[square, cap])?;
        Ok([branch, close])
    }

    #[test]
    fn neighboring_words_are_candidates_in_both_directions() -> Result<(), Error> {
        let mut cx = Context::new();
        let symbol = cx.symbol("x", Width::W32)?;
        let a = cx.array_symbol("a", Width::W1, Width::W16)?;
        let low = cx.constant_u64(Width::W1, 0)?;
        let high = cx.constant_u64(Width::W1, 1)?;
        let l = cx.array_select(a, low)?;
        let h = cx.array_select(a, high)?;
        let word = cx.concat(h, l)?;
        let repeated = cx.concat(l, l)?;
        for mode in RoundingMode::ALL {
            for above in [true, false] {
                for (x, wide) in [(symbol, false), (word, true), (repeated, true)] {
                    let es = near(&mut cx, x, mode, above, wide)?;
                    let mut cfg = prove::Config::default();
                    let before = cfg.simplify_budget;
                    let proposal = candidate(&cx, &es, &mut cfg, None);
                    if x == repeated {
                        assert!(proposal.is_none());
                        continue;
                    }
                    let (m, arrays) = proposal.expect("neighboring word");
                    let raw = if above { 0x3fc0_0001 } else { 0x3fbf_ffff };
                    let expected = cx.constant_u64(Width::W32, raw)?;
                    let exact = cx.cmp(crate::CmpOpExt::Eq, x, expected)?;
                    let check = [es[0], es[1], exact];
                    assert_eq!(
                        crate::solve::holds_with_arrays_until(&mut cx, &check, &m, &arrays, None)?,
                        Some(true)
                    );
                    assert_eq!(arrays.len(), usize::from(wide));
                    let work = before.pass_work - cfg.simplify_budget.pass_work;
                    assert!((1..=adjacent::WORK).contains(&work));
                    let mut again = prove::Config::default();
                    assert!(candidate(&cx, &es, &mut again, None).is_some());
                    assert_eq!(cfg.simplify_budget, again.simplify_budget);
                    for mut disabled in [
                        prove::Config {
                            strict: true,
                            ..Default::default()
                        },
                        prove::Config {
                            certificate: true,
                            ..Default::default()
                        },
                        prove::Config {
                            proved_words: true,
                            ..Default::default()
                        },
                        prove::Config {
                            simplify: false,
                            ..Default::default()
                        },
                        prove::Config {
                            simplify_budget: Budget::ZERO,
                            ..Default::default()
                        },
                        prove::Config {
                            simplify_budget: before.with_pass_work(work - 1),
                            ..Default::default()
                        },
                    ] {
                        assert!(candidate(&cx, &es, &mut disabled, None).is_none());
                    }
                    let clock = Ticks(core::cell::Cell::new(0));
                    let deadline = Deadline {
                        clock: &clock,
                        at: 3,
                        check_every: 1,
                    };
                    assert!(
                        candidate(&cx, &es, &mut prove::Config::default(), Some(deadline))
                            .is_none()
                    );
                    assert!(clock.0.get() > 3);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn signed_zero_and_missing_neighbors_still_require_replay() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let z = cx.constant(&f.zero(false))?;
        let neg = cx.constant(&f.zero(true))?;
        let bound = cx.fp(FpOp::Le, f, &[x, z])?;
        let want = cx.cmp(crate::CmpOpExt::Eq, x, neg)?;
        let k = cx.constant(&BitVec::from_f32(1.5))?;
        let above = cx.fp(FpOp::Lt, f, &[k, x])?;
        for mode in RoundingMode::ALL {
            let sum = cx.fp(FpOp::Add(mode), f, &[x, z])?;
            let eq = cx.fp(FpOp::Eq, f, &[sum, z])?;
            let es = [bound, want, eq];
            let (m, a) =
                candidate(&cx, &es, &mut prove::Config::default(), None).expect("negative zero");
            assert_eq!(
                crate::solve::holds_with_arrays_until(&mut cx, &es, &m, &a, None)?,
                Some(true)
            );
            for target in [0x3fc0_0003, 0x3fbf_fffd] {
                let far = cx.constant_u64(f.width(), target)?;
                let delta = cx.fp_sub(f, mode, x, far)?;
                let pinned = cx.fp(FpOp::Eq, f, &[delta, z])?;
                let mut first = prove::Config::default();
                let mut again = first;
                let budget = first.simplify_budget;
                for cfg in [&mut first, &mut again] {
                    assert!(candidate(&cx, &[above, pinned], cfg, None).is_none());
                }
                assert_eq!(first.simplify_budget, again.simplify_budget);
                let work = budget.pass_work - first.simplify_budget.pass_work;
                assert!((1..=adjacent::WORK).contains(&work));
            }
        }
        Ok(())
    }
}
