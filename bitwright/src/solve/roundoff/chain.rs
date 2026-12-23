//! Try values close to comparisons in small systems of named float expressions.
//! A definition here is only a way to propose values, never a proof. In particular
//! an equality under a disjunction need not hold, and a NaN can have many encodings.
//! The caller always replays a proposal on the original assertions.
use super::{
    Context, Counter, Deadline, Expr, FpFormat, FpOp, IdMap, IdSet, Meter, OpCode, RoundingMode,
    prove,
};
use crate::BitVec;

pub(super) mod residual;
mod words;

const LIMIT: usize = 512;
const SAMPLES: usize = 32;

#[derive(Clone, Copy)]
enum Seed {
    Zero,
    Near(u32, BitVec),
    Nonzero,
}

#[derive(Default)]
struct Chain {
    parent: IdMap<u32, u32>,
    rhs: IdMap<u32, u32>,
    value: IdMap<u32, BitVec>,
    seeds: Vec<(u32, BitVec)>,
}

impl Chain {
    fn root(&self, mut x: u32) -> u32 {
        while let Some(&next) = self.parent.get(&x) {
            x = next;
        }
        x
    }

    fn collect(&mut self, cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<()> {
        let mut stack: Vec<_> = es.iter().map(|e| e.index()).collect();
        let mut seen = IdSet::default();
        let mut assignments = Vec::new();
        while let Some(i) = stack.pop() {
            meter.visit().ok()?;
            if !seen.insert(i) {
                continue;
            }
            if seen.len() > 128 {
                return None;
            }
            let n = cx.node(i);
            match n.op {
                OpCode::And => stack.extend([n.a, n.b]),
                // SMT-LIB equality on floats is bit equality or two NaNs.
                OpCode::Or => {
                    for j in [n.a, n.b] {
                        if cx.node(j).op == OpCode::Eq {
                            stack.push(j);
                        }
                    }
                }
                OpCode::Eq => match (cx.node(n.a).op, cx.node(n.b).op) {
                    (OpCode::Sym, OpCode::Sym) => {
                        let (x, y) = (self.root(n.a), self.root(n.b));
                        if x != y {
                            self.parent.insert(x.max(y), x.min(y));
                        }
                    }
                    (OpCode::Sym, _) => assignments.push((n.a, n.b)),
                    (_, OpCode::Sym) => assignments.push((n.b, n.a)),
                    _ => {}
                },
                _ => {}
            }
        }
        for (x, y) in assignments {
            let root = self.root(x);
            self.rhs.entry(root).or_insert(y);
        }
        Some(())
    }

    fn sample(&mut self, cx: &Context, x: u32, f: FpFormat, k: BitVec) {
        if self.seeds.len() >= SAMPLES || !super::small(f) {
            return;
        }
        let (x, g) = super::widening(cx, x, f).unwrap_or((x, f));
        if cx.node(x).op != OpCode::Sym || !super::small(g) {
            return;
        }
        let x = self.root(x);
        if self.rhs.contains_key(&x) {
            return;
        }
        let Ok(value) = f.convert(g, RoundingMode::Rne, &k) else {
            return;
        };
        let Some(bits) = value.to_u64() else { return };
        // Adjacent encodings cover each side of a finite nonzero bound.
        let neg = 1u64 << (g.width().bits() - 1);
        for n in [
            bits,
            bits.wrapping_add(1),
            bits.wrapping_sub(1),
            bits ^ neg,
            (bits ^ neg).wrapping_add(1),
            (bits ^ neg).wrapping_sub(1),
        ] {
            let seed = (x, BitVec::wrapping_from_u64(g.width(), n));
            if self.seeds.len() < SAMPLES && !self.seeds.contains(&seed) {
                self.seeds.push(seed);
            }
        }
    }

    fn eval(
        &mut self,
        cx: &Context,
        i: u32,
        seed: Seed,
        depth: u32,
        meter: &mut Meter<'_>,
    ) -> Option<BitVec> {
        if let Some(&v) = self.value.get(&i) {
            return Some(v);
        }
        if depth >= 64 || self.value.len() >= LIMIT {
            return None;
        }
        meter.charge(Counter::PassWork, 8).ok()?;
        let n = cx.node(i);
        let v = match n.op {
            OpCode::Sym => {
                let x = self.root(i);
                if let Some(&rhs) = self.rhs.get(&x) {
                    self.eval(cx, rhs, seed, depth + 1, meter)?
                } else {
                    match seed {
                        Seed::Near(j, v) if x == j => v,
                        Seed::Nonzero => BitVec::one(cx.width_of(i)),
                        _ => BitVec::zero(cx.width_of(i)),
                    }
                }
            }
            OpCode::Select => {
                let test = self.eval(cx, n.a, seed, depth + 1, meter)?;
                self.eval(
                    cx,
                    if test.is_zero() { n.c } else { n.b },
                    seed,
                    depth + 1,
                    meter,
                )?
            }
            op if op.is_arr() || op.as_ext().is_some() => return None,
            _ => {
                for kid in n.children() {
                    self.eval(cx, kid, seed, depth + 1, meter)?;
                }
                if matches!(seed, Seed::Zero)
                    && let Some(d) = cx.fp_desc(i)
                    && matches!(d.op, FpOp::Lt | FpOp::Le | FpOp::Eq)
                {
                    self.sample(cx, n.a, d.format, self.value[&n.b]);
                    self.sample(cx, n.b, d.format, self.value[&n.a]);
                }
                cx.eval_node(i, |kid| self.value[&kid], |_, _| None).ok()?
            }
        };
        self.value.insert(i, v);
        Some(v)
    }

    fn model(&self, cx: &Context) -> Option<prove::Model> {
        let mut m = Vec::new();
        for (&i, &v) in &self.value {
            if let Some(id) = cx.symbol_id(cx.handle(i)).ok()? {
                m.push((cx.symbol_key(id)?.clone(), v));
            }
        }
        Some(m)
    }

    fn run(&mut self, cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<prove::Model> {
        self.collect(cx, es, meter)?;
        if self.rhs.is_empty() {
            return None;
        }
        for index in 0..=SAMPLES {
            let seed = match index {
                0 => Seed::Zero,
                // A zero divisor can spoil the entire first evaluation.
                // With no comparison hints try the smallest positive
                // subnormal in every format (raw bit-pattern one).
                1 if self.seeds.is_empty() => Seed::Nonzero,
                _ => match self.seeds.get(index - 1) {
                    Some(&(i, value)) => Seed::Near(i, value),
                    None => return self.bounded_words(cx, es, meter),
                },
            };
            self.value.clear();
            let mut ok = true;
            for e in es {
                if self.eval(cx, e.index(), seed, 0, meter)?.is_zero() {
                    ok = false;
                    if !matches!(seed, Seed::Zero) {
                        break;
                    }
                }
            }
            if ok {
                return self.model(cx);
            }
        }
        None
    }
}

// A rounded sum x+y <= k can hold even when its exact value exceeds
// k. Try a half-ulp increment at k. Scaling or regrouping the same
// summands may then produce a different answer. Replay every assertion.
pub(super) fn boundary(
    proof: &mut super::Proof<'_, '_, '_>,
    tests: &[super::Test],
    es: &[Expr],
) -> Option<prove::Model> {
    use super::interval::{bits, rank};
    use crate::Width;
    if !(3..=32).contains(&tests.len()) {
        return None;
    }
    let cx = proof.cx;
    let mut attempts = 0;
    for t in tests {
        let (id, f) = t.key;
        let n = cx.node(id);
        if !t.asserted
            || t.flip
            || t.op != FpOp::Le
            || t.rank <= 0
            || n.op != OpCode::FAdd
            || cx.node(n.a).op != OpCode::Sym
            || cx.node(n.b).op != OpCode::Sym
            || n.a == n.b
            || cx.fp_desc(id)?.format != f
        {
            continue;
        }
        attempts += 1;
        if attempts > 4 {
            break;
        }
        proof
            .meter
            .charge(Counter::PassWork, 256 + tests.len().pow(2) as u64)
            .ok()?;
        let k = bits(f, t.rank);
        let next = bits(f, t.rank + 1);
        if rank(f, &next).is_none() {
            continue;
        }
        let rm = RoundingMode::Rne;
        let ulp = f.sub(rm, &next, &k).ok()?;
        let two = f.from_uint(rm, &BitVec::wrapping_from_u64(Width::W8, 2));
        let half = f.div(rm, &ulp, &two).ok()?;
        if half.is_zero() {
            continue;
        }
        for (x, y) in [(n.a, n.b), (n.b, n.a)] {
            let mut probe = Chain::default();
            for a in tests {
                if cx.node(a.key.0).op == OpCode::Sym
                    && let Some(v) = super::interval::edge(a.key, tests)
                {
                    probe.value.insert(a.key.0, v);
                }
            }
            probe.value.insert(x, k);
            probe.value.insert(y, half);
            if es.iter().all(|e| {
                probe
                    .eval(cx, e.index(), Seed::Near(x, k), 0, proof.meter)
                    .is_some_and(|v| !v.is_zero())
            }) {
                return probe.model(cx);
            }
        }
    }
    None
}

// After the cheaper trials miss, try simultaneous endpoints. A few
// independent symbols can require quite different signs near overflow.
// A miss supplies no information about satisfiability.
pub(super) fn bounded(
    cx: &Context,
    es: &[Expr],
    tests: &[super::Test],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
) -> Option<prove::Model> {
    if !(3..=16).contains(&tests.len())
        || es.len() > 16
        || !tests.iter().any(|t| {
            matches!(
                cx.node(t.key.0).op,
                OpCode::FAdd | OpCode::FMul | OpCode::FDiv | OpCode::FFma | OpCode::FSqrt
            )
        })
    {
        return None;
    }
    // The evaluator charges eight units per uncached node. Limit the
    // total across all points, even when the caller's budget is unlimited.
    let budget = cfg.simplify_budget;
    let mut meter = Meter::new(budget.with_pass_work(budget.pass_work.min(4096)), deadline);
    let result = sample_box(cx, es, tests, &mut meter);
    cfg.simplify_budget = budget.saturating_sub(&meter.spent);
    result
}

fn sample_box(
    cx: &Context,
    es: &[Expr],
    tests: &[super::Test],
    meter: &mut Meter<'_>,
) -> Option<prove::Model> {
    use super::interval::{bits, endpoints};
    const N: usize = 4;
    struct Axis {
        key: super::Key,
        bounds: [i64; 2],
    }
    impl Axis {
        // Both 1 and 2 have zero fraction bits in every accepted format.
        fn power(&self, double: bool) -> i64 {
            let f = self.key.1;
            (i64::from(super::bias(f)) + i64::from(double)) << (f.sb() - 1)
        }
    }
    meter
        .charge(Counter::PassWork, 8 * tests.len() as u64)
        .ok()?;
    let mut axes: Vec<Axis> = Vec::new();
    let mut fixed = 0;
    for t in tests {
        if !t.asserted || cx.node(t.key.0).op != OpCode::Sym {
            continue;
        }
        if let Some(a) = axes.iter().find(|a| a.key.0 == t.key.0) {
            if a.key != t.key {
                return None;
            }
            continue;
        }
        if axes.len() == N {
            return None;
        }
        let bounds = endpoints(t.key, tests)?;
        if bounds[0] == bounds[1] {
            fixed |= 1usize << axes.len();
        }
        axes.push(Axis { key: t.key, bounds });
    }
    let first = axes.first()?.key.0;
    let mut probe = Chain::default();
    let mut check = |point: &[i64; N]| {
        meter.deadline_now().ok()?;
        probe.value.clear();
        for (axis, &k) in axes.iter().zip(point) {
            let [lo, hi] = axis.bounds;
            if k < lo || k > hi {
                return Some(false);
            }
            probe.value.insert(axis.key.0, bits(axis.key.1, k));
        }
        let seed = Seed::Near(first, probe.value[&first]);
        for e in es {
            if probe.eval(cx, e.index(), seed, 0, meter)?.is_zero() {
                return Some(false);
            }
        }
        Some(true)
    };
    let mut point = [0; N];
    for mask in 0..(1usize << axes.len()) {
        if mask & fixed != 0 {
            continue;
        }
        for (i, a) in axes.iter().enumerate() {
            point[i] = a.bounds[(mask >> i) & 1];
        }
        if check(&point)? {
            return probe.model(cx);
        }
    }

    // The extremes of a box crossing zero can make a product overflow
    // or a quotient indeterminate. Try unit magnitudes and vary a single
    // sign and exponent to break symmetry, within the same work limit.
    if axes.len() <= 3
        && axes
            .iter()
            .all(|a| a.bounds[0] < -a.power(false) && a.bounds[1] > a.power(false))
    {
        for sign in [1, -1] {
            for (i, a) in axes.iter().enumerate() {
                point[i] = sign * a.power(false);
            }
            if check(&point)? {
                return probe.model(cx);
            }
            for (i, a) in axes.iter().enumerate() {
                for v in [a.power(true), -a.power(true)] {
                    point[i] = v;
                    if check(&point)? {
                        return probe.model(cx);
                    }
                }
                point[i] = sign * a.power(false);
            }
        }
    }
    None
}

pub(super) fn attempt(
    cx: &Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
) -> Option<prove::Model> {
    if !cfg.simplify
        || cfg.certificate
        || cfg.strict
        || cfg.proved_words
        || !(2..=64).contains(&es.len())
    {
        return None;
    }
    const FLOAT: u128 =
        (1 << OpCode::FDiv as u8) | (1 << OpCode::FAdd as u8) | (1 << OpCode::FMul as u8);
    if !es
        .iter()
        .any(|e| cx.meta[e.index() as usize].ops & FLOAT != 0)
    {
        return None;
    }
    let mut meter = Meter::new(cfg.simplify_budget, deadline);
    let r = Chain::default().run(cx, es, &mut meter);
    cfg.simplify_budget = cfg.simplify_budget.saturating_sub(&meter.spent);
    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CmpOpExt, Error,
        fp::{FpCmpOp, FpTest},
    };

    #[test]
    fn assignment_chain_replays_an_interior_value_and_obeys_limits() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let a = cx.symbol("a", f.width())?;
        let b = cx.symbol("b", f.width())?;
        let c = cx.symbol("c", f.width())?;
        let link = cx.cmp(CmpOpExt::Eq, a, x)?;
        let square = cx.fp(FpOp::Mul(RoundingMode::Rne), f, &[a, a])?;
        let bits = cx.cmp(CmpOpExt::Eq, b, square)?;
        let (na, nb) = (
            cx.fp_test(f, FpTest::Nan, b)?,
            cx.fp_test(f, FpTest::Nan, square)?,
        );
        let nan = cx.and(na, nb)?;
        let def = cx.or(bits, nan)?;
        let result = cx.cmp(CmpOpExt::Eq, c, b)?;
        let lo = cx.constant(&BitVec::from_f32(1.0))?;
        let hi = cx.constant(&BitVec::from_f32(2.0))?;
        let goal = cx.constant(&BitVec::from_f32(3.999))?;
        let es = [
            link,
            def,
            result,
            cx.fp_cmp(f, FpCmpOp::Lt, lo, x)?,
            cx.fp_cmp(f, FpCmpOp::Lt, x, hi)?,
            cx.fp_cmp(f, FpCmpOp::Gt, c, goal)?,
        ];
        let model = attempt(&cx, &es, &mut prove::Config::default(), None).unwrap();
        assert!(cx.eval(&es, &model[..])?.iter().all(|v| !v.is_zero()));
        let mut cfg = prove::Config {
            strict: true,
            ..Default::default()
        };
        assert!(attempt(&cx, &es, &mut cfg, None).is_none());
        let mut cycle = es.to_vec();
        cycle.insert(0, cx.cmp(CmpOpExt::Eq, x, square)?);
        assert!(attempt(&cx, &cycle, &mut prove::Config::default(), None).is_none());
        Ok(())
    }

    #[test]
    fn bounded_queries_try_strict_endpoints_and_interior_scales() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let lo = cx.constant(&BitVec::wrapping_from_u64(f.width(), 0xc080_0001))?;
        let hi = cx.constant(&BitVec::wrapping_from_u64(f.width(), 0x4080_0001))?;
        let mut es = Vec::new();
        for v in [x, y] {
            es.push(cx.fp_cmp(f, FpCmpOp::Lt, lo, v)?);
            es.push(cx.fp_cmp(f, FpCmpOp::Lt, v, hi)?);
        }
        let five = cx.constant(&BitVec::from_f32(5.0))?;
        let limit = cx.constant(&BitVec::from_f32(-16.0))?;
        for rm in RoundingMode::ALL {
            let product = cx.fp(FpOp::Mul(rm), f, &[x, y])?;
            let a = cx.fp(FpOp::Mul(rm), f, &[x, x])?;
            let b = cx.fp(FpOp::Mul(rm), f, &[y, y])?;
            let sum = cx.fp(FpOp::Add(rm), f, &[a, b])?;
            for (expr, bound) in [(product, limit), (sum, five)] {
                es.push(cx.fp_cmp(f, FpCmpOp::Eq, expr, bound)?);
                let mut tests = Vec::new();
                let mut cfg = prove::Config::default();
                super::super::analyze(&cx, &es, &mut cfg, None, &mut tests);
                let before = cfg.simplify_budget.pass_work;
                let m = bounded(&cx, &es, &tests, &mut cfg, None).unwrap();
                assert!(cx.eval(&es, &m[..])?.iter().all(|v| !v.is_zero()));
                assert!((1..=4096).contains(&(before - cfg.simplify_budget.pass_work)));
                cfg.simplify_budget = crate::engine::Budget::ZERO;
                assert!(bounded(&cx, &es, &tests, &mut cfg, None).is_none());
                es.pop();
            }
        }
        Ok(())
    }

    #[test]
    fn chains_without_limits_can_replay_nonzero_divisors() -> Result<(), Error> {
        let f = FpFormat::F32;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let quotient = cx.fp(FpOp::Div(RoundingMode::Rne), f, &[x, x])?;
        let definition = cx.cmp(CmpOpExt::Eq, y, quotient)?;
        let nan = cx.fp_test(f, FpTest::Nan, y)?;
        let ordered = cx.not(nan)?;
        let es = [definition, ordered];
        let model = attempt(&cx, &es, &mut prove::Config::default(), None).unwrap();
        assert!(cx.eval(&es, &model[..])?.iter().all(|v| !v.is_zero()));
        Ok(())
    }

    #[test]
    fn scaling_can_expose_a_half_ulp_lost_in_the_original_sum() -> Result<(), Error> {
        let f = FpFormat::F32;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let k = cx.symbol("k", f.width())?;
        let one = cx.constant(&BitVec::from_f32(1.0))?;
        let zero = cx.constant(&BitVec::from_f32(0.0))?;
        let scale = cx.constant(&BitVec::from_f32(1.5))?;
        let sum = cx.fp(FpOp::Add(RoundingMode::Rne), f, &[x, y])?;
        let a = cx.fp(FpOp::Mul(RoundingMode::Rne), f, &[x, k])?;
        let b = cx.fp(FpOp::Mul(RoundingMode::Rne), f, &[y, k])?;
        let scaled = cx.fp(FpOp::Add(RoundingMode::Rne), f, &[a, b])?;
        let es = [
            cx.fp_cmp(f, FpCmpOp::Le, zero, x)?,
            cx.fp_cmp(f, FpCmpOp::Le, zero, y)?,
            cx.fp_cmp(f, FpCmpOp::Le, sum, one)?,
            cx.fp_cmp(f, FpCmpOp::Eq, k, scale)?,
            cx.fp_cmp(f, FpCmpOp::Gt, scaled, k)?,
        ];
        let Some(super::super::Trial::Candidate(m)) = super::super::analyze(
            &cx,
            &es,
            &mut prove::Config::default(),
            None,
            &mut Vec::new(),
        ) else {
            panic!("expected a replayable candidate")
        };
        assert!(cx.eval(&es, &m[..])?.iter().all(|v| !v.is_zero()));
        Ok(())
    }
}
