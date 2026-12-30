//! Enclose rounded scalar expressions by an exact polynomial plus an
//! absolute error. Equal monomials of opposite sign cancel only in the
//! polynomial. Every operation still contributes its rounding error.
//!
//! Only asserted ordered comparisons can supply bounds. They exclude
//! NaNs on both sides. A negated comparison can refute the conjunction
//! only once we prove finiteness of both operands independently.

use crate::engine::{
    Deadline,
    budget::{Counter, Meter},
};
use crate::expr::OpCode;
use crate::fp::{FpFormat, FpOp, RoundingMode};
use crate::hash::{IdMap, IdSet};
use crate::{Context, Expr, prove};

mod affine;
mod chain;
mod interval;
mod project;

enum Trial {
    Conflict,
    Candidate(prove::Model),
}

const MAX_ATOMS: usize = 256;
const MAX_TERMS: usize = 32;
const MAX_DEGREE: usize = 16;

/// Nonnegative dyadics, exactly zero or sig * 2^(top - 63) with bit 63
/// set. Operations round outward using integer arithmetic only.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Mag {
    top: i32,
    sig: u64,
}

impl Mag {
    const ZERO: Self = Self {
        top: i32::MIN,
        sig: 0,
    };
    fn power(top: i32) -> Self {
        Self { top, sig: 1 << 63 }
    }
    fn normalize(n: u128, base: i32) -> Self {
        if n == 0 {
            return Self::ZERO;
        }
        let shift = 127 - n.leading_zeros();
        let top = base + shift as i32;
        if shift <= 63 {
            return Self {
                top,
                sig: (n as u64) << (63 - shift),
            };
        }
        let d = shift - 63;
        let sig = (n >> d) + u128::from(n.trailing_zeros() < d);
        if sig > u64::MAX as u128 {
            Self::power(top + 1)
        } else {
            Self {
                top,
                sig: sig as u64,
            }
        }
    }
    fn add(self, other: Self) -> Self {
        let (a, b) = if self >= other {
            (self, other)
        } else {
            (other, self)
        };
        if b == Self::ZERO {
            return a;
        }
        let d = (a.top - b.top) as u32;
        let low = if d >= 64 {
            1
        } else {
            (b.sig >> d) + u64::from(b.sig.trailing_zeros() < d)
        };
        Self::normalize(a.sig as u128 + low as u128, a.top - 63)
    }
    fn mul(self, other: Self) -> Self {
        if self == Self::ZERO || other == Self::ZERO {
            return Self::ZERO;
        }
        Self::normalize(
            self.sig as u128 * other.sig as u128,
            self.top + other.top - 126,
        )
    }
}

fn bias(f: FpFormat) -> i32 {
    (1 << (f.eb() - 1)) - 1
}
fn small(f: FpFormat) -> bool {
    f.width().bits() <= 64 && f.eb() <= 15
}

fn literal(cx: &Context, id: u32, f: FpFormat) -> Option<(bool, Mag)> {
    if !small(f) {
        return None;
    }
    let x = cx.const_val(id)?.to_u64()?;
    let frac = f.sb() - 1;
    let exp = ((x >> frac) & ((1 << f.eb()) - 1)) as i32;
    if exp == (1 << f.eb()) - 1 {
        return None;
    }
    let sig = (x & ((1 << frac) - 1)) | (u64::from(exp != 0) << frac);
    let value = Mag::normalize(sig as u128, exp.max(1) - bias(f) - frac as i32);
    Some((x >> (f.width().bits() - 1) != 0, value))
}

/// A variable is identified by its word expression and its interpretation.
/// The same bits can denote different numbers in two formats.
type Key = (u32, FpFormat);
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Factor {
    Term(Key),
    Literal(Mag),
}
#[derive(Clone, Debug)]
struct Term {
    neg: bool,
    factors: Vec<Factor>,
    abs: Mag,
}

#[derive(Clone, Debug)]
struct Bound {
    terms: Vec<Term>,
    error: Mag,
}
impl Bound {
    fn leaf(abs: Mag, neg: bool, factor: Factor) -> Self {
        let terms = if abs == Mag::ZERO {
            vec![]
        } else {
            vec![Term {
                neg,
                factors: vec![factor],
                abs,
            }]
        };
        Self {
            terms,
            error: Mag::ZERO,
        }
    }
    fn norm(&self) -> Mag {
        self.terms.iter().fold(Mag::ZERO, |m, t| m.add(t.abs))
    }
    fn total(&self) -> Mag {
        self.norm().add(self.error)
    }
    fn sum(mut self, b: Self) -> Option<Self> {
        if self.terms.len() + b.terms.len() > MAX_TERMS {
            return None;
        }
        self.error = self.error.add(b.error);
        for term in b.terms {
            if let Some(i) = self
                .terms
                .iter()
                .position(|t| t.neg != term.neg && t.factors == term.factors)
            {
                self.terms.swap_remove(i);
            } else {
                self.terms.push(term)
            }
        }
        Some(self)
    }
    fn product(&self, b: &Self) -> Option<Self> {
        let n = self.terms.len() * b.terms.len();
        if n > MAX_TERMS {
            return None;
        }
        let mut terms = Vec::with_capacity(n);
        for x in &self.terms {
            for y in &b.terms {
                if x.factors.len() + y.factors.len() > MAX_DEGREE {
                    return None;
                }
                let mut factors = x.factors.clone();
                factors.extend_from_slice(&y.factors);
                factors.sort_unstable();
                terms.push(Term {
                    neg: x.neg != y.neg,
                    factors,
                    abs: x.abs.mul(y.abs),
                });
            }
        }
        // (P+e)(Q+f)-PQ = Pf + e(Q+f).
        let error = self.norm().mul(b.error).add(self.error.mul(b.total()));
        Some(Self { terms, error })
    }
    fn rounded(mut self, f: FpFormat, rm: RoundingMode) -> Option<Self> {
        let magnitude = self.total();
        if magnitude == Mag::ZERO {
            return Some(self);
        }
        // Conservative overflow guard. Below 2^bias the next representable
        // value is finite, including for directed rounding.
        if magnitude > Mag::power(bias(f)) {
            return None;
        }
        // One spacing unit, or half of one in either nearest mode. The
        // smallest normal binade also supplies the subnormal spacing.
        let nearest = matches!(rm, RoundingMode::Rne | RoundingMode::Rna);
        let unit = magnitude.top.max(1 - bias(f)) - (f.sb() as i32 - 1);
        self.error = self.error.add(Mag::power(unit - i32::from(nearest)));
        Some(self)
    }
}

type Bounds = IdMap<Key, [Option<Mag>; 2]>;

fn opposite(cx: &Context, id: u32, f: FpFormat) -> Option<u32> {
    let n = cx.node(id);
    if n.op != OpCode::Xor {
        return None;
    }
    let sign = 1u64 << (f.width().bits() - 1);
    for (a, b) in [(n.a, n.b), (n.b, n.a)] {
        if cx.const_val(a).and_then(|v| v.to_u64()) == Some(sign) {
            return Some(b);
        }
    }
    None
}

fn widening(cx: &Context, id: u32, f: FpFormat) -> Option<Key> {
    let d = cx.fp_desc(id)?;
    if let FpOp::Convert { to, .. } = d.op
        && to == f
        && d.format.eb() <= f.eb()
        && d.format.sb() <= f.sb()
    {
        Some((cx.node(id).a, d.format))
    } else {
        None
    }
}

fn bound(cx: &Context, key: Key, negative: bool, value: Mag, limits: &mut Bounds) {
    let mut key = key;
    let mut side = negative;
    for _ in 0..8 {
        let slot = &mut limits.entry(key).or_default()[side as usize];
        *slot = Some(slot.map_or(value, |x| x.min(value)));
        if let Some(base) = widening(cx, key.0, key.1) {
            key = base
        } else if let Some(id) = opposite(cx, key.0, key.1) {
            key.0 = id;
            side = !side
        } else {
            break;
        }
    }
}

struct Proof<'c, 'm, 'd> {
    cx: &'c Context,
    limits: Bounds,
    cache: IdMap<Key, Option<Bound>>,
    meter: &'m mut Meter<'d>,
}
impl Proof<'_, '_, '_> {
    fn value(&mut self, key: Key, depth: usize) -> Option<Bound> {
        if depth > 32 || self.cache.len() >= 512 {
            return None;
        }
        self.meter.visit().ok()?;
        if let Some(hit) = self.cache.get(&key) {
            return hit.clone();
        }
        let result = self.derive(key, depth + 1).or_else(|| {
            let [lo, hi] = *self.limits.get(&key)?;
            Some(Bound::leaf(lo?.max(hi?), false, Factor::Term(key)))
        });
        self.cache.insert(key, result.clone());
        result
    }
    fn derive(&mut self, (id, f): Key, depth: usize) -> Option<Bound> {
        if let Some((neg, k)) = literal(self.cx, id, f) {
            return Some(Bound::leaf(k, neg, Factor::Literal(k)));
        }
        if let Some(id) = opposite(self.cx, id, f) {
            let mut a = self.value((id, f), depth)?;
            for t in &mut a.terms {
                t.neg = !t.neg
            }
            return Some(a);
        }
        if let Some(key) = widening(self.cx, id, f) {
            return self.value(key, depth);
        }
        let d = self.cx.fp_desc(id)?;
        if d.format != f || !matches!(d.op, FpOp::Add(_) | FpOp::Mul(_) | FpOp::Fma(_)) {
            return None;
        }
        let n = self.cx.node(id);
        let a = self.value((n.a, f), depth)?;
        let b = self.value((n.b, f), depth)?;
        self.meter
            .charge(
                Counter::PassWork,
                1 + (a.terms.len() * b.terms.len()) as u64,
            )
            .ok()?;
        match d.op {
            FpOp::Add(rm) => a.sum(b)?.rounded(f, rm),
            FpOp::Mul(rm) => a.product(&b)?.rounded(f, rm),
            FpOp::Fma(rm) => a
                .product(&b)?
                .sum(self.value((n.c, f), depth)?)?
                .rounded(f, rm),
            _ => None,
        }
    }
}

struct Test {
    flip: bool,
    key: Key,
    negative: bool,
    limit: Mag,
    rank: i64,
    op: FpOp,
    asserted: bool,
}
fn check(
    cx: &Context,
    es: &[Expr],
    meter: &mut Meter<'_>,
    deferred: Option<&mut Vec<Test>>,
) -> Option<Trial> {
    let mut stack: Vec<_> = es.iter().map(|e| (e.index(), true)).collect();
    let mut seen = IdSet::default();
    let mut limits = Bounds::default();
    let mut tests = Vec::new();
    let mut pairs = Vec::new();
    while let Some((id, positive)) = stack.pop() {
        meter.visit().ok()?;
        if !seen.insert((id, positive)) {
            continue;
        }
        if seen.len() > MAX_ATOMS {
            return None;
        }
        let n = cx.node(id);
        if n.op == OpCode::Not {
            stack.push((n.a, !positive));
            continue;
        }
        if n.op == if positive { OpCode::And } else { OpCode::Or } {
            stack.extend([(n.a, positive), (n.b, positive)]);
            continue;
        }
        let Some(d) = cx.fp_desc(id) else { continue };
        if !small(d.format) || !matches!(d.op, FpOp::Le | FpOp::Lt | FpOp::Eq) {
            continue;
        }
        // A comparison with two variable operands can constrain an
        // affine system too. Save the necessary weak order. A reversed
        // order for a negated comparison is conditional on both operands
        // being finite, as checked by the affine pass.
        if pairs.len() < 32 && !cx.is_const(n.a) && !cx.is_const(n.b) {
            let a = (n.a, d.format);
            let b = (n.b, d.format);
            if d.op != FpOp::Eq {
                pairs.push(if positive { (a, b) } else { (b, a) });
            } else if positive && pairs.len() < 31 {
                pairs.extend([(a, b), (b, a)]);
            }
            continue;
        }
        for (x, k, flip) in [(n.a, n.b, false), (n.b, n.a, true)] {
            if let Some((sign, value)) = literal(cx, k, d.format) {
                let key = (x, d.format);
                if positive {
                    bound(cx, key, flip, value, &mut limits);
                    if d.op == FpOp::Eq {
                        bound(cx, key, !flip, value, &mut limits)
                    }
                }
                tests.push(Test {
                    flip,
                    key,
                    negative: sign != flip,
                    limit: value,
                    rank: interval::rank(d.format, &cx.const_val(k)?)?,
                    op: d.op,
                    asserted: positive,
                });
            }
        }
    }
    if tests.is_empty() {
        return None;
    }
    let mut proof = Proof {
        cx,
        limits,
        cache: IdMap::default(),
        meter,
    };
    for t in &tests {
        let Some(a) = proof.value(t.key, 0) else {
            continue;
        };
        let m = a.total();
        let impossible = match t.op {
            FpOp::Le if t.asserted => t.negative && m < t.limit,
            FpOp::Le => !t.negative && m <= t.limit,
            FpOp::Lt if t.asserted => t.negative && m <= t.limit,
            FpOp::Lt => !t.negative && m < t.limit,
            FpOp::Eq if t.asserted => m < t.limit,
            FpOp::Eq => m == Mag::ZERO && t.limit == Mag::ZERO,
            _ => false,
        };
        if impossible {
            return Some(Trial::Conflict);
        }
    }
    // A solution of just the affine rows is only a candidate. In
    // particular, it can omit a nonlinear constraint on a single input.
    let proposal = affine::attempt(&mut proof, &tests, &pairs);
    if matches!(proposal, Some(Trial::Conflict)) || interval::conflict(&mut proof, &tests) {
        Some(Trial::Conflict)
    } else if let Some(deferred) = deferred {
        // Keep the comparisons already collected, without another DAG
        // walk. A projected refutation never consumes model proposals.
        *deferred = tests;
        chain::boundary(&mut proof, deferred, es)
            .map(Trial::Candidate)
            .or(proposal)
    } else {
        proposal
    }
}

fn analyze(
    cx: &Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
    deferred: &mut Vec<Test>,
) -> Option<Trial> {
    if !cfg.simplify || cfg.certificate || cfg.strict || cfg.proved_words || es.len() > MAX_ATOMS {
        return None;
    }
    // Avoid a second traversal on ordinary word formulas.
    if !es.iter().take(6).any(|e| {
        let mut i = e.index();
        for _ in 0..12 {
            let n = cx.node(i);
            if n.op.is_fp() {
                return true;
            }
            if !matches!(n.op, OpCode::And | OpCode::Not | OpCode::Or) {
                break;
            }
            if n.op != OpCode::Not && cx.node(n.b).op.is_fp() {
                return true;
            }
            i = n.a;
        }
        false
    }) {
        return None;
    }
    let mut meter = Meter::new(cfg.simplify_budget, deadline);
    let result = check(cx, es, &mut meter, Some(deferred));
    cfg.simplify_budget = cfg.simplify_budget.saturating_sub(&meter.spent);
    result
}

/// A projection can also refute array formulas. Each opaque word (including
/// a read or a concatenation of reads) becomes an independent float for its
/// exact interpretation. Forgetting aliasing can only add assignments.
/// No model of that relaxation is used to answer the original question.
pub(super) fn refutation(
    cx: &Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
) -> Option<prove::IncrementalAnswer> {
    project::conflict(cx, es, cfg, deadline)
        .then(|| prove::IncrementalAnswer::Unsat((0..es.len()).collect()))
}

type Decision = (prove::IncrementalAnswer, Option<crate::ArrayModel>);

/// Existing numerical proofs have priority. A residual sign change is
/// only a search hint, including under discontinuous branch choices.
/// Report a candidate only after evaluating all original assertions.
pub(super) fn attempt(
    cx: &mut Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
    has_arrays: bool,
) -> Result<Option<Decision>, crate::Error> {
    // Which bits a float's NaN has is nothing to these proofs but one more assertion each.
    let mut about = Vec::with_capacity(es.len());
    for (i, &e) in es.iter().enumerate() {
        if !cx.is_fp_one_nan(e)? {
            about.push(i);
        }
    }
    if about.len() == es.len() {
        return attempt_on(cx, es, cfg, deadline, has_arrays);
    }
    let asked: Vec<Expr> = about.iter().map(|&i| es[i]).collect();
    Ok(match attempt_on(cx, &asked, cfg, deadline, has_arrays)? {
        Some((prove::IncrementalAnswer::Unsat(of), arrays)) => {
            let of = of.into_iter().map(|i| about[i]).collect();
            Some((prove::IncrementalAnswer::Unsat(of), arrays))
        }
        Some((prove::IncrementalAnswer::Sat(model), arrays)) => {
            let model = super::complete(cx, es, &model)?;
            let given = arrays.as_deref().unwrap_or(&[]);
            let holds = super::holds_with_arrays_until(cx, es, &model, given, deadline)?;
            (holds == Some(true)).then_some((prove::IncrementalAnswer::Sat(model), arrays))
        }
        other => other,
    })
}

fn attempt_on(
    cx: &mut Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
    has_arrays: bool,
) -> Result<Option<Decision>, crate::Error> {
    let previous = if has_arrays {
        refutation(cx, es, cfg, deadline)
    } else {
        trial(cx, es, cfg, deadline)?
    };
    if let Some(answer) = previous {
        return Ok(Some((answer, None)));
    }
    let Some((proposal, arrays)) = chain::residual::candidate(cx, es, cfg, deadline) else {
        return Ok(None);
    };
    let model = super::complete(cx, es, &proposal)?;
    if super::holds_with_arrays_until(cx, es, &model, &arrays, deadline)? != Some(true) {
        return Ok(None);
    }
    Ok(Some((
        prove::IncrementalAnswer::Sat(model),
        (!arrays.is_empty()).then_some(arrays),
    )))
}

pub(super) fn trial(
    cx: &mut Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
) -> Result<Option<prove::IncrementalAnswer>, crate::Error> {
    let mut deferred = Vec::new();
    let candidate = match analyze(cx, es, cfg, deadline, &mut deferred) {
        Some(Trial::Conflict) => {
            return Ok(Some(prove::IncrementalAnswer::Unsat(
                (0..es.len()).collect(),
            )));
        }
        Some(Trial::Candidate(m)) => Some(m),
        None => chain::attempt(cx, es, cfg, deadline),
    };
    if let Some(m) = candidate
        && let Some(sat) = replay(cx, es, m, deadline)?
    {
        return Ok(Some(sat));
    }
    if let Some(answer) = refutation(cx, es, cfg, deadline) {
        return Ok(Some(answer));
    }
    if let Some(m) = chain::bounded(cx, es, &deferred, cfg, deadline) {
        return replay(cx, es, m, deadline);
    }
    Ok(None)
}

fn replay(
    cx: &mut Context,
    es: &[Expr],
    model: prove::Model,
    deadline: Option<Deadline<'_>>,
) -> Result<Option<prove::IncrementalAnswer>, crate::Error> {
    let m = super::complete(cx, es, &model)?;
    if super::holds_with_arrays_until(cx, es, &m, &[], deadline)? == Some(true) {
        Ok(Some(prove::IncrementalAnswer::Sat(m)))
    } else {
        Ok(None)
    }
}

#[cfg(test)]
fn conflict(
    cx: &Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
) -> bool {
    matches!(
        analyze(cx, es, cfg, deadline, &mut Vec::new()),
        Some(Trial::Conflict)
    )
}

// Sample adjacent significands near explicit bounds. Values near zero or
// with unrelated exponents rarely exercise rounding in both groupings of
// the same expression. These are hints only. The caller projects them onto
// declared bits and replays the complete question.
#[derive(Default)]
pub(super) struct Seeds(IdMap<crate::SymbolId, u64>);
impl Seeds {
    pub(super) fn observe(&mut self, cx: &Context, id: u32, f: FpFormat) {
        if !small(f) || self.0.len() > 8 {
            return;
        }
        let n = cx.node(id);
        for (x, k) in [(n.a, n.b), (n.b, n.a)] {
            if cx.node(k).op != OpCode::Const {
                continue;
            }
            let (x, g) = widening(cx, x, f).unwrap_or((x, f));
            if cx.node(x).op != OpCode::Sym {
                continue;
            }
            let Some(bits) = cx.const_val(k) else {
                continue;
            };
            let Ok(value) = f.convert(g, RoundingMode::Rtz, &bits) else {
                continue;
            };
            let Some(raw) = value.to_u64() else { continue };
            let abs = raw & ((1u64 << (g.width().bits() - 1)) - 1);
            if abs <= 64 || abs >> (g.sb() - 1) == (1 << g.eb()) - 1 {
                continue;
            }
            if let Ok(Some(sym)) = cx.symbol_id(cx.handle(x)) {
                let slot = self.0.entry(sym).or_default();
                *slot = abs.max(*slot);
            }
        }
    }

    pub(super) fn scale(&self, sym: crate::SymbolId) -> Option<u64> {
        self.0.get(&sym).copied()
    }
    pub(super) fn sample(&self, scale: Option<u64>, i: usize, n: usize, trial: u32) -> Option<u64> {
        if self.0.len() != n || !(2..=8).contains(&n) {
            return None;
        }
        let rank = match trial {
            2 => i,
            3 => n - 1 - i,
            _ => return None,
        };
        scale?.checked_sub(1 + 4 * rank as u64)
    }
}

// For a product or quotient with a long chain of free operands, try
// powers of two. Balance the first exponent so the result lands inside
// [1,2), away from zero, overflow and binade boundaries. Repeated inputs
// or other constraints can invalidate this guess. Only a replay counts.
pub(super) fn balanced(
    cx: &Context,
    last: Option<Key>,
    symbols: &[crate::SymbolId],
) -> Option<(usize, u64, u64)> {
    let (mut id, f) = last?;
    if !small(f) || symbols.len() < 4 || symbols.len() > 256 || f.eb() < 3 {
        return None;
    }
    let mut power = bias(f);
    let mut depth = 0;
    while let Some(d) = cx.fp_desc(id) {
        let n = cx.node(id);
        if depth >= 256 || d.format != f || cx.node(n.b).op != OpCode::Sym {
            return None;
        }
        power += match d.op {
            FpOp::Mul(_) => -1,
            FpOp::Div(_) => 1,
            _ => return None,
        };
        depth += 1;
        id = n.a;
    }
    if depth < 3 || !(1..(1 << f.eb()) - 1).contains(&power) || cx.node(id).op != OpCode::Sym {
        return None;
    }
    let input = cx.symbol_id(cx.handle(id)).ok()??;
    let pos = symbols.iter().position(|&s| s == input)?;
    let frac = f.sb() - 1;
    let start = ((power as u64) << frac) | (1 << (frac - 1));
    let two = ((bias(f) + 1) as u64) << frac;
    Some((pos, start, two))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BitVec, Error};

    #[test]
    fn projected_read_bounds_keep_indices_formats_and_proof_modes_separate() -> Result<(), Error> {
        use crate::Width;
        let mut cx = Context::new();
        let f = FpFormat::new(4, 3)?;
        let g = FpFormat::new(3, 4)?;
        let a = cx.array_symbol("a", Width::W1, f.width())?;
        let i = cx.symbol("i", Width::W1)?;
        let j = cx.symbol("j", Width::W1)?;
        let x = cx.array_select(a, i)?;
        let y = cx.array_select(a, j)?;
        let zero = cx.constant(&f.zero(false))?;
        let one = cx.constant_u64(f.width(), 28)?;
        let two = cx.constant_u64(g.width(), 32)?;
        let lo = cx.fp(FpOp::Le, f, &[zero, x])?;
        let hi = cx.fp(FpOp::Le, f, &[x, one])?;
        for rm in RoundingMode::ALL {
            let square = cx.fp(FpOp::Mul(rm), f, &[x, x])?;
            let impossible = cx.fp(FpOp::Lt, f, &[one, square])?;
            let roots = [lo, hi, impossible];
            let check = |cfg: &mut prove::Config| refutation(&cx, &roots, cfg, None);
            assert!(matches!(
                check(&mut prove::Config::default()),
                Some(prove::IncrementalAnswer::Unsat(_))
            ));
            for mut cfg in [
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
                    simplify_budget: crate::engine::Budget::ZERO,
                    ..Default::default()
                },
            ] {
                assert!(check(&mut cfg).is_none());
            }
            // The second index may be different, and the same raw word
            // 28 encodes 1 in f but 1.5 in g.
            for (fmt, v, k) in [(f, y, one), (g, x, two)] {
                let s = cx.fp(FpOp::Mul(rm), fmt, &[v, v])?;
                let possible = cx.fp(FpOp::Lt, fmt, &[k, s])?;
                assert!(
                    refutation(
                        &cx,
                        &[lo, hi, possible],
                        &mut prove::Config::default(),
                        None
                    )
                    .is_none()
                );
            }
        }
        Ok(())
    }

    #[test]
    fn rounded_up_even_across_a_binade_and_at_a_large_exponent_gap() {
        let below = Mag {
            top: 0,
            sig: u64::MAX,
        };
        assert_eq!(below.add(Mag::power(-100)), Mag::power(1));
        assert_eq!(
            below.mul(below),
            Mag {
                top: 1,
                sig: u64::MAX
            }
        );
        assert_eq!(Mag::power(-80).mul(Mag::power(79)), Mag::power(-1));
        assert_eq!(Mag::normalize(u128::MAX, -128), Mag::power(0));
        assert_eq!(Mag::ZERO.mul(below), Mag::ZERO);
        assert_eq!(Mag::ZERO.add(below), below);
    }

    fn gap(
        cx: &mut Context,
        f: FpFormat,
        rm: RoundingMode,
        big: u64,
        limit: u64,
    ) -> Result<Vec<Expr>, Error> {
        let mut es = Vec::new();
        let k = cx.constant(&BitVec::wrapping_from_u64(f.width(), big))?;
        let lo = cx.fp_neg(f, k)?;
        let mut terms = Vec::new();
        for name in ["x", "y", "z"] {
            let x = cx.symbol(name, f.width())?;
            es.push(cx.fp(FpOp::Le, f, &[lo, x])?);
            es.push(cx.fp(FpOp::Le, f, &[x, k])?);
            terms.push(x);
        }
        let add = FpOp::Add(rm);
        let xy = cx.fp(add, f, &terms[..2])?;
        let yz = cx.fp(add, f, &terms[1..])?;
        let a = cx.fp(add, f, &[xy, terms[2]])?;
        let b = cx.fp(add, f, &[terms[0], yz])?;
        let delta = cx.fp_sub(f, rm, a, b)?;
        let tolerance = cx.constant(&BitVec::wrapping_from_u64(f.width(), limit))?;
        let safe = cx.fp(FpOp::Le, f, &[delta, tolerance])?;
        es.push(cx.not(safe)?);
        Ok(es)
    }

    #[test]
    fn reassociation_has_a_small_but_nonzero_error_for_all_rounding_modes() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        for rm in RoundingMode::ALL {
            let wide = gap(&mut cx, f, rm, 0x3f80_0000, 0x3800_0000)?;
            assert!(conflict(&cx, &wide, &mut prove::Config::default(), None));
            // Toward zero, addition and subtraction of finite numbers
            // stay finite even on overflow. The full-box enclosure can
            // prove the largest finite tolerance in this mode alone.
            // One step lower, (-max, -max, max) has delta exactly max.
            let saturated = gap(&mut cx, f, rm, 0x7f7f_ffff, 0x7f7f_ffff)?;
            assert_eq!(
                conflict(&cx, &saturated, &mut prove::Config::default(), None),
                rm == RoundingMode::Rtz,
                "{rm:?}",
            );
            for (bound, tolerance) in [
                (0x3f80_0000, 0),
                (0x7f7f_ffff, 0x7f7f_fffe),
                (0x7f80_0000, 0x7f7f_ffff),
                (0x7fc0_0000, 0x7f7f_ffff),
            ] {
                let es = gap(&mut cx, f, rm, bound, tolerance)?;
                assert!(
                    !conflict(&cx, &es, &mut prove::Config::default(), None),
                    "{rm:?} bound={bound:x} tolerance={tolerance:x}",
                );
            }
        }
        Ok(())
    }

    #[test]
    fn exact_saturation_witness_replays_the_complete_question() -> Result<(), Error> {
        let mut cx = Context::new();
        let mut es = gap(
            &mut cx,
            FpFormat::F32,
            RoundingMode::Rtz,
            0x7f7f_ffff,
            0x7f7f_fffe,
        )?;
        let Some(prove::IncrementalAnswer::Sat(m)) =
            trial(&mut cx, &es, &mut prove::Config::default(), None)?
        else {
            panic!("expected a finite overflow witness");
        };
        assert!(cx.eval(&es, &m[..])?.iter().all(|v| !v.is_zero()));
        es.push(cx.bool(false)?);
        assert!(trial(&mut cx, &es, &mut prove::Config::default(), None)?.is_none());
        Ok(())
    }

    #[test]
    fn a_negated_comparison_does_not_exclude_nans_or_supply_a_bound() -> Result<(), Error> {
        let mut cx = Context::new();
        let mut es = gap(
            &mut cx,
            FpFormat::F32,
            RoundingMode::Rne,
            0x3f80_0000,
            0x3800_0000,
        )?;
        es[0] = cx.not(es[0])?;
        assert!(!conflict(&cx, &es, &mut prove::Config::default(), None));
        Ok(())
    }

    fn diamond(
        cx: &mut Context,
        rm: RoundingMode,
        k: f32,
        negate: bool,
    ) -> Result<Vec<Expr>, Error> {
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let lo = cx.constant(&BitVec::from_f32(-4.0))?;
        let hi = cx.constant(&BitVec::from_f32(4.0))?;
        let k = cx.constant(&BitVec::from_f32(k))?;
        let mut es = Vec::new();
        for v in [x, y] {
            es.push(cx.fp(FpOp::Le, f, &[lo, v])?);
            es.push(cx.fp(FpOp::Le, f, &[v, hi])?);
        }
        let sum = cx.fp(FpOp::Add(rm), f, &[x, y])?;
        let diff = cx.fp_sub(f, rm, x, y)?;
        for v in [sum, diff] {
            es.push(if negate {
                let smaller = cx.fp(FpOp::Lt, f, &[v, k])?;
                cx.not(smaller)?
            } else {
                cx.fp(FpOp::Le, f, &[k, v])?
            });
        }
        Ok(es)
    }

    #[test]
    fn affine_refutations_combine_constraints_and_models_are_replayed() -> Result<(), Error> {
        let mut cx = Context::new();
        for rm in RoundingMode::ALL {
            for negate in [true, false] {
                // Both x+y and x-y can individually reach 6 in the box.
                // Their sum cannot reach 12.
                let es = diamond(&mut cx, rm, 6.0, negate)?;
                assert!(conflict(&cx, &es, &mut prove::Config::default(), None));
                for drop_one in [1, 4, 5] {
                    let mut incomplete = es.clone();
                    incomplete.remove(drop_one);
                    assert!(!conflict(
                        &cx,
                        &incomplete,
                        &mut prove::Config::default(),
                        None
                    ));
                }

                let mut possible = diamond(&mut cx, rm, 3.0, negate)?;
                let answer = trial(&mut cx, &possible, &mut prove::Config::default(), None)?;
                assert!(matches!(answer, Some(prove::IncrementalAnswer::Sat(_))));
                // The relaxed system ignores Boolean side conditions.
                // A failed replay can never become a SAT answer.
                let reject = cx.constant_u64(crate::Width::W1, 0)?;
                possible.push(reject);
                assert!(trial(&mut cx, &possible, &mut prove::Config::default(), None)?.is_none());
            }
        }
        Ok(())
    }

    #[test]
    fn affine_analysis_respects_proof_mode_and_budget() -> Result<(), Error> {
        let mut cx = Context::new();
        let es = diamond(&mut cx, RoundingMode::Rne, 6.0, false)?;
        for mut cfg in [
            prove::Config {
                simplify_budget: crate::engine::Budget::ZERO,
                ..Default::default()
            },
            prove::Config {
                simplify: false,
                ..Default::default()
            },
            prove::Config {
                certificate: true,
                ..Default::default()
            },
            prove::Config {
                strict: true,
                ..Default::default()
            },
            prove::Config {
                proved_words: true,
                ..Default::default()
            },
        ] {
            assert!(trial(&mut cx, &es, &mut cfg, None)?.is_none());
        }
        Ok(())
    }
    #[test]
    fn powers_of_two_balance_products_and_quotients() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let rhs = ["a", "b", "c", "d"].map(|name| cx.symbol(name, f.width()).unwrap());
        for (op, start) in [
            (FpOp::Div(RoundingMode::Rne), 24.0f32),
            (FpOp::Mul(RoundingMode::Rne), 0.09375f32),
        ] {
            let mut last = x;
            for r in rhs {
                last = cx.fp(op, f, &[last, r])?;
            }
            let symbols = cx.symbols_in(&[last])?;
            let (pos, k, d) = balanced(&cx, Some((last.index(), f)), &symbols).unwrap();
            // The product is commutative. Its factors may have been
            // interned in either order. The quotient has a unique numerator.
            if matches!(op, FpOp::Div(_)) {
                assert_eq!(symbols[pos], cx.symbol_id(x)?.unwrap());
            }
            assert_eq!(k, u64::from(start.to_bits()));
            assert_eq!(d, u64::from(2.0f32.to_bits()));
            let expect = cx.constant(&BitVec::from_f32(1.5))?;
            let target = cx.fp(FpOp::Eq, f, &[last, expect])?;
            assert!(matches!(
                super::super::probe_with_best(&mut cx, &[target], 4, None)?,
                super::super::ProbeHit::Solved(_)
            ));
        }
        Ok(())
    }
}
