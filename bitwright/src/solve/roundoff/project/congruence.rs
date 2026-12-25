//! Refute a negated fp.eq by identifying equal numerical values.
//! Treat both zeros as one value and all NaNs as one value. This
//! equivalence is preserved by negation, addition, multiplication and
//! ordered comparisons. It is not preserved by every FP operation:
//! division can observe the sign of a zero divisor. Keep such operations
//! opaque, and never conclude anything about the raw encodings here.

use super::super::{bias, opposite, small};
use super::{
    Context, Counter, FpFormat, FpOp, IdMap, IdSet, Key, Links, Meter, OpCode, magnitude, nan,
};

// A term number and optional sign inversion. One table per format.
type Number = (usize, bool);

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum Guard {
    Raw(u32),
    Compare(FpOp, Number, Number),
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum Term {
    Raw(u32),
    Magnitude(u64),
    Binary(FpOp, Number, Number),
    Choice(Guard, Number, Number),
}

#[derive(Clone, Copy)]
struct Value {
    number: Number,
    magnitude: Option<u64>,
    ordered: bool,
}

impl Value {
    fn neg(mut self) -> Self {
        if self.magnitude != Some(0) {
            self.number.1 = !self.number.1;
        }
        self
    }
}

struct Proof<'a, 'b, 'c> {
    cx: &'a Context,
    links: &'a Links,
    ordered: &'a IdSet<Key>,
    f: FpFormat,
    inf: u64,
    one: u64,
    memo: IdMap<u32, Value>,
    terms: IdMap<Term, usize>,
    meter: &'b mut Meter<'c>,
    remaining: usize,
}

impl Proof<'_, '_, '_> {
    fn intern(&mut self, term: Term, ordered: bool) -> Value {
        let next = self.terms.len();
        let id = *self.terms.entry(term).or_insert(next);
        Value {
            number: (id, false),
            magnitude: if let Term::Magnitude(v) = term {
                Some(v)
            } else {
                None
            },
            ordered,
        }
    }

    fn binary(&mut self, op: FpOp, a: Value, b: Value) -> Value {
        let add = matches!(op, FpOp::Add(_));
        for (c, x) in [(a, b), (b, a)] {
            if add && c.magnitude == Some(0) {
                return x;
            }
            if !add && c.magnitude == Some(self.one) {
                return if c.number.1 { x.neg() } else { x };
            }
        }
        // A finite addend precludes opposite infinities. A finite,
        // nonzero factor precludes zero times infinity. Overflow to
        // infinity is ordered, but it does not yield a finite bound.
        let safe = [a, b]
            .iter()
            .any(|x| x.magnitude.is_some_and(|v| v < self.inf && (add || v != 0)));
        let (x, y) = (a.number, b.number);
        self.intern(
            Term::Binary(op, x.min(y), x.max(y)),
            a.ordered && b.ordered && safe,
        )
    }

    fn guard(&mut self, i: u32, depth: usize) -> Option<Guard> {
        if let Some(d) = self.cx.fp_desc(i)
            && d.format == self.f
            && matches!(d.op, FpOp::Lt | FpOp::Le | FpOp::Eq)
        {
            let n = self.cx.node(i);
            let a = self.value(n.a, depth + 1)?;
            let b = self.value(n.b, depth + 1)?;
            return Some(Guard::Compare(d.op, a.number, b.number));
        }
        Some(Guard::Raw(i))
    }

    fn value(&mut self, raw: u32, depth: usize) -> Option<Value> {
        if depth >= 48 {
            return None;
        }
        self.remaining = self.remaining.checked_sub(1)?;
        self.meter.charge(Counter::PassWork, 16).ok()?;
        let key = self.links.root((raw, self.f));
        let id = key.0;
        if let Some(&v) = self.memo.get(&id) {
            return Some(v);
        }
        let n = self.cx.node(id);
        let fixed = *self.links.fixed.get(&id).unwrap_or(&id);
        let mut v = if let Some(rhs) = self.links.definition(key) {
            self.value(rhs, depth + 1)?
        } else if let Some(c) = self.cx.const_val(fixed) {
            let sign = 1u64 << (self.f.width().bits() - 1);
            let bits = c.to_u64()?;
            let mag = bits & (sign - 1);
            let k = self.intern(Term::Magnitude(mag), mag <= self.inf);
            if bits & sign == 0 { k } else { k.neg() }
        } else if let Some(a) = opposite(self.cx, id, self.f) {
            self.value(a, depth + 1)?.neg()
        } else if n.op == OpCode::Select {
            let test = self.guard(n.a, depth)?;
            let a = self.value(n.b, depth + 1)?;
            let b = self.value(n.c, depth + 1)?;
            self.intern(
                Term::Choice(test, a.number, b.number),
                a.ordered && b.ordered,
            )
        } else if let Some(d) = self.cx.fp_desc(id)
            && d.format == self.f
            && matches!(d.op, FpOp::Add(_) | FpOp::Mul(_))
        {
            let a = self.value(n.a, depth + 1)?;
            let b = self.value(n.b, depth + 1)?;
            self.binary(d.op, a, b)
        } else {
            self.intern(Term::Raw(id), false)
        };
        v.ordered |= self.ordered.contains(&key);
        self.memo.insert(id, v);
        Some(v)
    }
}

pub(super) fn conflict(
    cx: &Context,
    atoms: &[(u32, bool)],
    links: &Links,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    let goals = atoms
        .iter()
        .filter(|&&(id, pos)| !pos && cx.node(id).op == OpCode::FEq);
    if goals.clone().next().is_none() {
        return Some(false);
    }
    meter
        .charge(Counter::PassWork, 8 * atoms.len() as u64)
        .ok()?;
    let mut ordered = IdSet::default();
    for &(id, pos) in atoms {
        let n = cx.node(id);
        let guard = match (n.op, pos) {
            (OpCode::Ule, true) => magnitude(cx, n.b, n.a),
            (OpCode::Ult, false) => nan(cx, id),
            _ => None,
        };
        if let Some(key) = guard {
            ordered.insert(links.root(key));
        }
        if pos
            && let Some(d) = cx.fp_desc(id)
            && matches!(d.op, FpOp::Eq | FpOp::Le | FpOp::Lt)
        {
            for x in [n.a, n.b] {
                ordered.insert(links.root((x, d.format)));
            }
        }
    }
    for &(id, _) in goals.take(4) {
        let f = cx.fp_desc(id)?.format;
        if !small(f) {
            continue;
        }
        let n = cx.node(id);
        let mut p = Proof {
            cx,
            links,
            ordered: &ordered,
            f,
            inf: f.inf(false).to_u64()?,
            one: (bias(f) as u64) << (f.sb() - 1),
            memo: IdMap::default(),
            terms: IdMap::default(),
            meter,
            remaining: 512,
        };
        let a = p.value(n.a, 0)?;
        let b = p.value(n.b, 0)?;
        // A numerical class may contain NaNs. At least one side must
        // be provably non-NaN for fp.eq to hold.
        if a.number == b.number && (a.ordered || b.ordered) {
            return Some(true);
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CmpOpExt, Error, Expr, RoundingMode, fp::FpTest, prove};

    fn differs(cx: &mut Context, a: Expr, b: Expr) -> Result<Expr, Error> {
        let equal = cx.fp(FpOp::Eq, FpFormat::F32, &[a, b])?;
        cx.not(equal)
    }
    fn ordered(cx: &mut Context, f: FpFormat, x: Expr) -> Result<Expr, Error> {
        let nan = cx.fp_test(f, FpTest::Nan, x)?;
        cx.not(nan)
    }
    fn refutes(cx: &Context, es: &[Expr]) -> bool {
        super::super::conflict(cx, es, &mut prove::Config::default(), None)
    }

    #[test]
    fn numerical_congruence_needs_a_matching_non_nan_proof_and_rounding_mode() -> Result<(), Error>
    {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let z = cx.constant(&f.zero(false))?;
        let one = cx.constant(&crate::BitVec::from_f32(1.0))?;
        let ox = ordered(&mut cx, f, x)?;
        let oy = ordered(&mut cx, f, y)?;
        for m in RoundingMode::ALL {
            let a = cx.fp(FpOp::Add(m), f, &[x, y])?;
            let oa = ordered(&mut cx, f, a)?;
            let other = ordered(&mut cx, FpFormat::new(9, 23)?, a)?;
            let sub = cx.fp_sub(f, m, z, x)?;
            let unit = cx.fp(FpOp::Mul(m), f, &[one, x])?;
            let clean = cx.fp(FpOp::Add(m), f, &[z, unit])?;
            let ne = differs(&mut cx, x, clean)?;
            assert!(refutes(&cx, &[ox, ne]));
            assert!(!refutes(&cx, &[ne]));
            // Opposite infinities can produce NaN even if both inputs
            // are ordered. A guard for another format cannot exclude it.
            for n in RoundingMode::ALL {
                let b = cx.fp_sub(f, n, y, sub)?;
                let different = differs(&mut cx, a, b)?;
                assert_eq!(refutes(&cx, &[oa, different]), m == n);
                assert!(!refutes(&cx, &[ox, oy, different]));
                assert!(!refutes(&cx, &[other, different]));
                let raw = cx.cmp(CmpOpExt::Ne, a, b)?;
                assert!(!refutes(&cx, &[oa, raw]));
            }
            // Zero times infinity can invalidate both products.
            let p = cx.fp(FpOp::Mul(m), f, &[x, z])?;
            let q = cx.fp(FpOp::Mul(m), f, &[clean, z])?;
            let invalid = differs(&mut cx, p, q)?;
            assert!(!refutes(&cx, &[ox, invalid]));
        }
        Ok(())
    }

    #[test]
    fn zero_signs_stay_observable_to_division_and_raw_selectors() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let z = cx.constant(&f.zero(false))?;
        let one = cx.constant(&crate::BitVec::from_f32(1.0))?;
        let m = RoundingMode::Rne;
        let y = cx.fp(FpOp::Add(m), f, &[x, z])?;
        let ox = ordered(&mut cx, f, x)?;
        let a = cx.fp(FpOp::Div(m), f, &[one, x])?;
        let b = cx.fp(FpOp::Div(m), f, &[one, y])?;
        let div = differs(&mut cx, a, b)?;
        assert!(!refutes(&cx, &[ox, div]));
        let mut choices = |bits: bool| -> Result<_, Error> {
            let mut select = |t| -> Result<_, Error> {
                let guard = if bits {
                    cx.cmp(CmpOpExt::Eq, t, z)?
                } else {
                    cx.fp(FpOp::Eq, f, &[t, z])?
                };
                cx.select(guard, t, one)
            };
            let u = select(x)?;
            let v = select(y)?;
            differs(&mut cx, u, v)
        };
        let observed = choices(true)?;
        let numeric = choices(false)?;
        assert!(!refutes(&cx, &[ox, observed]));
        assert!(refutes(&cx, &[ox, numeric]));
        let es = [ox, numeric];
        let mut cfg = prove::Config::default();
        let budget = cfg.simplify_budget;
        assert!(super::super::conflict(&cx, &es, &mut cfg, None));
        let cost = budget.pass_work - cfg.simplify_budget.pass_work;
        assert!((1..=1024).contains(&cost));
        for n in [0, cost - 1, cost] {
            let mut limited = prove::Config {
                simplify_budget: budget.with_pass_work(n),
                ..Default::default()
            };
            assert_eq!(
                super::super::conflict(&cx, &es, &mut limited, None),
                n == cost
            );
        }
        let (mut u, mut v) = (x, y);
        for _ in 0..55 {
            u = cx.fp(FpOp::Add(m), f, &[u, one])?;
            v = cx.fp(FpOp::Add(m), f, &[v, one])?;
        }
        let deep = differs(&mut cx, u, v)?;
        assert!(!refutes(&cx, &[ox, deep]));
        Ok(())
    }
}
