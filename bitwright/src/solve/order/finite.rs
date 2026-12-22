//! Bounds can give a word a small domain even at large bit widths.
//! Compile comparisons of translated symbols to forbidden differences
//! between domain indices. Equality is modular. Ordered comparisons
//! need the extra check that neither translated interval wraps.

use super::{
    BitVec, CmpOp, Context, Counter, Expr, IdMap, IdSet, MAX_ATOMS, Meter, Model, OpCode, Trial,
};
use crate::solve::domains::{Cost, Cuts, Decision, Table, mask};
use crate::{SymbolId, Width};

struct Variable {
    id: u32,
    lo: i128,
    hi: i128,
}

#[derive(Clone, Copy)]
struct Term {
    var: Option<usize>,
    offset: i128,
}

struct Predicate {
    op: CmpOp,
    a: Term,
    b: Term,
}

struct Input {
    width: u16,
    vars: Vec<Variable>,
    by_id: IdMap<u32, usize>,
    signed: Option<bool>,
    rows: Vec<(Predicate, Option<Predicate>)>,
}

impl Input {
    fn term(&mut self, cx: &Context, id: u32) -> Option<Term> {
        let node = cx.node(id);
        if node.width != self.width {
            return None;
        }
        let constant = |v| Some(i128::from(cx.const_val(v)?.to_u64()?));
        let (id, offset) = match node.op {
            OpCode::Const => {
                return Some(Term {
                    var: None,
                    offset: constant(id)?,
                });
            }
            OpCode::Sym => (id, 0),
            OpCode::Add => {
                if let Some(c) = constant(node.a) {
                    (node.b, c)
                } else {
                    (node.a, constant(node.b)?)
                }
            }
            OpCode::Sub => (node.a, -constant(node.b)?),
            _ => return None,
        };
        if cx.node(id).op != OpCode::Sym {
            return None;
        }
        let i = *self.by_id.entry(id).or_insert_with(|| {
            let i = self.vars.len();
            self.vars.push(Variable {
                id,
                lo: 0,
                hi: (1i128 << self.width) - 1,
            });
            i
        });
        (i < 128).then_some(Term {
            var: Some(i),
            offset,
        })
    }

    fn predicate(&mut self, cx: &Context, id: u32) -> Option<Predicate> {
        let node = cx.node(id);
        let op = node.op.as_cmp()?;
        if self.width == 0 {
            self.width = cx.node(node.a).width;
            if self.width > 64 {
                return None;
            }
        }
        if !matches!(op, CmpOp::Eq | CmpOp::Ne) {
            let signed = matches!(op, CmpOp::Slt | CmpOp::Sle);
            if self.signed.replace(signed).is_some_and(|s| s != signed) {
                return None;
            }
        }
        Some(Predicate {
            op,
            a: self.term(cx, node.a)?,
            b: self.term(cx, node.b)?,
        })
    }

    fn read(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<Self> {
        let mut input = Self {
            width: 0,
            vars: vec![],
            by_id: IdMap::default(),
            signed: None,
            rows: vec![],
        };
        let mut seen = IdSet::default();
        let mut stack: Vec<_> = es.iter().rev().map(|e| e.index()).collect();
        while let Some(id) = stack.pop() {
            meter.visit().ok()?;
            if !seen.insert(id) {
                continue;
            }
            if seen.len() > MAX_ATOMS {
                return None;
            }
            let n = cx.node(id);
            if n.op == OpCode::And {
                stack.extend([n.b, n.a]);
                continue;
            }
            let row = if n.op == OpCode::Or {
                (input.predicate(cx, n.a)?, Some(input.predicate(cx, n.b)?))
            } else {
                (input.predicate(cx, id)?, None)
            };
            input.rows.push(row);
        }
        (input.vars.len() >= 2 && input.rows.len() >= 3).then_some(input)
    }
}

/// Values in each domain are consecutive ranks starting at lo.
/// For signed order, adding half the modulus maps the sign bit to
/// unsigned rank zero, and commutes with the term's modular shift.
struct Relation {
    op: CmpOp,
    difference: i128,
    reversed: bool,
    period: i128,
}

impl Relation {
    fn new(p: &Predicate, vars: &[Variable], i: usize, j: usize, period: i128) -> Option<Self> {
        let (x, y) = (p.a.var?, p.b.var?);
        if x == y || !((x == i && y == j) || (x == j && y == i)) {
            return None;
        }
        let start = |v: usize, off: i128| {
            let a = &vars[v];
            let base = (a.lo + off).rem_euclid(period);
            if !matches!(p.op, CmpOp::Eq | CmpOp::Ne) && base + a.hi - a.lo >= period {
                return None;
            }
            Some(base)
        };
        Some(Self {
            op: p.op,
            difference: start(x, p.a.offset)? - start(y, p.b.offset)?,
            reversed: x == j,
            period,
        })
    }

    fn holds(&self, d: i128) -> bool {
        let delta = if self.reversed {
            self.difference + d
        } else {
            self.difference - d
        };
        match self.op {
            CmpOp::Eq => delta % self.period == 0,
            CmpOp::Ne => delta % self.period != 0,
            CmpOp::Ult | CmpOp::Slt => delta < 0,
            CmpOp::Ule | CmpOp::Sle => delta <= 0,
        }
    }
}

pub(super) fn trial(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<Trial> {
    let Input {
        width,
        mut vars,
        signed,
        rows,
        ..
    } = Input::read(cx, es, meter)?;
    let period = 1i128 << width;
    let flip = if signed == Some(true) { period / 2 } else { 0 };
    let mut pairs = Vec::new();
    let mut holes = Vec::new();
    for (p, other) in rows {
        let (v, off, k, left) = match (p.a.var, p.b.var) {
            (Some(i), Some(j)) => {
                pairs.push((i, j, p, other));
                continue;
            }
            (Some(v), None) => (v, p.a.offset, p.b.offset, true),
            (None, Some(v)) => (v, p.b.offset, p.a.offset, false),
            _ => return None,
        };
        if other.is_some() {
            return None;
        }
        let b = (k + flip - off).rem_euclid(period);
        let var = &mut vars[v];
        match p.op {
            CmpOp::Ne => holes.push((v, b)),
            CmpOp::Eq => {
                var.lo = var.lo.max(b);
                var.hi = var.hi.min(b);
            }
            _ if off != 0 => return None,
            _ => {
                let strict = i128::from(matches!(p.op, CmpOp::Ult | CmpOp::Slt));
                if left {
                    var.hi = var.hi.min(b - strict);
                } else {
                    var.lo = var.lo.max(b + strict);
                }
            }
        }
        if var.lo > var.hi {
            return Some(Trial::Conflict);
        }
    }
    if pairs.is_empty() || vars.iter().any(|a| a.hi - a.lo >= 128) {
        return None;
    }
    let n = vars.len();
    meter.charge(Counter::PassWork, (n * n) as u64).ok()?;
    let mut values: Vec<_> = vars
        .iter()
        .map(|a| mask((a.hi - a.lo + 1) as usize))
        .collect();
    for (i, b) in holes {
        if (vars[i].lo..=vars[i].hi).contains(&b) {
            values[i] &= !(1u128 << (b - vars[i].lo));
            if values[i] == 0 {
                return Some(Trial::Conflict);
            }
        }
    }
    let mut cuts = vec![vec![Cuts::default(); n]; n];
    for (i, j, p, other) in pairs {
        let a = Relation::new(&p, &vars, i, j, period)?;
        let b = if let Some(p) = other {
            Some(Relation::new(&p, &vars, i, j, period)?)
        } else {
            None
        };
        let (lo, hi) = (vars[i].lo - vars[i].hi, vars[j].hi - vars[j].lo);
        let mut exclude = |d| {
            cuts[i][j].exclude(d);
            cuts[j][i].exclude(-d);
        };
        if p.op == CmpOp::Ne && b.is_none() {
            // Only the differences congruent to a.offset - b.offset.
            let mut d = lo + (a.difference - lo).rem_euclid(period);
            meter.charge(Counter::PassWork, 2).ok()?;
            while d <= hi {
                exclude(d);
                d += period;
            }
        } else {
            meter.charge(Counter::PassWork, (hi - lo + 1) as u64).ok()?;
            for d in lo..=hi {
                if !a.holds(d) && !b.as_ref().is_some_and(|r| r.holds(d)) {
                    exclude(d);
                }
            }
        }
    }
    let width = Width::new(width).ok()?;
    let table = Table { values, cuts };
    let candidate = |values: &[u128]| {
        let mut model = Model::new();
        for (v, &bit) in vars.iter().zip(values) {
            let key = cx.symbol_key(SymbolId(cx.node(v.id).a))?;
            let value = (v.lo + i128::from(bit.trailing_zeros())) ^ flip;
            model.push((key.clone(), BitVec::from_u64(width, value as u64).ok()?));
        }
        Some(model)
    };
    let decision = table
        .search(
            |cost| {
                let count = match cost {
                    Cost::Check(n) => n,
                    Cost::Conflict => 1,
                };
                meter.charge(Counter::PassWork, count as u64)
            },
            candidate,
        )
        .ok()??;
    Some(match decision {
        Decision::Infeasible => Trial::Conflict,
        Decision::Witness(model) => Trial::Candidate(model),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinOp, Error, prove, testutil::Rng};

    #[test]
    fn shifted_signed_unsigned_and_modular_domains_match_enumeration() -> Result<(), Error> {
        let mut r = Rng(741253);
        let mut cx = Context::new();
        let w = Width::new(2)?;
        let vars = [cx.symbol("x", w)?, cx.symbol("y", w)?, cx.symbol("z", w)?];
        let mut solved = 0;
        let mut unsat = 0;
        for signed in [false, true] {
            let mut tests = Vec::new();
            for a in 0..3 {
                let b = (a + 1) % 3;
                let le = if signed { CmpOp::Sle } else { CmpOp::Ule };
                let lt = if signed { CmpOp::Slt } else { CmpOp::Ult };
                for k in 0..4 {
                    let c = cx.constant_u64(w, k)?;
                    tests.push(cx.cmp(le, vars[a], c)?);
                    tests.push(cx.cmp(lt, c, vars[a])?);
                    tests.push(cx.cmp(CmpOp::Ne, c, vars[a])?);
                    let x = cx.bin(BinOp::Add, vars[a], c)?;
                    let y = cx.bin(BinOp::Sub, vars[b], c)?;
                    for op in [le, lt, CmpOp::Ne, CmpOp::Eq] {
                        tests.push(cx.cmp(op, x, vars[b])?);
                        tests.push(cx.cmp(op, vars[a], y)?);
                        let first = cx.cmp(op, x, y)?;
                        let second = cx.cmp(le, vars[b], vars[a])?;
                        tests.push(cx.bin(BinOp::Or, first, second)?);
                    }
                }
            }
            tests.retain(|p| cx.as_const(*p).unwrap().is_none());
            let mut masks = vec![0u64; tests.len()];
            for assignment in 0..64 {
                let v = |shift: u32| BitVec::wrapping_from_u64(w, assignment >> shift);
                let env = [("x".into(), v(0)), ("y".into(), v(2)), ("z".into(), v(4))];
                for (m, x) in masks.iter_mut().zip(cx.eval(&tests, &env[..])?) {
                    if !x.is_zero() {
                        *m |= 1 << assignment;
                    }
                }
            }
            for _ in 0..6000 {
                let mut es = Vec::new();
                let mut valid = u64::MAX;
                for _ in 0..3 + r.below(7) {
                    let i = r.below(tests.len() as u64) as usize;
                    valid &= masks[i];
                    es.push(tests[i]);
                }
                let mut work = Meter::new(prove::Config::default().simplify_budget, None);
                match trial(&cx, &es, &mut work) {
                    Some(Trial::Conflict) => {
                        assert_eq!(valid, 0);
                        unsat += 1;
                    }
                    Some(Trial::Candidate(m)) => {
                        assert_ne!(valid, 0);
                        assert!(cx.eval(&es, &m[..])?.iter().all(|v| !v.is_zero()));
                        solved += 1;
                    }
                    None => {}
                }
            }
        }
        assert!(
            solved > 500 && unsat > 500,
            "{solved} valid assignments, {unsat} conflicts"
        );
        Ok(())
    }
}
