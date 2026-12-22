//! Conjunctions of equality tests on integer arrays need only finitely
//! many labels. Reuse the word array solver's index partitions without
//! imposing machine arithmetic on the input. Preserve every named index,
//! one distinguishing index per required disequality and the cells at
//! those positions. Outside this set the arrays can use one common
//! untouched position. With the size bounds below even a separate
//! label for every cell fits in 64 bits. Literals keep their signed
//! values. Unsupported shapes go through normal arithmetic refinement.
//!
//! Functionality of uninterpreted operations can be relaxed for a
//! refutation. Check all interpreted reads, equalities and function
//! applications before presenting a satisfying answer.

use super::super::{
    Atom, DecidedBy, IdSet, Status,
    equations::{Literal, Problem},
};
use super::{
    Context, Error, Expr, Form, HashMap, Map, Number, Op, Solver, Theory, Unknown, Width, Work,
};
use crate::{ArrayExpr, BitVec, CmpOpExt, SymbolKey, expr::OpCode};

struct Partition {
    words: Context,
    vars: Vec<Expr>,
    bases: Vec<ArrayExpr>,
    arrays: Vec<ArrayExpr>,
    tests: Vec<Expr>,
    signs: Vec<(SymbolKey, BitVec)>,
}

impl Partition {
    fn new(t: &Theory) -> Option<Self> {
        let mut words = Context::new();
        let vars = (0..=t.variables.len())
            .map(|i| words.symbol(SymbolKey::U64(i as u64), Width::W64))
            .collect::<Result<_, _>>()
            .ok()?;
        let a = t.arrays();
        let bases = (0..a.bases.len())
            .map(|i| words.array_symbol(SymbolKey::U64(i as u64), Width::W64, Width::W64))
            .collect::<Result<_, _>>()
            .ok()?;
        let mut out = Self {
            words,
            vars,
            bases,
            arrays: Vec::new(),
            tests: Vec::new(),
            signs: Vec::new(),
        };
        let term = |i: u32| &t.terms[i as usize];
        for node in &a.terms {
            let array = match node.op {
                Op::Base(i) => out.bases[i],
                Op::Constant => {
                    let v = out.form(term(node.default))?;
                    out.words.array_const(Width::W64, v).ok()?
                }
                Op::Store(base, key, value) => {
                    let k = out.form(term(key))?;
                    let v = out.form(term(value))?;
                    out.words
                        .array_store(out.arrays[base as usize], k, v)
                        .ok()?
                }
                Op::Choice(..) | Op::Literal(_) => return None,
            };
            out.arrays.push(array);
        }
        for cell in &a.cells {
            let k = out.form(term(cell.index))?;
            let v = out.form(term(cell.value))?;
            let at = out
                .words
                .array_select(out.arrays[cell.array as usize], k)
                .ok()?;
            out.tests.push(out.words.cmp(CmpOpExt::Eq, v, at).ok()?);
        }
        Some(out)
    }

    fn literal(&mut self, n: Number) -> Option<Expr> {
        let k = i64::try_from(n.num).ok()?;
        (n.den == 1).then_some(())?;
        self.words
            .constant(&BitVec::wrapping_from_u64(Width::W64, k as u64))
            .ok()
    }

    fn form(&mut self, f: &Form) -> Option<Expr> {
        if f.row.is_empty() {
            self.literal(f.offset)
        } else {
            Some(self.vars[f.variable()?])
        }
    }

    fn pair(&mut self, eq: &Atom) -> Option<[Expr; 2]> {
        match *eq.row {
            [(x, Number::ONE)] => Some([self.vars[x as usize], self.literal(eq.bound)?]),
            [(x, Number::ONE), (y, Number::MINUS_ONE)] if eq.bound == Number::ZERO => {
                Some([self.vars[x as usize], self.vars[y as usize]])
            }
            _ => None,
        }
    }

    /// The two guarded equalities used by a read-over-write can be
    /// represented as a single conditional assignment.
    fn choice(&mut self, p: &Problem<'_>, at: u32) -> Option<Expr> {
        let n = p.cx.node(at);
        let Literal(c, pos) = p.signed(Literal(n.a, true));
        let [i, j] = self.pair(&p.equation(Literal(c, true))?)?;
        let guard = self.words.cmp(CmpOpExt::Eq, i, j).ok()?;
        let a = self.pair(&p.equation(Literal(n.b, true))?)?;
        let b = self.pair(&p.equation(Literal(n.c, true))?)?;
        for (u, &target) in a.iter().enumerate() {
            if let Some(v) = b.iter().position(|&x| x == target) {
                let (x, y) = (a[1 - u], b[1 - v]);
                let value = if pos {
                    self.words.select(guard, x, y)
                } else {
                    self.words.select(guard, y, x)
                }
                .ok()?;
                return self.words.cmp(CmpOpExt::Eq, target, value).ok();
            }
        }
        None
    }

    fn translate(&mut self, cx: &Context, t: &Theory, ps: &[Expr]) -> Option<()> {
        let p = Problem { cx, t };
        let equations: HashMap<_, _> = t
            .arrays()
            .equations
            .iter()
            .map(|&(x, y, e)| (e.index(), (x, y)))
            .collect();
        let mut seen = IdSet::default();
        let mut todo: Vec<_> = ps.iter().map(|e| Literal(e.index(), true)).collect();
        while let Some(l) = todo.pop() {
            if !seen.insert((l.0, l.1)) {
                continue;
            }
            let Literal(id, positive) = p.signed(l);
            let n = cx.node(id);
            let test = if let Some(&(x, y)) = equations.get(&id) {
                let key = cx.symbol_key(crate::SymbolId(n.a))?.clone();
                self.signs.push((key, BitVec::from_bool(positive)));
                self.words
                    .array_eq(self.arrays[x as usize], self.arrays[y as usize])
                    .ok()?
            } else if let Some(eq) = p.equation(Literal(id, true)) {
                let [x, y] = self.pair(&eq)?;
                self.words.cmp(CmpOpExt::Eq, x, y).ok()?
            } else if let Some(pair) = p.split(l, true) {
                todo.extend(pair);
                continue;
            } else if n.op == OpCode::Select && positive {
                self.choice(&p, id)?
            } else if n.op == OpCode::Const && cx.const_val(id)?.is_zero() != positive {
                continue;
            } else {
                return None;
            };
            self.tests.push(if positive {
                test
            } else {
                self.words.not(test).ok()?
            });
        }
        Some(())
    }
}

fn number(v: BitVec) -> Number {
    Number::integer(i128::from(v.to_u64().expect("64-bit label") as i64))
}

impl Theory {
    pub(in crate::smtlib::import::arithmetic) fn try_partition(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        ps: &[Expr],
        work: &mut Work<'_>,
    ) -> Result<Option<Status>, Error> {
        let a = self.arrays();
        let cfg = solver.config().prove;
        let size =
            a.terms.len() + a.cells.len() + a.equations.len() + ps.len() + self.variables.len();
        if (a.cells.is_empty() && a.equations.is_empty())
            || size > cfg.max_nodes.min(100_000)
            || work.limit != u64::MAX
            || cfg.max_conflicts <= work.conflicts
            || !cfg.simplify
        {
            return Ok(None);
        }
        let Some(mut q) = Partition::new(self) else {
            return Ok(None);
        };
        if q.translate(cx, self, ps).is_none() {
            return Ok(None);
        }
        let result = crate::solve::array_partition(&mut q.words, &q.tests, &cfg, work.deadline);
        if work.expired() {
            return Ok(Some(solver.arithmetic_unknown(Unknown::Deadline)));
        }
        let (model, arrays) = match result {
            Some(Ok(pair)) => pair,
            Some(Err(())) => {
                return solver.arithmetic_decision(
                    cx,
                    ps,
                    Err((0..ps.len()).collect()),
                    DecidedBy::Congruence,
                );
            }
            None => return Ok(None),
        };
        let mut values = vec![Number::ZERO; q.vars.len()];
        for (key, value) in model {
            let SymbolKey::U64(v) = key else {
                return Ok(None);
            };
            values[v as usize] = number(value);
        }
        let mut maps = vec![Map::default(); a.bases.len()];
        for (key, array) in arrays {
            let SymbolKey::U64(base) = key else {
                return Ok(None);
            };
            let base = base as usize;
            let map = &mut maps[base];
            map.default = number(array.default);
            for (k, v) in array.entries {
                map.put(number(k), number(v));
            }
            let default = a.bases[base].1;
            let v = self.terms[default as usize]
                .variable()
                .expect("base default");
            values[v] = map.default;
        }
        for id in cx.symbols_in(ps)? {
            if let Some(&k) = self.by_symbol.get(&id) {
                let key = cx.symbol_key(id).expect("comparison");
                let Ok(bit) = self.atoms[k].0.holds(&values) else {
                    return Ok(None);
                };
                q.signs.push((key.clone(), BitVec::from_bool(bit)));
            }
        }
        let status = solver.arithmetic_decision(cx, ps, Ok(q.signs), DecidedBy::Congruence)?;
        if status == Some(Status::Sat) {
            self.values = values;
            self.arrays_mut().candidate = Some(maps);
        }
        Ok(status)
    }
}
