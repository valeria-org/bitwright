//! Integer arrays as finite maps with an explicit default.
//!
//! The index set is infinite. Outside the finitely many reads, writes and
//! witnesses, each array can use a single default. A store preserves that
//! default. If two arrays are equal they agree at every index and on their
//! defaults. A disequality can always be witnessed at one fresh index.
//! Check these conditions against each candidate before publishing a model.

use super::{
    BinOp, Context, Error, Expr, Form, HashMap, Number, Rc, Solver, State, Sx, Theory, Unknown,
    Val, Width, Work, evaluate,
};
use std::collections::BTreeMap;
use std::fmt::Write;

#[path = "array_pairs.rs"]
mod pairs;
#[path = "index_partition.rs"]
mod partition;
#[path = "array_paths.rs"]
mod paths;

#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct Map {
    default: Number,
    cells: BTreeMap<Number, Number>,
}

impl Map {
    fn get(&self, key: Number) -> Number {
        self.cells.get(&key).copied().unwrap_or(self.default)
    }
    fn put(&mut self, key: Number, value: Number) {
        if value == self.default {
            self.cells.remove(&key);
        } else {
            self.cells.insert(key, value);
        }
    }

    pub(super) fn text(&self) -> String {
        let mut out = "(store ".repeat(self.cells.len());
        let _ = write!(
            out,
            "((as const (Array Int Int)) {})",
            self.default.text(false)
        );
        for (k, v) in &self.cells {
            let _ = write!(out, " {} {})", k.text(false), v.text(false));
        }
        out
    }
}

#[derive(Clone)]
enum Op {
    Base(usize),
    Constant,
    Store(u32, u32, u32),
    Choice(Expr, u32, u32),
    /// A function application in a get-value query.
    Literal(Rc<Map>),
}

struct Term {
    op: Op,
    default: u32,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Mark {
    terms: usize,
    bases: usize,
    reads: usize,
    cells: usize,
    equations: usize,
}

#[derive(Clone, Copy)]
struct Cell {
    array: u32,
    index: u32,
    value: u32,
}

#[derive(Default)]
pub(super) struct Arrays {
    terms: Vec<Term>,
    bases: Vec<(Option<String>, u32)>,
    cache: HashMap<(u32, u32), u32>,
    reads: Vec<(u32, u32)>,
    cells: Vec<Cell>,
    equations: Vec<(u32, u32, Expr)>,
    names: HashMap<(u32, u32), Expr>,
    model: Vec<Rc<Map>>,
    candidate: Option<Vec<Map>>,
    complete: Mark,
}
impl Arrays {
    pub(super) fn clear_candidate(&mut self) {
        self.candidate = None;
    }

    pub(super) fn mark(&self) -> Mark {
        Mark {
            terms: self.terms.len(),
            bases: self.bases.len(),
            reads: self.reads.len(),
            cells: self.cells.len(),
            equations: self.equations.len(),
        }
    }
    pub(super) fn forget(&mut self, mark: Mark) {
        self.terms.truncate(mark.terms);
        self.bases.truncate(mark.bases);
        self.cells.truncate(mark.cells);
        for key in self.reads.drain(mark.reads..) {
            self.cache.remove(&key);
        }
        for (a, b, _) in self.equations.drain(mark.equations..) {
            self.names.remove(&(a, b));
        }
        if self.complete.bases > mark.bases
            || self.complete.cells > mark.cells
            || self.complete.equations > mark.equations
        {
            self.model.clear();
            self.complete = Mark::default();
        }
    }
    pub(super) fn complete(&self) -> bool {
        self.complete.bases == self.bases.len()
            && self.complete.cells == self.cells.len()
            && self.complete.equations == self.equations.len()
    }
    fn push(&mut self, op: Op, default: u32) -> Result<Val, Error> {
        let id = self
            .terms
            .len()
            .try_into()
            .map_err(|_| Error::Unsupported("too many array terms".into()))?;
        self.terms.push(Term { op, default });
        Ok(Val::IntArray(id))
    }
    fn remember(&mut self, id: u32, key: u32, value: u32) {
        self.cache.insert((id, key), value);
        self.reads.push((id, key));
    }
}

impl Theory {
    pub(in crate::smtlib) fn has_arrays(&self) -> bool {
        self.arrays.is_some()
    }
    /// Whether a model of the numbers alone says too little. A read is a fresh number until it
    /// is compared with its array, also where that is made of constants and stores only.
    pub(in crate::smtlib) fn needs_interpretation(&self) -> bool {
        self.applications() != 0
            || self.arrays.as_ref().is_some_and(|a| {
                !a.bases.is_empty() || !a.cells.is_empty() || !a.equations.is_empty()
            })
    }

    /// The element of an array in the model, read off its definition. This shares nothing with
    /// the construction of the model.
    fn element(
        &self,
        cx: &mut Context,
        solver: &Solver,
        mut id: u32,
        at: Number,
        work: &mut Work<'_>,
    ) -> Result<Option<Number>, Unknown> {
        let a = self.arrays();
        loop {
            work.step()?;
            let term = &a.terms[id as usize];
            id = match &term.op {
                Op::Base(b) => return Ok(a.model.get(*b).map(|m| m.get(at))),
                Op::Constant => return self.integer(term.default).map(Some).map_err(unsupported),
                Op::Literal(m) => return Ok(Some(m.get(at))),
                Op::Store(_, i, v) if self.integer(*i).map_err(unsupported)? == at => {
                    return self.integer(*v).map(Some).map_err(unsupported);
                }
                Op::Store(base, ..) => *base,
                Op::Choice(c, t, f) => {
                    if self.boolean(cx, solver, *c).map_err(unsupported)? {
                        *t
                    } else {
                        *f
                    }
                }
            };
        }
    }

    /// The last test of a satisfying answer with arrays, whichever way it was found: in the model
    /// every comparison has the truth value the assertions were evaluated with, every read
    /// gives the element of its array, and every equation of arrays holds or fails as it says.
    pub(in crate::smtlib) fn arrays_hold(
        &self,
        cx: &mut Context,
        solver: &Solver,
        assumptions: &[Expr],
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        let Some(a) = &self.arrays else {
            return Ok(true);
        };
        if a.cells.is_empty() && a.equations.is_empty() {
            return Ok(true);
        }
        let mut ps = solver.assertions().to_vec();
        ps.extend_from_slice(assumptions);
        let mut atoms = Vec::new();
        let mut expected = Vec::new();
        for id in cx.symbols_in(&ps).map_err(unsupported)? {
            work.step()?;
            if let Some(&i) = self.by_symbol.get(&id) {
                let (atom, symbol, _) = &self.atoms[i];
                atoms.push(*symbol);
                expected.push(self.model_atom(atom).map_err(unsupported)?);
            }
        }
        if !atoms.is_empty() {
            let Some(values) = solver.values(cx, &atoms).map_err(unsupported)? else {
                return Ok(false);
            };
            if values.iter().zip(expected).any(|(v, b)| v.is_zero() == b) {
                return Ok(false);
            }
        }
        for c in &a.cells {
            let at = self.integer(c.index).map_err(unsupported)?;
            let value = self.integer(c.value).map_err(unsupported)?;
            if self.element(cx, solver, c.array, at, work)? != Some(value) {
                return Ok(false);
            }
        }
        for &(x, y, eq) in &a.equations {
            work.step()?;
            let left = self.array_value(cx, solver, x).map_err(unsupported)?;
            let right = self.array_value(cx, solver, y).map_err(unsupported)?;
            work.charge(left.cells.len() + right.cells.len())?;
            if (left == right) != self.boolean(cx, solver, eq).map_err(unsupported)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn arrays(&self) -> &Arrays {
        self.arrays.as_deref().expect("integer arrays")
    }
    fn arrays_mut(&mut self) -> &mut Arrays {
        self.arrays.as_deref_mut().expect("integer arrays")
    }
    fn fresh_integer(&mut self) -> Result<u32, Error> {
        let Val::Arithmetic(i) = self.fresh(None, false)? else {
            unreachable!()
        };
        Ok(i)
    }
    pub(in crate::smtlib::import) fn array_variable(
        &mut self,
        name: Option<String>,
    ) -> Result<Val, Error> {
        let default = self.fresh_integer()?;
        let a = self.arrays_mut();
        let base = a.bases.len();
        a.bases.push((name, default));
        a.push(Op::Base(base), default)
    }
    pub(in crate::smtlib::import) fn constant_array(&mut self, value: Val) -> Result<Val, Error> {
        if self.has_arrays()
            && let Val::Arithmetic(i) = value
        {
            return self.arrays_mut().push(Op::Constant, i);
        }
        Err(Error::Unsupported(
            "expected an integer array element".into(),
        ))
    }
    pub(super) fn literal_array(&mut self, value: Rc<Map>) -> Result<Val, Error> {
        let Val::Arithmetic(d) = self.save(Form::constant(value.default), false)? else {
            unreachable!()
        };
        self.arrays_mut().push(Op::Literal(value), d)
    }
    pub(in crate::smtlib) fn array_bindings(&self) -> impl Iterator<Item = (&str, String)> {
        self.arrays.iter().flat_map(|a| {
            a.bases
                .iter()
                .zip(&a.model)
                .filter_map(|((name, _), array)| Some((name.as_deref()?, array.text())))
        })
    }
    fn integer(&self, i: u32) -> Result<Number, Error> {
        let f = &self.terms[i as usize];
        evaluate(&f.row, &self.values)?.plus(f.offset)
    }
    fn boolean(&self, cx: &mut Context, solver: &Solver, cond: Expr) -> Result<bool, Error> {
        let guard = self.instantiate(cx, &[cond])?[0];
        let value = solver
            .value(cx, guard)?
            .ok_or_else(|| Error::Unsupported("no Boolean model".into()))?;
        Ok(!value.is_zero())
    }
    pub(super) fn array_value(
        &self,
        cx: &mut Context,
        solver: &Solver,
        mut id: u32,
    ) -> Result<Rc<Map>, Error> {
        let a = self.arrays();
        let mut changes = Vec::new();
        let mut value = loop {
            let term = &a.terms[id as usize];
            match &term.op {
                Op::Base(base) => {
                    break a
                        .model
                        .get(*base)
                        .cloned()
                        .ok_or_else(|| Error::Unsupported("no array model".into()))?;
                }
                Op::Constant => {
                    break Rc::new(Map {
                        default: self.integer(term.default)?,
                        ..Map::default()
                    });
                }
                Op::Literal(v) => break v.clone(),
                Op::Store(base, i, v) => {
                    changes.push((*i, *v));
                    id = *base;
                }
                Op::Choice(c, t, f) => {
                    id = if self.boolean(cx, solver, *c)? {
                        *t
                    } else {
                        *f
                    }
                }
            }
        };
        for (i, v) in changes.into_iter().rev() {
            Rc::make_mut(&mut value).put(self.integer(i)?, self.integer(v)?);
        }
        Ok(value)
    }
    pub(in crate::smtlib) fn array_text(
        &self,
        cx: &mut Context,
        solver: &Solver,
        id: u32,
    ) -> Result<String, Error> {
        Ok(self.array_value(cx, solver, id)?.text())
    }
}

impl State<'_, '_> {
    fn numeric(&self) -> &Theory {
        self.env.arithmetic.as_deref().expect("numeric session")
    }
    fn numeric_mut(&mut self) -> &mut Theory {
        self.env.arithmetic.as_deref_mut().expect("numeric session")
    }

    fn same_integer(&mut self, x: u32, y: u32) -> Result<Expr, Error> {
        if x == y {
            return self.cx.bool(true);
        }
        let t = self.numeric();
        let d = Form::sum(
            &[t.terms[x as usize].clone(), t.terms[y as usize].clone()],
            true,
        )?;
        let a = self.arithmetic_atom(&d, false)?;
        let b = self.arithmetic_atom(&d.scaled(Number::MINUS_ONE)?, false)?;
        self.cx.bin(BinOp::And, a, b)
    }
    fn choose_integer(&mut self, c: Expr, x: u32, y: u32) -> Result<u32, Error> {
        if x == y {
            return Ok(x);
        }
        if let Some(b) = self.cx.as_const(c)? {
            return Ok(if b.is_zero() { y } else { x });
        }
        if let Some(solver) = self.model {
            return Ok(
                if self
                    .env
                    .arithmetic
                    .as_ref()
                    .expect("numeric session")
                    .boolean(self.cx, solver, c)?
                {
                    x
                } else {
                    y
                },
            );
        }
        let v = self.numeric_mut().fresh_integer()?;
        let a = self.same_integer(v, x)?;
        let b = self.same_integer(v, y)?;
        self.env.out.assertions.push(self.cx.select(c, a, b)?);
        Ok(v)
    }

    pub(super) fn same_array(&mut self, a: u32, b: u32) -> Result<Expr, Error> {
        if a == b {
            return self.cx.bool(true);
        }
        if let Some(solver) = self.model {
            let t = self.env.arithmetic.as_ref().expect("numeric session");
            let same = t.array_value(self.cx, solver, a)? == t.array_value(self.cx, solver, b)?;
            return self.cx.bool(same);
        }
        let key = (a.min(b), a.max(b));
        if let Some(&v) = self.numeric().arrays().names.get(&key) {
            return Ok(v);
        }
        let v = self.private_symbol(Width::W1)?;
        let a = self.numeric_mut().arrays_mut();
        a.names.insert(key, v);
        a.equations.push((key.0, key.1, v));
        Ok(v)
    }

    // A ground read is one number, regardless of the number of stores.
    // Follow the selected branch only once we know the candidate indices.
    fn read_integer(&mut self, id: u32, key: u32) -> Result<u32, Error> {
        if let Some(solver) = self.model {
            let t = self.env.arithmetic.as_ref().expect("numeric session");
            let value = t.array_value(self.cx, solver, id)?.get(t.integer(key)?);
            let Val::Arithmetic(result) = self.numeric_mut().save(Form::constant(value), false)?
            else {
                unreachable!()
            };
            return Ok(result);
        }
        let t = self.numeric();
        let arrays = t.arrays();
        if let Some(&v) = arrays.cache.get(&(id, key)) {
            return Ok(v);
        }
        let term = &arrays.terms[id as usize];
        match term.op {
            Op::Constant => return Ok(term.default),
            Op::Store(_, i, v) if t.terms[i as usize] == t.terms[key as usize] => return Ok(v),
            _ => {}
        }
        let value = self.numeric_mut().fresh_integer()?;
        let a = self.numeric_mut().arrays_mut();
        a.remember(id, key, value);
        a.cells.push(Cell {
            array: id,
            index: key,
            value,
        });
        Ok(value)
    }
}

impl<'s> State<'_, 's> {
    pub(in crate::smtlib::import) fn array_operator(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let wrong = || sx.err(id, "expected matching integer array operands");
        match (op, args) {
            ("select", &[(_, Val::IntArray(a)), (_, Val::Arithmetic(key))]) => {
                Ok(Val::Arithmetic(self.read_integer(a, key)?))
            }
            (
                "store",
                &[
                    (_, Val::IntArray(a)),
                    (_, Val::Arithmetic(key)),
                    (_, Val::Arithmetic(value)),
                ],
            ) => {
                let t = self.numeric_mut();
                let mut base = a;
                if let Op::Store(prev, i, _) = t.arrays().terms[a as usize].op
                    && t.terms[i as usize] == t.terms[key as usize]
                {
                    base = prev;
                }
                let default = t.arrays().terms[base as usize].default;
                t.arrays_mut().push(Op::Store(base, key, value), default)
            }
            (
                "ite",
                &[
                    (_, Val::Bool(c)),
                    (_, Val::IntArray(x)),
                    (_, Val::IntArray(y)),
                ],
            ) => {
                if x == y {
                    return Ok(Val::IntArray(x));
                }
                if let Some(b) = self.cx.as_const(c)? {
                    return Ok(Val::IntArray(if b.is_zero() { y } else { x }));
                }
                let a = self.numeric().arrays();
                let default = self.choose_integer(
                    c,
                    a.terms[x as usize].default,
                    a.terms[y as usize].default,
                )?;
                self.numeric_mut()
                    .arrays_mut()
                    .push(Op::Choice(c, x, y), default)
            }
            ("=" | "distinct", values) if values.len() >= 2 => {
                let mut result = self.cx.bool(true)?;
                for (i, &(_, item)) in values.iter().enumerate() {
                    let Val::IntArray(a) = item else {
                        return Err(wrong());
                    };
                    let start = if op == "=" { i.saturating_sub(1) } else { 0 };
                    for &(_, prev) in &values[start..i] {
                        let Val::IntArray(b) = prev else {
                            return Err(wrong());
                        };
                        let mut eq = self.same_array(a, b)?;
                        if op == "distinct" {
                            eq = self.cx.not(eq)?;
                        }
                        result = self.cx.bin(BinOp::And, result, eq)?;
                    }
                }
                Ok(Val::Bool(result))
            }
            _ => Err(wrong()),
        }
    }
}

enum Violation {
    Path(paths::Conflict),
    Equal(Expr, u32, u32, Option<u32>),
    Different(Expr, u32, u32),
}

fn unsupported(e: Error) -> Unknown {
    Unknown::Unsupported(e.to_string())
}

impl Theory {
    fn check_arrays(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        assumptions: &[Expr],
        work: &mut Work<'_>,
    ) -> Result<Vec<Violation>, Unknown> {
        let seed = self.arrays_mut().candidate.take();
        let arrays = self.arrays();
        let mut maps = seed.unwrap_or_else(|| vec![Map::default(); arrays.bases.len()]);
        for (&(_, default), map) in arrays.bases.iter().zip(&mut maps) {
            work.step()?;
            map.default = self.integer(default).map_err(unsupported)?;
        }
        let mut indices = BTreeMap::new();
        let mut conflicts = Vec::new();
        for cell in &arrays.cells {
            work.step()?;
            indices
                .entry(self.integer(cell.index).map_err(unsupported)?)
                .or_insert(cell.index);
        }
        for term in &arrays.terms {
            work.step()?;
            if let Op::Store(_, key, _) = term.op {
                indices
                    .entry(self.integer(key).map_err(unsupported)?)
                    .or_insert(key);
            }
        }
        {
            let paths = self.complete_cells(cx, solver, &indices, &mut maps, work)?;
            if !paths.is_empty() {
                return Ok(paths.into_iter().map(Violation::Path).collect());
            }
        }
        self.arrays_mut().model = maps.into_iter().map(Rc::new).collect();
        let a = self.arrays();
        let mut different = Vec::new();
        for &(x, y, eq) in &a.equations {
            work.step()?;
            let left = self.array_value(cx, solver, x).map_err(unsupported)?;
            let right = self.array_value(cx, solver, y).map_err(unsupported)?;
            work.charge(left.cells.len() + right.cells.len())?;
            if self.boolean(cx, solver, eq).map_err(unsupported)? {
                if left.default != right.default {
                    conflicts.push(Violation::Equal(eq, x, y, None));
                } else if let Some(&k) = left
                    .cells
                    .keys()
                    .chain(right.cells.keys())
                    .find(|&&k| left.get(k) != right.get(k))
                {
                    let key = indices
                        .get(&k)
                        .copied()
                        .ok_or_else(|| Unknown::Unsupported("missing array index".into()))?;
                    conflicts.push(Violation::Equal(eq, x, y, Some(key)));
                }
            } else if left == right {
                different.push((eq, x, y));
            }
        }
        if conflicts.is_empty() && !different.is_empty() {
            // Unchosen branches may leave an array equality false simply
            // because the Boolean relaxation has no reason to assert it.
            // Test the actual equalities against the full original formula
            // before introducing any new distinguishing indices.
            let mut repaired = false;
            if a.terms.iter().all(|n| !matches!(n.op, Op::Choice(..)))
                && let Some(model) = solver.model()
            {
                let mut true_keys = std::collections::BTreeSet::new();
                for &(eq, _, _) in &different {
                    let id = cx
                        .symbol_id(eq)
                        .map_err(unsupported)?
                        .expect("array equality");
                    true_keys.insert(cx.symbol_key(id).expect("comparison").clone());
                }
                work.charge(
                    model.len() + true_keys.len() + solver.assertions().len() + assumptions.len(),
                )?;
                let mut trial = model.clone();
                trial.retain(|(k, _)| !true_keys.contains(k));
                trial.extend(
                    true_keys
                        .into_iter()
                        .map(|k| (k, crate::BitVec::from_bool(true))),
                );
                let mut ps = solver.assertions().to_vec();
                ps.extend_from_slice(assumptions);
                repaired = solver
                    .arithmetic_decision(cx, &ps, Ok(trial), super::DecidedBy::Congruence)
                    .map_err(unsupported)?
                    == Some(super::Status::Sat);
            }
            if !repaired {
                conflicts.extend(
                    different
                        .into_iter()
                        .map(|(e, x, y)| Violation::Different(e, x, y)),
                );
            }
        }
        if conflicts.is_empty() {
            self.arrays_mut().complete = a.mark();
        }
        Ok(conflicts)
    }
}

impl State<'_, '_> {
    fn separate(
        &mut self,
        conflict: Violation,
        solver: &Solver,
        work: &mut Work<'_>,
    ) -> Result<Expr, Unknown> {
        let (premise, conclusion) = match conflict {
            Violation::Path(c) => return c.lemma(self, solver, work),
            Violation::Equal(eq, x, y, key) => {
                let (i, j) = if let Some(k) = key {
                    (
                        self.read_integer(x, k).map_err(unsupported)?,
                        self.read_integer(y, k).map_err(unsupported)?,
                    )
                } else {
                    let terms = &self.numeric().arrays().terms;
                    (terms[x as usize].default, terms[y as usize].default)
                };
                (eq, self.same_integer(i, j).map_err(unsupported)?)
            }
            Violation::Different(eq, x, y) => {
                let k = self.numeric_mut().fresh_integer().map_err(unsupported)?;
                let (i, j) = (
                    self.read_integer(x, k).map_err(unsupported)?,
                    self.read_integer(y, k).map_err(unsupported)?,
                );
                (self.same_integer(i, j).map_err(unsupported)?, eq)
            }
        };
        let neg = self.cx.not(premise).map_err(unsupported)?;
        self.cx.bin(BinOp::Or, neg, conclusion).map_err(unsupported)
    }
    pub(in crate::smtlib) fn refine(
        &mut self,
        solver: &mut Solver,
        assumptions: &[Expr],
        work: &mut Work<'_>,
        max_conflicts: u64,
    ) -> Result<Vec<Expr>, Unknown> {
        if self.numeric().has_arrays() {
            let t = self.env.arithmetic.as_mut().expect("integer arrays");
            let conflicts = t.check_arrays(self.cx, solver, assumptions, work)?;
            if !conflicts.is_empty() {
                let mut lemmas = Vec::new();
                if !work.paired_reads {
                    work.paired_reads = true;
                    // Large differences of indices may not be representable.
                    // In that case keep the ordinary lazy conflict path.
                    let mark = self.numeric().mark();
                    match self.pair_reads(solver, work, &mut lemmas) {
                        Err(Unknown::Unsupported(_)) => {
                            self.numeric_mut().forget(mark);
                            lemmas.clear();
                        }
                        result => result?,
                    }
                }
                for conflict in conflicts {
                    if work.conflicts >= max_conflicts {
                        return Err(work.budget());
                    }
                    work.conflicts += 1;
                    work.step()?;
                    lemmas.push(self.separate(conflict, solver, work)?);
                }
                return Ok(lemmas);
            }
        }
        if self.numeric().applications() != 0 {
            self.congruence(solver, work, max_conflicts)
        } else {
            Ok(Vec::new())
        }
    }
}
