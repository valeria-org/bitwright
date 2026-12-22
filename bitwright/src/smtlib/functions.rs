//! Ground functions over numbers, Booleans and abstract elements.
//!
//! Replace each application by a fresh variable. This is a relaxation:
//! UNSAT is final. A satisfying assignment must additionally define a
//! function, so evaluate each tuple, find inconsistent rows and require
//! congruence at those pairs before checking again. Each such pair can
//! disagree only once. The final rows plus a fixed default form a total
//! interpretation, shared by get-model and arbitrary get-value terms.

#[path = "finite.rs"]
mod finite;

use super::super::{Sort, Uf};
use super::{
    BinOp, Context, Error, Expr, Form, HashMap, Number, Rc, Solver, State, Sx, Theory, Unknown,
    Val, Width, Work,
};
use crate::smtlib::session::Symbol;
use core::fmt::Write;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Argument {
    Boolean(Expr),
    Numeric(Form),
    Array(u32),
}

impl Argument {
    fn new(t: &Theory, value: Val) -> Self {
        match value {
            Val::Bool(e) => Self::Boolean(e),
            Val::IntArray(i) => Self::Array(i),
            Val::Arithmetic(i) | Val::Abstract(i, _) => Self::Numeric(t.terms[i as usize].clone()),
            _ => unreachable!("checked function signature"),
        }
    }

    fn evaluate(&self, cx: &mut Context, solver: &Solver, theory: &Theory) -> Result<Value, Error> {
        match self {
            Self::Array(id) => Ok(Value::Array(theory.array_value(cx, solver, *id)?)),
            Self::Boolean(v) => {
                let v = theory.instantiate(cx, &[*v])?[0];
                let bit = solver
                    .value(cx, v)?
                    .ok_or_else(|| Error::Unsupported("no Boolean model".into()))?;
                Ok(Value::Boolean(!bit.is_zero()))
            }
            Self::Numeric(f) => Ok(Value::Numeric(
                super::evaluate(&f.row, &theory.model_values(&f.row)?)?.plus(f.offset)?,
            )),
        }
    }

    fn equal(&self, other: &Self, state: &mut State<'_, '_>) -> Result<Expr, Error> {
        match (self, other) {
            (Self::Array(a), Self::Array(b)) => state.same_array(*a, *b),
            (Self::Boolean(a), Self::Boolean(b)) => state.cx.cmp(crate::CmpOpExt::Eq, *a, *b),
            (Self::Numeric(a), Self::Numeric(b)) => {
                let d = Form::sum(&[a.clone(), b.clone()], true)?;
                let le = state.arithmetic_atom(&d, false)?;
                let ge = state.arithmetic_atom(&d.scaled(Number::MINUS_ONE)?, false)?;
                state.cx.bin(BinOp::And, le, ge)
            }
            _ => unreachable!("arguments of a single function"),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Value {
    Boolean(bool),
    Numeric(Number),
    Array(Rc<super::arrays::Map>),
}

impl Value {
    fn default_for(sort: Sort) -> Self {
        if sort == Sort::IntArray {
            Self::Array(Default::default())
        } else if sort == Sort::Bool {
            Self::Boolean(false)
        } else {
            Self::Numeric(Number::ZERO)
        }
    }
    fn text(&self, sort: Sort, names: &[String]) -> String {
        match (self, sort) {
            (Self::Array(a), _) => a.text(),
            (Self::Boolean(b), _) => b.to_string(),
            (Self::Numeric(n), Sort::Free(i)) => {
                // Both components are canonical, including the sign. No
                // two distinct values get the same abstract element.
                format!(
                    "(as @bw!{i}!{}!{} {})",
                    n.num,
                    n.den,
                    Symbol(&names[i as usize])
                )
            }
            (Self::Numeric(n), _) => n.text(sort == Sort::Real),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Name {
    User(Rc<str>),
    Div,
    Mod,
    RealDiv,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Call {
    name: Name,
    args: Rc<[Argument]>,
}
impl Call {
    fn tuple(&self, cx: &mut Context, solver: &Solver, t: &Theory) -> Result<Vec<Value>, Error> {
        self.args
            .iter()
            .map(|arg| arg.evaluate(cx, solver, t))
            .collect()
    }
}

type Table = HashMap<Vec<Value>, (Value, usize)>;

#[derive(Default)]
pub(super) struct Functions {
    builtins_only: bool,
    calls: Vec<(Call, Val)>,
    by_call: HashMap<Call, Val>,
    model: HashMap<Name, Table>,
    /// Only a complete interpretation may be read. A new definition can
    /// create a fresh application even when it adds no assertions.
    interpreted: usize,
}

impl Form {
    pub(super) fn variable(&self) -> Option<usize> {
        let &[(v, Number::ONE)] = &*self.row else {
            return None;
        };
        (self.offset == Number::ZERO).then_some(v as usize)
    }
}

impl Argument {
    fn variable(&self) -> Option<usize> {
        match self {
            Self::Boolean(_) | Self::Array(_) => None,
            Self::Numeric(f) => f.variable(),
        }
    }
}

impl Theory {
    /// Two unrelated chains of applications can be forced through the
    /// same function row simply because their arguments start at zero.
    /// Translate independent sets of differences into disjoint ranges.
    /// Integer offsets preserve integrality and every strict inequality.
    /// This is a trial model only. The ordinary row check still follows.
    fn spread_components(&mut self, work: &mut Work<'_>) -> Result<(), Unknown> {
        let f = self.functions.as_ref().expect("functions");
        let n = self.values.len();
        if self.products.is_some() || f.calls.len() < 8 || self.atoms.len() < 2 {
            return Ok(());
        }
        // Keep the origin fixed. Join each pair that must move together.
        // Leave absolute bounds and more general forms at their old values.
        work.charge(n)?;
        let mut parent: Vec<usize> = (0..n).collect();
        fn root(p: &mut [usize], mut i: usize) -> usize {
            while p[i] != i {
                p[i] = p[p[i]];
                i = p[i];
            }
            i
        }
        let mut join = |a: u32, b: u32| {
            let x = root(&mut parent, a as usize);
            let y = root(&mut parent, b as usize);
            parent[x.max(y)] = x.min(y);
        };
        for (atom, _, _) in &self.atoms {
            work.charge(1 + atom.row.len())?;
            if let [(a, Number::ONE), (b, Number::MINUS_ONE)] = &*atom.row {
                join(*a, *b);
            } else {
                for &(v, _) in &*atom.row {
                    join(v, 0);
                }
            }
        }
        // A compound argument stays fixed, so reserve its actual
        // value as well as the variables needed to evaluate it.
        let mut fixed = Vec::new();
        for (call, _) in &f.calls {
            work.charge(1 + call.args.len())?;
            for a in &*call.args {
                if let Argument::Numeric(form) = a
                    && form.variable().is_none()
                {
                    work.charge(2 * form.row.len())?;
                    for &(v, _) in &*form.row {
                        join(v, 0);
                    }
                    let Ok(y) =
                        super::evaluate(&form.row, &self.values).and_then(|v| v.plus(form.offset))
                    else {
                        return Ok(());
                    };
                    let x = y.floor();
                    if x > 0 {
                        fixed.push(x);
                    }
                }
            }
        }
        work.charge(n)?;
        let mut ranges = vec![(i128::MAX, i128::MIN); n];
        for (v, value) in self.values.iter().enumerate() {
            let component = root(&mut parent, v);
            let x = value.floor();
            if component == 0 {
                if x > 0 {
                    fixed.push(x);
                }
            } else {
                let (lo, hi) = &mut ranges[component];
                *lo = (*lo).min(x);
                *hi = (*hi).max(x);
            }
        }
        // Pack into gaps above zero. Starting above the largest fixed
        // variable can make an unrelated later argument such as 2*x
        // exceed the exact numeric range when replaying this model.
        if fixed.len() > 1 {
            work.charge(fixed.len().saturating_mul(fixed.len().ilog2() as usize))?;
            fixed.sort_unstable_by(|a, b| b.cmp(a));
        }
        let mut end = 0i128;
        for (lo, hi) in &mut ranges[1..] {
            if *lo > *hi {
                continue;
            }
            loop {
                let Some(delta) = end.checked_add(1).and_then(|n| n.checked_sub(*lo)) else {
                    return Ok(());
                };
                let Some(last) = hi.checked_add(delta) else {
                    return Ok(());
                };
                if let Some(&x) = fixed.last()
                    && x <= last
                {
                    fixed.pop();
                    end = x;
                    continue;
                }
                *lo = delta;
                end = last;
                break;
            }
        }
        work.charge(n)?;
        let mut trial = self.values.clone();
        for (v, value) in trial.iter_mut().enumerate().skip(1) {
            let component = root(&mut parent, v);
            if component != 0 {
                let Ok(moved) = value.plus(Number::integer(ranges[component].0)) else {
                    return Ok(());
                };
                *value = moved;
            }
        }
        self.values = trial;
        Ok(())
    }

    /// An unconstrained variable need not alias every other unconstrained
    /// variable at zero. Give simple arguments distinct trial values. Keep
    /// every variable in a comparison or compound argument fixed so that
    /// all evaluated arithmetic and Boolean atoms retain their values.
    fn free_arguments(&mut self, work: &mut Work<'_>) -> Result<Vec<bool>, Unknown> {
        let f = self.functions.as_ref().expect("functions");
        let n = self.variables.len() + 1;
        work.charge(n)?;
        let mut free = vec![true; n];
        let mut freeze = |row: &[(u32, Number)]| -> Result<(), Unknown> {
            work.charge(row.len())?;
            for &(v, _) in row {
                free[v as usize] = false;
            }
            Ok(())
        };
        for (atom, _, _) in &self.atoms {
            freeze(&atom.row)?;
        }
        // The variables of a product are live even if the comparison
        // or function argument refers only to the resulting column.
        if let Some(products) = &self.products {
            products.freeze(&mut freeze)?;
        }
        for (call, _) in &f.calls {
            for arg in call.args.iter() {
                if let Argument::Numeric(a) = arg
                    && a.variable().is_none()
                {
                    freeze(&a.row)?;
                }
            }
        }
        self.values.resize(n, Number::ZERO);
        for (call, _) in &f.calls {
            work.charge(call.args.len() + 1)?;
            for v in call.args.iter().filter_map(Argument::variable) {
                if free[v] {
                    self.values[v] = Number::new(v as i128, 1);
                }
            }
        }
        if let Some(products) = &mut self.products {
            // Every product column and its factors were frozen above.
            // Completing free results cannot change any of these values.
            products.prepare(&mut self.values, work)?;
        }
        self.spread_components(work)?;
        Ok(free)
    }

    /// A disagreement between nested applications often exposes just
    /// the outer pair. Add congruence for matching inner pairs in the same
    /// round. These extra clauses are valid for every interpretation.
    fn include_inner_pairs(
        &self,
        conflicts: &mut Vec<(usize, usize, usize)>,
        work: &mut Work<'_>,
    ) -> Result<(), Unknown> {
        let f = self.functions.as_ref().expect("functions");
        if f.calls.len() < 4 || conflicts.len() > 128 {
            return Ok(());
        }
        work.charge(f.calls.len())?;
        let by_result: HashMap<_, _> = f
            .calls
            .iter()
            .enumerate()
            .map(|(i, (_, v))| (Argument::new(self, *v), i))
            .collect();
        let mut seen: std::collections::BTreeSet<_> = conflicts
            .iter()
            .map(|&(i, j, _)| (i.min(j), i.max(j)))
            .collect();
        let limit = conflicts.len() + 256;
        let mut cursor = 0;
        while cursor < conflicts.len() {
            let (i, j, n) = conflicts[cursor];
            cursor += 1;
            work.charge(n + 1)?;
            for (a, b) in f.calls[i].0.args.iter().zip(f.calls[j].0.args.iter()) {
                let (Some(&l), Some(&r)) = (by_result.get(a), by_result.get(b)) else {
                    continue;
                };
                if l == r || !seen.insert((l.min(r), l.max(r))) {
                    continue;
                }
                let (first, second) = (&f.calls[l].0, &f.calls[r].0);
                if first.name != second.name {
                    continue;
                }
                work.charge(first.args.len())?;
                if first
                    .args
                    .iter()
                    .chain(second.args.iter())
                    .all(|v| matches!(v, Argument::Boolean(_)) || v.variable().is_some())
                {
                    conflicts.push((l, r, first.args.len()));
                    if conflicts.len() >= limit {
                        return Ok(());
                    }
                }
            }
        }
        Ok(())
    }
}

impl Functions {
    pub(super) fn forget(&mut self, n: usize) {
        if n < self.interpreted {
            self.model.clear();
            self.interpreted = 0;
        }
        for (call, _) in self.calls.drain(n..) {
            self.by_call.remove(&call);
        }
    }
}

impl Theory {
    /// Share a result between repeated calls. On a zero divisor the
    /// result is unspecified, but equal inputs must still agree. Keep
    /// integer division, remainder and real division in separate tables.
    fn division_entry(&mut self, name: Name, args: Rc<[Argument]>) -> Result<(Form, bool), Error> {
        let real = name == Name::RealDiv;
        let call = Call { name, args };
        let tables = self.functions.get_or_insert_with(|| Functions {
            builtins_only: true,
            ..Functions::default()
        });
        let (result, first) = if let Some(&v) = tables.by_call.get(&call) {
            (v, false)
        } else {
            let v = self.fresh(None, real)?;
            let f = self.functions.as_mut().expect("division functions");
            f.by_call.insert(call.clone(), v);
            f.calls.push((call, v));
            (v, true)
        };
        let Val::Arithmetic(i) = result else {
            unreachable!()
        };
        Ok((self.terms[i as usize].clone(), first))
    }

    pub(super) fn div_pair(&mut self, n: &Form, d: &Form) -> Result<(Form, Form, bool), Error> {
        let args: Rc<[Argument]> =
            Rc::from([Argument::Numeric(n.clone()), Argument::Numeric(d.clone())]);
        let (q, first) = self.division_entry(Name::Div, args.clone())?;
        let (r, second) = self.division_entry(Name::Mod, args)?;
        Ok((q, r, first || second))
    }

    pub(super) fn real_quotient(&mut self, n: &Form, d: &Form) -> Result<(Form, bool), Error> {
        let args = Rc::from([Argument::Numeric(n.clone()), Argument::Numeric(d.clone())]);
        self.division_entry(Name::RealDiv, args)
    }

    /// Outputs are fresh columns in dependency order. Divisions by a
    /// known zero stay free until the congruence check.
    pub(super) fn real_quotients(&self) -> impl Iterator<Item = (usize, &Form, &Form)> {
        self.functions
            .iter()
            .flat_map(|f| f.calls.iter())
            .filter_map(|(call, v)| {
                if call.name != Name::RealDiv {
                    return None;
                }
                let [Argument::Numeric(n), Argument::Numeric(d)] = &*call.args else {
                    unreachable!()
                };
                if d.row.is_empty() {
                    return None;
                }
                let Val::Arithmetic(i) = *v else {
                    unreachable!()
                };
                Some((
                    self.terms[i as usize].variable().expect("quotient column"),
                    n,
                    d,
                ))
            })
    }

    /// A discarded assumption can leave a division table alive. The
    /// constant zero interpretation is valid for *all* arguments of
    /// division by a known zero, even irrational arguments. Check every
    /// output column and do not admit any other kind of application.
    pub(super) fn only_zero_divisors(&self, valid: impl Fn(usize) -> bool) -> bool {
        !self.with_functions()
            && self
                .functions
                .iter()
                .flat_map(|f| &f.calls)
                .all(|(call, v)| {
                    let Val::Arithmetic(i) = *v else { return false };
                    call.name == Name::RealDiv
                        && matches!(&*call.args, [Argument::Numeric(_), Argument::Numeric(d)]
                    if d.row.is_empty() && d.offset == Number::ZERO)
                        && self.terms[i as usize].variable().is_some_and(&valid)
                })
    }

    pub(super) fn real_divide_by_zero(&self, n: Number) -> Number {
        self.zero_entry(Name::RealDiv, n)
    }

    pub(super) fn divide_by_zero(&self, n: Number, rem: bool) -> Number {
        self.zero_entry(if rem { Name::Mod } else { Name::Div }, n)
    }

    fn zero_entry(&self, name: Name, n: Number) -> Number {
        let args = [Value::Numeric(n), Value::Numeric(Number::ZERO)];
        match self
            .functions
            .as_ref()
            .and_then(|f| f.model.get(&name)?.get(args.as_slice()))
        {
            Some((Value::Numeric(v), _)) => *v,
            _ => Number::ZERO,
        }
    }

    pub(crate) fn with_functions(&self) -> bool {
        self.functions.as_ref().is_some_and(|f| !f.builtins_only)
    }

    pub(crate) fn interpreted(&self) -> bool {
        self.arrays.as_ref().is_none_or(|a| a.complete())
            && self
                .functions
                .as_ref()
                .is_none_or(|f| f.interpreted == f.calls.len())
    }

    pub(crate) fn applications(&self) -> usize {
        self.functions.as_ref().map_or(0, |f| f.calls.len())
    }

    pub(in crate::smtlib) fn domain_value(
        &self,
        i: u32,
        sort: u32,
        names: &[String],
    ) -> Result<String, Error> {
        let f = &self.terms[i as usize];
        let n = super::evaluate(&f.row, &self.values)?.plus(f.offset)?;
        Ok(Value::Numeric(n).text(Sort::Free(sort), names))
    }

    pub(in crate::smtlib) fn function_body(&self, name: &str, uf: &Uf, names: &[String]) -> String {
        let f = self.functions.as_ref().expect("functions");
        let default = Value::default_for(uf.result);
        let mut rows = Vec::new();
        if let Some(table) = f.model.get(&Name::User(Rc::from(name))) {
            rows.extend(table.iter().filter(|(_, (result, _))| *result != default));
            rows.sort_unstable_by_key(|(_, (_, index))| *index);
        }
        let mut body = String::new();
        for (args, (result, _)) in &rows {
            body.push_str("(ite ");
            if args.len() > 1 {
                body.push_str("(and ");
            }
            for (i, (arg, sort)) in args.iter().zip(&uf.params).enumerate() {
                if i != 0 {
                    body.push(' ');
                }
                let _ = write!(body, "(= x!{i} {})", arg.text(*sort, names));
            }
            if args.len() > 1 {
                body.push(')');
            }
            let _ = write!(body, " {} ", result.text(uf.result, names));
        }
        body.push_str(&default.text(uf.result, names));
        body.extend(std::iter::repeat_n(')', rows.len()));
        body
    }
}

impl<'s> State<'_, 's> {
    /// Abstract elements are tags from an infinite domain. No arithmetic
    /// on the tags is visible, even between two different declared sorts.
    pub(in crate::smtlib::import) fn abstract_operator(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
        sort: u32,
    ) -> Result<Val, Error> {
        if !matches!(op, "=" | "distinct" | "ite") {
            return Err(sx.err(id, "expected an operator on abstract elements"));
        }
        let numeric = args
            .iter()
            .enumerate()
            .map(|(i, &(at, v))| match v {
                Val::Bool(_) if op == "ite" && i == 0 => Ok((at, v)),
                Val::Abstract(j, k) if sort == k => Ok((at, Val::Arithmetic(j))),
                _ => Err(sx.err(at, "incompatible sorts")),
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(match self.apply_arithmetic(sx, id, op, &numeric)? {
            Val::Arithmetic(i) => Val::Abstract(i, sort),
            v => v,
        })
    }

    pub(in crate::smtlib::import) fn numeric_application(
        &mut self,
        name: &str,
        uf: &Uf,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        let call = Call {
            name: Name::User(Rc::from(name)),
            args: args.iter().map(|&(_, v)| Argument::new(t, v)).collect(),
        };
        let f = t.functions.as_ref().expect("functions");
        let real = t.real && uf.result != Sort::Int;
        let tag = |v| match (uf.result, v) {
            (Sort::Free(sort), Val::Arithmetic(i)) => Val::Abstract(i, sort),
            _ => v,
        };
        if let Some(solver) = self.model {
            let args = call.tuple(self.cx, solver, t)?;
            let value = f
                .model
                .get(&call.name)
                .and_then(|table| table.get(&args))
                .map_or_else(|| Value::default_for(uf.result), |(v, _)| v.clone());
            return match value {
                Value::Boolean(b) => Ok(Val::Bool(self.cx.bool(b)?)),
                Value::Array(v) => t.literal_array(v),
                Value::Numeric(n) => Ok(tag(t.save(Form::constant(n), real)?)),
            };
        }
        if let Some(&v) = f.by_call.get(&call) {
            return Ok(v);
        }
        let result = if uf.result == Sort::IntArray {
            t.array_variable(None)?
        } else if uf.result == Sort::Bool {
            Val::Bool(self.private_symbol(Width::W1)?)
        } else {
            tag(t.fresh(None, real)?)
        };
        let f = self
            .env
            .arithmetic
            .as_mut()
            .and_then(|t| t.functions.as_mut())
            .expect("functions");
        f.by_call.insert(call.clone(), result);
        f.calls.push((call, result));
        Ok(result)
    }

    pub(in crate::smtlib) fn congruence(
        &mut self,
        solver: &Solver,
        work: &mut Work<'_>,
        max_conflicts: u64,
    ) -> Result<Vec<Expr>, Unknown> {
        let unsupported = |e: Error| Unknown::Unsupported(e.to_string());
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        if let Some(model) = &t.quadratic {
            work.charge(t.applications())?;
            if !t.only_zero_divisors(|i| model.values.get(i) == Some(&super::Scalar::ZERO)) {
                return Err(Unknown::Unsupported(
                    "quadratic function interpretation".into(),
                ));
            }
            let f = t.functions.as_mut().expect("functions");
            f.model.clear();
            f.interpreted = f.calls.len();
            return Ok(Vec::new());
        }
        let free = if t.has_arrays() {
            vec![false; t.variables.len() + 1]
        } else {
            t.free_arguments(work)?
        };
        let f = t.functions.as_ref().expect("functions");
        let mut model: HashMap<Name, Table> = HashMap::new();
        let mut conflicts = Vec::new();
        for (i, (call, v)) in f.calls.iter().enumerate() {
            work.step()?;
            for arg in call.args.iter() {
                work.charge(match arg {
                    Argument::Boolean(_) | Argument::Array(_) => 1,
                    Argument::Numeric(form) => 1 + form.row.len(),
                })?;
            }
            let args = call.tuple(self.cx, solver, t).map_err(unsupported)?;
            let result = Argument::new(t, *v)
                .evaluate(self.cx, solver, t)
                .map_err(unsupported)?;
            let (other, j) = model
                .entry(call.name.clone())
                .or_default()
                .entry(args)
                .or_insert((result.clone(), i))
                .clone();
            if result != other {
                // A fresh result is introduced after all its arguments.
                // No earlier call can have read it. If it is free we can
                // simply complete the row with the value chosen earlier.
                if let Value::Numeric(n) = other
                    && let Some(v) = Argument::new(t, *v).variable()
                    && free[v]
                {
                    t.values[v] = n;
                    continue;
                }
                if work.conflicts >= max_conflicts {
                    return Err(work.budget());
                }
                work.conflicts += 1;
                conflicts.push((i, j, call.args.len()));
            }
        }
        if conflicts.is_empty() {
            let t = self.env.arithmetic.as_mut().expect("arithmetic");
            let f = t.functions.as_mut().expect("functions");
            f.interpreted = f.calls.len();
            f.model = model;
            return Ok(Vec::new());
        }
        t.include_inner_pairs(&mut conflicts, work)?;
        conflicts
            .into_iter()
            .map(|(i, j, n)| {
                work.charge(1 + n)?;
                self.congruence_lemma(i, j).map_err(unsupported)
            })
            .collect()
    }
    fn congruence_lemma(&mut self, i: usize, j: usize) -> Result<Expr, Error> {
        let t = self.env.arithmetic.as_ref().expect("arithmetic");
        let calls = &t.functions.as_ref().expect("functions").calls;
        let (a, b) = (calls[i].0.args.clone(), calls[j].0.args.clone());
        let (r, s) = (Argument::new(t, calls[i].1), Argument::new(t, calls[j].1));
        let mut same = self.cx.bool(true)?;
        for (left, right) in a.iter().zip(b.iter()) {
            let eq = left.equal(right, self)?;
            same = self.cx.bin(BinOp::And, same, eq)?;
        }
        let differ = self.cx.not(same)?;
        let equal = r.equal(&s, self)?;
        self.cx.bin(BinOp::Or, differ, equal)
    }
}
