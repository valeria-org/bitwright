//! Numeric SMT-LIB sessions. Normalize every comparison to one bound
//! on a sparse linear form. Keep difference logic on the graph solvers,
//! even in a linear session whose current checks need nothing stronger.

use super::{BinOp, Context, Error, Expr, HashMap, Sort, State, Sx, Val, Width};
use crate::SymbolId;
use crate::engine::Deadline;
use crate::hash::{IdMap, IdSet};
use crate::prove::Unknown;
use crate::solve::{DecidedBy, Solver, Status};
use hashbrown::HashTable;
use std::hash::{BuildHasher, RandomState};
use std::rc::Rc;

#[path = "integer_arrays.rs"]
mod arrays;
#[path = "boolean.rs"]
mod boolean;
#[path = "division.rs"]
mod division;
#[path = "equations.rs"]
mod equations;
#[path = "field_model.rs"]
mod field_model;
#[path = "flat.rs"]
mod flat;
#[path = "functions.rs"]
mod functions;
#[path = "idl.rs"]
mod idl;
#[path = "linear.rs"]
mod linear;
#[path = "mixed.rs"]
mod mixed;
#[path = "nonlinear.rs"]
mod nonlinear;
#[path = "number.rs"]
mod number;
#[path = "quadratic_value.rs"]
mod quadratic_value;
#[path = "real_root.rs"]
mod real_root;
#[path = "signed.rs"]
mod signed;
#[path = "tower.rs"]
mod tower;

use field_model::ExactModel;
use number::{Number, gcd};
use quadratic_value::{Field, Scalar};
use real_root::{Element as ModelScalar, Root};
use tower::{Tower, Value as TowerValue};

const LARGE: &str = "arithmetic needs a larger numerator or denominator";

fn large() -> Error {
    Error::Unsupported(LARGE.into())
}

/// Whether the numbers here were too small for something.
pub(in crate::smtlib) fn is_too_large(e: &Error) -> bool {
    matches!(e, Error::Unsupported(m) if says_too_large(m))
}

pub(in crate::smtlib) fn says_too_large(why: &str) -> bool {
    why.contains(LARGE)
}

type Row = Rc<[(u32, Number)]>;

/// Variables are numbered from one. The graph solver reserves zero for
/// the origin. A row is sorted, unique and has no zero coefficients.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Form {
    row: Row,
    offset: Number,
}

fn evaluate(row: &[(u32, Number)], values: &[Number]) -> Result<Number, Error> {
    row.iter().try_fold(Number::ZERO, |s, &(v, c)| {
        let value = values.get(v as usize).copied().unwrap_or_default();
        s.add_product(c, value)
    })
}

impl Form {
    fn constant(offset: Number) -> Self {
        Self {
            offset,
            ..Self::default()
        }
    }

    fn scaled(&self, factor: Number) -> Result<Self, Error> {
        if factor == Number::ZERO {
            return Ok(Self::default());
        }
        if factor == Number::ONE {
            return Ok(self.clone());
        }
        let row = self
            .row
            .iter()
            .map(|&(v, c)| Ok((v, c.times(factor)?)))
            .collect::<Result<_, Error>>()?;
        Ok(Self {
            row,
            offset: self.offset.times(factor)?,
        })
    }

    /// Flatten an n-ary sum once, including cancellations across all
    /// operands. Repeated pairwise merging would be quadratic on long sums.
    fn sum(terms: &[Self], subtract: bool) -> Result<Self, Error> {
        if let [a, b] = terms
            && b.row.is_empty()
        {
            let delta = if subtract {
                b.offset.negate()?
            } else {
                b.offset
            };
            return Ok(Self {
                row: a.row.clone(),
                offset: a.offset.plus(delta)?,
            });
        }
        let mut row = Vec::with_capacity(terms.iter().map(|t| t.row.len()).sum());
        let mut offset = Number::ZERO;
        for (i, t) in terms.iter().enumerate() {
            if subtract && i != 0 {
                offset = offset.plus(t.offset.negate()?)?;
                for &(v, c) in &*t.row {
                    row.push((v, c.negate()?));
                }
            } else {
                offset = offset.plus(t.offset)?;
                row.extend_from_slice(&t.row);
            }
        }
        Self::collect(row, offset)
    }

    fn collect(mut row: Vec<(u32, Number)>, offset: Number) -> Result<Self, Error> {
        row.sort_unstable_by_key(|&(v, _)| v);
        let mut end = 0;
        for i in 0..row.len() {
            let (v, c) = row[i];
            if end > 0 && row[end - 1].0 == v {
                row[end - 1].1 = row[end - 1].1.plus(c)?;
                if row[end - 1].1 == Number::ZERO {
                    end -= 1;
                }
            } else {
                row[end] = (v, c);
                end += 1;
            }
        }
        row.truncate(end);
        Ok(Self {
            row: row.into(),
            offset,
        })
    }

    fn is_difference(&self) -> bool {
        matches!(
            &*self.row,
            [] | [(_, Number::ONE | Number::MINUS_ONE)]
                | [(_, Number::ONE), (_, Number::MINUS_ONE)]
                | [(_, Number::MINUS_ONE), (_, Number::ONE)]
        )
    }

    /// Make the leading coefficient positive. Over the reals divide by
    /// its magnitude. Over the integers divide by the coefficient gcd
    /// and round the bound inwards. Thus x+x = 1 is inconsistent already
    /// at the two normalized bounds, without an integer split.
    fn atom(&self, strict: bool, real: bool) -> Result<Atom, Error> {
        let lead = self.row.first().map_or(Number::ONE, |&(_, c)| c);
        let lower = lead.num < 0;
        let divisor = if real || lead.den == 1 && lead.num.unsigned_abs() == 1 {
            lead
        } else {
            let g = self.row.iter().try_fold(0, |g, &(_, c)| {
                Ok::<_, Error>(gcd(g, c.num.checked_abs().ok_or_else(large)?))
            })?;
            Number::integer(if lower { -g } else { g })
        };
        let row = if divisor == Number::ONE {
            self.row.clone()
        } else {
            self.row
                .iter()
                .map(|&(v, c)| Ok((v, c.divide(divisor)?)))
                .collect::<Result<_, Error>>()?
        };
        let mut bound = self.offset.negate()?.divide(divisor)?;
        if !real {
            let exact = bound.den == 1;
            let adjust = if lower && (strict || !exact) {
                1
            } else if !lower && strict && exact {
                -1
            } else {
                0
            };
            bound = Number::integer(bound.floor().checked_add(adjust).ok_or_else(large)?);
        }
        Ok(Atom {
            row,
            bound,
            lower,
            strict: strict && real,
        })
    }
}

/// The first term of a theory with each form, and whether it is a real.
#[derive(Default)]
pub(super) struct Forms(HashMap<(Form, bool), u32>);

impl Forms {
    pub(super) fn first(&mut self, theory: &Theory, id: u32) -> u32 {
        let real = theory.real_term(id);
        let form = theory.terms[id as usize].clone();
        *self.0.entry((form, real)).or_insert(id)
    }

    pub(super) fn clear(&mut self) {
        self.0.clear();
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Atom {
    row: Row,
    bound: Number,
    lower: bool,
    strict: bool,
}

impl Atom {
    fn opposite(&self, real: bool) -> Result<Self, Error> {
        let bound = if real {
            self.bound
        } else {
            self.bound.plus(if self.lower {
                Number::MINUS_ONE
            } else {
                Number::ONE
            })?
        };
        Ok(Self {
            row: self.row.clone(),
            lower: !self.lower,
            strict: real && !self.strict,
            bound,
        })
    }

    fn holds(&self, values: &[Number]) -> Result<bool, Error> {
        let order = match evaluate(&self.row, values) {
            Ok(value) => value.cmp(&self.bound),
            Err(e) => number::integer_order(&self.row, values, self.bound).ok_or(e)?,
        };
        Ok(self.accepts(order))
    }

    fn accepts(&self, order: std::cmp::Ordering) -> bool {
        if order.is_eq() {
            !self.strict
        } else {
            order.is_gt() == self.lower
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Mark {
    variables: usize,
    terms: usize,
    atoms: usize,
    quotients: usize,
    choices: usize,
    floors: usize,
    applications: usize,
    arrays: arrays::Mark,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Choice {
    Guard(Expr),
    Minimum,
    Maximum,
}

impl Theory {
    /// Compare the guard with the actual difference of the arms. A
    /// common nonzero scale and a strict tie break leave the extremum
    /// unchanged. Both arms have the same value at the tie.
    fn extremum(
        &self,
        cx: &Context,
        condition: Expr,
        left: &Form,
        right: &Form,
    ) -> Option<(Choice, bool)> {
        use crate::expr::OpCode;
        if !self.real
            || !self.linear
            || self.mixed.is_some()
            || self.products.is_some()
            || self.functions.is_some()
            || left.row.len() + right.row.len() > 8
        {
            return None;
        }
        let node = cx.node(condition.index());
        let neg = node.op == OpCode::Not;
        let node = if neg { cx.node(node.a) } else { node };
        if node.op != OpCode::Sym {
            return None;
        }
        let atom = &self.atoms[*self.by_symbol.get(&SymbolId(node.a))?].0;
        let difference = Form::sum(&[left.clone(), right.clone()], true).ok()?;
        let cmp = difference.atom(false, true).ok()?;
        if cmp.bound != atom.bound || cmp.row != atom.row {
            return None;
        }
        let kind = if (atom.lower ^ neg) == cmp.lower {
            Choice::Minimum
        } else {
            Choice::Maximum
        };
        // Reversing the arms negates the leading coefficient. Use its
        // sign to put either ordering of the same pair in a common key.
        Some((kind, cmp.lower))
    }
}

#[derive(Default)]
pub(crate) struct Theory {
    variables: Vec<Option<String>>,
    terms: Vec<Form>,
    atoms: Vec<(Atom, Expr, SymbolId)>,
    by_symbol: IdMap<SymbolId, usize>,
    /// The assumptions of the last refutation, in core index order.
    conflict: Option<Vec<Expr>>,
    // The full atom lives in `atoms`. Index both polarities by one
    // keyed hash, checking equality in the original row on every hit.
    atom_hash: RandomState,
    by_atom: HashTable<(u64, usize)>,
    quotients: HashMap<(Form, i128), u32>,
    // Repeated macro expansions often contain the same arithmetic
    // conditional. One definition suffices. The sort is part of the key.
    choices: HashMap<(Choice, Form, Form, bool), u32>,
    /// Real normalization keeps strict bounds symbolic. In a mixed
    /// session only the designated variables require integral values.
    real: bool,
    mixed: Option<Box<mixed::Mixed>>,
    products: Option<Box<nonlinear::Products>>,
    linear: bool,
    functions: Option<functions::Functions>,
    arrays: Option<Box<arrays::Arrays>>,
    /// Nonempty only for a verified numeric witness, including position
    /// zero for the origin. Direct refutations leave both halves of the
    /// last model intact. Clear this before any Boolean-only search.
    values: Vec<Number>,
    /// Alternative to the rational vector, only for pure real products.
    exact: Option<Box<ExactModel>>,
}

impl Theory {
    pub(crate) fn new(logic: &str) -> Self {
        let mixed = matches!(logic, "QF_LIRA" | "QF_UFLIRA");
        let functions = logic.starts_with("QF_UF") || logic == "QF_AUFLIA";
        let arrays = matches!(logic, "QF_ALIA" | "QF_AUFLIA");
        Self {
            real: mixed
                || matches!(
                    logic,
                    "QF_RDL" | "QF_LRA" | "QF_UFLRA" | "QF_NRA" | "QF_UFNRA"
                ),
            linear: !matches!(logic, "QF_IDL" | "QF_UFIDL" | "QF_RDL"),
            functions: functions.then(Default::default),
            arrays: arrays.then(Default::default),
            mixed: mixed.then(Default::default),
            products: matches!(logic, "QF_NIA" | "QF_UFNIA" | "QF_NRA" | "QF_UFNRA")
                .then(Default::default),
            ..Self::default()
        }
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark {
            variables: self.variables.len(),
            terms: self.terms.len(),
            atoms: self.atoms.len(),
            quotients: self.quotients.len(),
            choices: self.choices.len(),
            floors: self.mixed.as_deref().map_or(0, mixed::Mixed::floors),
            applications: self.applications(),
            arrays: self.arrays.as_ref().map(|a| a.mark()).unwrap_or_default(),
        }
    }

    pub(crate) fn forget(&mut self, mark: Mark) {
        if let Some(a) = &mut self.arrays {
            a.forget(mark.arrays);
        }
        if let Some(f) = &mut self.functions {
            f.forget(mark.applications);
        }
        if let Some(m) = &mut self.mixed {
            m.forget(mark);
        }
        if let Some(p) = &mut self.products {
            p.forget(mark.variables);
        }
        self.variables.truncate(mark.variables);
        self.terms.truncate(mark.terms);
        if self.choices.len() > mark.choices {
            self.choices.retain(|_, id| (*id as usize) < mark.terms);
        }
        if self.quotients.len() > mark.quotients {
            self.quotients.retain(|_, id| (*id as usize) < mark.terms);
        }
        for (i, (atom, _, id)) in self.atoms.drain(mark.atoms..).enumerate() {
            self.by_symbol.remove(&id);
            let hash = if atom.lower {
                self.atom_hash
                    .hash_one(atom.opposite(self.real).expect("interned opposite"))
            } else {
                self.atom_hash.hash_one(&atom)
            };
            self.by_atom
                .find_entry(hash, |&(_, j)| j == i + mark.atoms)
                .expect("interned atom")
                .remove();
        }
        // Rollback of a failed command preserves the preceding model.
        self.values.truncate(mark.variables + 1);
        if let Some(m) = &mut self.exact {
            m.truncate(mark.variables);
        }
    }

    /// Only the final comparison rows survive a plain assertion.
    /// Keep terms that may have escaped into a quotient, a floor,
    /// a ground function application or an array. Returns whether any were dropped.
    pub(super) fn finish_assertion(&mut self, mark: Mark) -> bool {
        let done = self.functions.is_none()
            && self.arrays.is_none()
            && self.mixed.is_none()
            && self.choices.len() == mark.choices
            && self.quotients.len() == mark.quotients
            && self.terms.len() > mark.terms;
        if done {
            self.terms.truncate(mark.terms);
        }
        done
    }

    fn save(&mut self, f: Form, real: bool) -> Result<Val, Error> {
        let id = u32::try_from(self.terms.len())
            .map_err(|_| Error::Unsupported("too many arithmetic terms".into()))?;
        if let Some(m) = &mut self.mixed {
            m.real_terms.push(real);
        }
        self.terms.push(f);
        Ok(Val::Arithmetic(id))
    }

    pub(super) fn literal(&mut self, text: &str) -> Result<Val, Error> {
        let real = self.real && (self.mixed.is_none() || text.contains('.'));
        self.save(Form::constant(Number::parse(text, real)?), real)
    }

    pub(super) fn variable(&mut self, name: &str, sort: Sort) -> Result<Val, Error> {
        self.fresh(Some(name.to_string()), self.real && sort != Sort::Int)
    }

    fn fresh(&mut self, name: Option<String>, real: bool) -> Result<Val, Error> {
        let v = u32::try_from(self.variables.len() + 1)
            .map_err(|_| Error::Unsupported("too many arithmetic variables".into()))?;
        let term = self.save(
            Form {
                row: Rc::from([(v, Number::ONE)]),
                offset: Number::ZERO,
            },
            real,
        )?;
        if let Some(m) = &mut self.mixed {
            m.integers.push(!real);
        }
        self.variables.push(name);
        Ok(term)
    }

    pub(crate) fn model(&self) -> impl Iterator<Item = (&str, &'static str, String)> {
        self.variables.iter().enumerate().filter_map(|(i, name)| {
            let name = name.as_deref()?;
            if let Some(m) = &self.exact {
                let x = m.at(i + 1).unwrap_or_default();
                return Some((name, "Real", m.text(x)));
            }
            let value = self.values.get(i + 1).copied().unwrap_or_default();
            let real = self.mixed.as_ref().map_or(self.real, |m| !m.integers[i]);
            Some((name, if real { "Real" } else { "Int" }, value.text(real)))
        })
    }

    pub(crate) fn value(&self, id: u32) -> Result<String, Error> {
        let f = &self.terms[id as usize];
        if let Some(m) = &self.exact {
            return m.read(self, f);
        }
        Ok(evaluate(&f.row, &self.model_values(&f.row)?)?
            .plus(f.offset)?
            .text(self.real_term(id)))
    }

    /// Interpret comparisons introduced in get-value, including terms
    /// which the search never saw, at the same assignment.
    pub(crate) fn instantiate(&self, cx: &mut Context, roots: &[Expr]) -> Result<Vec<Expr>, Error> {
        let mut replacements = Vec::new();
        for sym in cx.symbols_in(roots)? {
            if let Some(&i) = self.by_symbol.get(&sym) {
                let (atom, v, _) = &self.atoms[i];
                replacements.push((*v, cx.bool(self.model_atom(atom)?)?));
            }
        }
        cx.substitute(roots, &replacements)
    }
}
/// A single check-sat may refine a candidate several times. All
/// arithmetic searches and function interpretations share its limits.
pub(in crate::smtlib) struct Work<'a> {
    conflicts: u64,
    propagations: u64,
    limit: u64,
    /// That of the check itself, of which this may be a shorter try.
    whole: u64,
    /// The check has no limit of its own, though this try of it may.
    pub(in crate::smtlib) unlimited: bool,
    deadline: Option<Deadline<'a>>,
    // Private to one check. Its assumptions stay fixed and the only
    // change to the context is the addition of proved theory lemmas.
    incremental: bool,
    spread_indices: bool,
    // These optional lemmas are private to the current refinement loop.
    paired_reads: bool,
    cycle_threshold: usize,
    circuit: Option<Box<boolean::Saved>>,
}

impl<'a> Work<'a> {
    pub(in crate::smtlib) fn new(limit: u64, deadline: Option<Deadline<'a>>) -> Self {
        Self {
            conflicts: 0,
            propagations: 0,
            limit,
            whole: limit,
            unlimited: limit == u64::MAX,
            deadline,
            incremental: false,
            spread_indices: false,
            paired_reads: false,
            cycle_threshold: 0,
            circuit: None,
        }
    }

    /// A try that gives up after so much work.
    pub(in crate::smtlib) fn at_most(mut self, limit: u64) -> Self {
        self.limit = self.limit.min(limit);
        self
    }

    pub(in crate::smtlib) fn refine(&mut self, t: &Theory) {
        // A nonlinear relaxation can replace its entire private context.
        // Boolean clauses from it cannot be reused in another iteration.
        self.incremental = !t.real && t.products.is_none();
        self.spread_indices = self.incremental && t.has_arrays();
    }

    pub(in crate::smtlib) fn expired(&self) -> bool {
        self.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at)
    }

    /// What a stage can plan its share of. A try is to do the same as the check would, up to
    /// where it gives up.
    fn room(&self) -> u64 {
        self.whole.saturating_sub(self.propagations)
    }

    fn budget(&self) -> Unknown {
        Unknown::Budget {
            conflicts: self.conflicts,
            propagations: self.propagations,
        }
    }

    fn step(&mut self) -> Result<(), Unknown> {
        self.charge(1)
    }

    /// Charge a bounded block of work, checking the same deadline even
    /// if a block would skip over one of the periodic clock readings.
    fn charge(&mut self, amount: usize) -> Result<(), Unknown> {
        let amount = amount as u64;
        if amount > self.limit.saturating_sub(self.propagations) {
            return Err(self.budget());
        }
        if (self.propagations.is_multiple_of(1024) || amount > 1024 - self.propagations % 1024)
            && self.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at)
        {
            return Err(Unknown::Deadline);
        }
        self.propagations += amount;
        Ok(())
    }
}

impl<'s> State<'_, 's> {
    fn arithmetic_atom(&mut self, f: &Form, strict: bool) -> Result<Expr, Error> {
        let theory = self.env.arithmetic.as_ref().expect("arithmetic");
        if !theory.linear && !f.is_difference() {
            return Err(Error::Unsupported(
                "expression outside difference logic".into(),
            ));
        }
        let atom = if let Some(a) = theory
            .mixed
            .as_ref()
            .and_then(|m| m.integer_bound(f, strict))
        {
            a
        } else {
            f.atom(strict, theory.real)?
        };
        if atom.row.is_empty() {
            return self.cx.bool(atom.holds(&[])?);
        }
        if !theory.linear {
            atom.validate_difference(theory.real)?;
        }
        let opposite = atom.opposite(theory.real)?;
        let hash = theory
            .atom_hash
            .hash_one(if atom.lower { &opposite } else { &atom });
        if let Some(&(_, i)) = theory.by_atom.find(hash, |&(_, i)| {
            let old = &theory.atoms[i].0;
            *old == atom || *old == opposite
        }) {
            let (ref old, v, _) = theory.atoms[i];
            return if old.lower == atom.lower {
                Ok(v)
            } else {
                self.cx.not(v)
            };
        }
        let v = self.private_symbol(Width::W1)?;
        let theory = self.env.arithmetic.as_mut().expect("arithmetic");
        theory
            .by_atom
            .insert_unique(hash, (hash, theory.atoms.len()), |&(h, _)| h);
        let id = self.cx.symbol_id(v)?.expect("comparison");
        theory.by_symbol.insert(id, theory.atoms.len());
        theory.atoms.push((atom, v, id));
        Ok(v)
    }

    /// One fresh variable with a guarded definition avoids distributing
    /// a sum or a comparison over all combinations of nested branches.
    fn numeric_ite(&mut self, sx: &Sx<'s>, id: u32, args: &[(u32, Val)]) -> Result<Val, Error> {
        let &[
            (at, Val::Bool(c)),
            (_, t @ Val::Arithmetic(_)),
            (_, f @ Val::Arithmetic(_)),
        ] = args
        else {
            return Err(sx.err(id, "expected a Boolean condition and two numeric terms"));
        };
        let theory = self.env.arithmetic.as_mut().expect("arithmetic");
        let real = theory.is_real(t) || theory.is_real(f);
        let (t, f) = if real {
            (theory.promote(t)?, theory.promote(f)?)
        } else {
            (t, f)
        };
        if t == f {
            return Ok(t);
        }
        if let Some(b) = self.cx.as_const(c)? {
            return Ok(if b.is_zero() { f } else { t });
        }
        if let Some(model) = self.model {
            let theory = self.env.arithmetic.as_ref().expect("arithmetic");
            let guard = theory.instantiate(self.cx, &[c])?[0];
            let value = model
                .value(self.cx, guard)?
                .ok_or_else(|| sx.err(at, "no model"))?;
            return Ok(if value.is_zero() { f } else { t });
        }
        let (Val::Arithmetic(left), Val::Arithmetic(right)) = (t, f) else {
            unreachable!()
        };
        let mut key = (
            Choice::Guard(c),
            theory.terms[left as usize].clone(),
            theory.terms[right as usize].clone(),
            real,
        );
        if key.1 == key.2 {
            return Ok(t);
        }
        if let Some((kind, swap)) = theory.extremum(self.cx, c, &key.1, &key.2) {
            key.0 = kind;
            if swap {
                std::mem::swap(&mut key.1, &mut key.2);
            }
        }
        if let Some(&v) = theory.choices.get(&key) {
            return Ok(Val::Arithmetic(v));
        }
        let v = theory.fresh(None, real)?;
        let mut equality = |arm| {
            let Val::Bool(e) = self.apply_arithmetic(sx, id, "=", &[(id, v), (id, arm)])? else {
                unreachable!()
            };
            Ok::<_, Error>(e)
        };
        let (a, b) = (equality(t)?, equality(f)?);
        self.env.out.assertions.push(self.cx.select(c, a, b)?);
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        let Val::Arithmetic(result) = v else {
            unreachable!()
        };
        if let Some(p) = &mut t.products {
            p.guarded(c, &key.2, &t.terms[result as usize]);
        }
        t.choices.insert(key, result);
        Ok(v)
    }

    pub(super) fn linear_divisible(&mut self, term: u32, d: u32) -> Result<Val, Error> {
        let theory = self.env.arithmetic.as_ref().expect("arithmetic");
        if !theory.linear || theory.real_term(term) || d == 0 {
            return Err(Error::Unsupported(
                "divisible requires a positive index in linear integer logic".into(),
            ));
        }
        let f = theory.terms[term as usize].clone();
        let r = self.divide_integer(&f, &Form::constant(Number::integer(i128::from(d))), true)?;
        // Remainders are always nonnegative.
        Ok(Val::Bool(self.arithmetic_atom(&r, false)?))
    }

    pub(super) fn apply_arithmetic(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let theory = self.env.arithmetic.as_ref().expect("arithmetic");
        if theory.mixed.is_some() && matches!(op, "to_real" | "to_int" | "is_int") {
            return self.convert_number(sx, id, op, args);
        }
        let linear = theory.linear;
        let real = theory.real
            && (theory.mixed.is_none()
                || op == "/"
                || args.iter().any(|&(_, v)| theory.is_real(v)));
        if (linear || theory.functions.is_some()) && op == "ite" {
            return self.numeric_ite(sx, id, args);
        }
        let terms = args
            .iter()
            .map(|&(i, v)| match v {
                Val::Arithmetic(j) => Ok(theory.terms[j as usize].clone()),
                _ => Err(sx.err(i, "expected a numeric term")),
            })
            .collect::<Result<Vec<_>, _>>()?;
        if self.model.is_some() && theory.exact.is_some() {
            return self.model_arithmetic(sx, id, op, &terms);
        }
        let f = match op {
            "abs" if linear && !real && terms.len() == 1 => {
                let c = self.arithmetic_atom(&terms[0], false)?;
                let negative = self
                    .env
                    .arithmetic
                    .as_mut()
                    .expect("arithmetic")
                    .save(terms[0].scaled(Number::MINUS_ONE)?, false)?;
                return self.numeric_ite(sx, id, &[(id, Val::Bool(c)), (id, negative), args[0]]);
            }
            "-" if terms.len() == 1 => terms[0].scaled(Number::MINUS_ONE)?,
            _ if terms.len() < 2 => return Err(sx.err(id, "expected at least two operands")),
            "+" | "-" => Form::sum(&terms, op == "-")?,
            "div" | "mod" if linear && !real && (op == "div" || terms.len() == 2) => {
                let mut result = terms[0].clone();
                for divisor in &terms[1..] {
                    result = self.divide_integer(&result, divisor, op == "mod")?;
                }
                result
            }
            "/" if real && theory.products.is_some() => {
                let mut result = terms[0].clone();
                for divisor in &terms[1..] {
                    result = self.divide_real(&result, divisor)?;
                }
                result
            }
            "/" if real
                && terms[1..].iter().all(|d| d.row.is_empty())
                && (linear || terms[0].row.is_empty()) =>
            {
                terms[1..].iter().try_fold(terms[0].clone(), |f, d| {
                    f.scaled(Number::ONE.divide(d.offset)?)
                })?
            }
            "*" if theory.products.is_some() => {
                let read = self.model.is_some();
                self.env
                    .arithmetic
                    .as_mut()
                    .expect("arithmetic")
                    .multiply(&terms, read)?
            }
            "*" if linear => {
                let mut factor = Number::ONE;
                let mut arg = None;
                for t in &terms {
                    if t.row.is_empty() {
                        factor = factor.times(t.offset)?;
                    } else if arg.replace(t).is_some() {
                        return Err(Error::Unsupported("nonlinear product".into()));
                    }
                }
                if let Some(x) = arg {
                    x.scaled(factor)?
                } else {
                    Form::constant(factor)
                }
            }
            "<" | "<=" | ">" | ">=" | "=" | "distinct" => {
                return self.comparisons(terms.len(), op == "distinct", |this, i, j| {
                    let (i, j) = if matches!(op, ">" | ">=") {
                        (j, i)
                    } else {
                        (i, j)
                    };
                    let d = Form::sum(&[terms[i].clone(), terms[j].clone()], true)?;
                    let first = this.arithmetic_atom(&d, matches!(op, "<" | ">"))?;
                    if !matches!(op, "=" | "distinct") {
                        return Ok(first);
                    }
                    let second = this.arithmetic_atom(&d.scaled(Number::MINUS_ONE)?, false)?;
                    let equal = this.cx.bin(BinOp::And, first, second)?;
                    if op == "=" {
                        Ok(equal)
                    } else {
                        this.cx.not(equal)
                    }
                });
            }
            _ => return Err(Error::Unsupported(format!("the arithmetic operator {op}"))),
        };
        if !linear && !f.is_difference() {
            return Err(Error::Unsupported(
                "expression outside difference logic".into(),
            ));
        }
        self.env
            .arithmetic
            .as_mut()
            .expect("arithmetic")
            .save(f, real)
    }
}

impl Theory {
    pub(in crate::smtlib) fn check(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        assumptions: &[Expr],
        work: &mut Work<'_>,
    ) -> Result<Status, Error> {
        if work.expired() {
            return Ok(solver.arithmetic_unknown(Unknown::Deadline));
        }
        if let Some(a) = &mut self.arrays {
            a.clear_candidate();
        }
        // Assertions, pop and reset invalidate the solver's last outcome.
        // Reusing a refutation also requires identical ordered assumptions.
        if solver.status() == Some(&Status::Unsat) && self.conflict.as_deref() == Some(assumptions)
        {
            return Ok(Status::Unsat);
        }
        self.conflict = None;
        if (!self.values.is_empty() || (self.exact.is_some() && self.applications() == 0))
            && (self.products.as_ref().is_none_or(|p| p.is_empty())
                || (work.unlimited && work.deadline.is_none()))
            && match solver.replay_arithmetic(cx, assumptions, |id| {
                self.by_symbol
                    .get(&id)
                    .map(|&i| self.model_atom(&self.atoms[i].0))
                    .transpose()
            }) {
                // A failed probe of the previous witness says nothing
                // about whether this query has a representable solution.
                Err(Error::Unsupported(_)) => false,
                other => other?,
            }
        {
            return Ok(if work.expired() {
                solver.arithmetic_unknown(Unknown::Deadline)
            } else {
                Status::Sat
            });
        }
        self.exact = None;
        if let Some(p) = &mut self.products {
            p.ready = 0;
        }
        let status = match self.search(cx, solver, assumptions, work) {
            Err(Error::Unsupported(msg)) => solver.arithmetic_unknown(Unknown::Unsupported(msg)),
            other => other?,
        };
        if status == Status::Unsat {
            self.conflict = Some(assumptions.to_vec());
        }
        Ok(status)
    }

    fn search(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        assumptions: &[Expr],
        work: &mut Work<'_>,
    ) -> Result<Status, Error> {
        let deadline = work.deadline;
        let mut ps = solver.assertions().to_vec();
        ps.extend_from_slice(assumptions);
        let cfg = solver.config().prove;
        if let Some(p) = &self.products
            && !p.is_empty()
            && let Some(status) = self.solve_products(cx, solver, &ps, work)?
        {
            return Ok(status);
        }
        if self.has_arrays()
            && let Some(status) = self.try_partition(cx, solver, &ps, work)?
        {
            return Ok(status);
        }
        if self.mixed.is_none()
            && let Some(status) = self.try_finite(cx, solver, &ps, work)?
        {
            return Ok(status);
        }
        let symbols: IdSet<_> = cx.symbols_in(&ps)?.into_iter().collect();
        let mut active = Vec::new();
        for (atom, var, id) in &self.atoms {
            if symbols.contains(id) {
                active.push((atom, *var));
            }
        }
        if active.is_empty() {
            self.values.clear();
            return solver.check_within(cx, assumptions, deadline);
        }
        let domain = if let Some(m) = &self.mixed {
            m.domain(&active)
        } else if self.real {
            linear::Domain::Real
        } else {
            linear::Domain::Integer
        };
        if !matches!(domain, linear::Domain::Mixed(_)) {
            match idl::edges(
                &active,
                matches!(domain, linear::Domain::Real),
                self.variables.len(),
            ) {
                Ok((scale, edges)) => {
                    return self.check_differences(
                        cx,
                        solver,
                        &ps,
                        assumptions,
                        &edges,
                        scale,
                        work,
                    );
                }
                Err(e) if !self.linear => return Err(e),
                Err(_) => {}
            }
        }
        let answer = linear::solve(
            cx,
            &ps,
            &active,
            self.variables.len() + 1,
            domain,
            linear::Input::Assertions(
                (self.functions.is_none()
                    && self.products.is_none()
                    && self.arrays.is_none()
                    && self.mixed.is_none())
                .then_some(self.variables.as_slice()),
            ),
            work,
            cfg.max_nodes,
            cfg.max_conflicts,
        );
        let status = match answer {
            _ if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) => {
                Status::Unknown(Unknown::Deadline)
            }
            Err(why) => Status::Unknown(why),
            Ok(result) => {
                let mut witness = None;
                let decision = if let Some((values, mut assignment)) = result {
                    if let Some(m) = &self.mixed
                        && !m.integral(&values)
                    {
                        return Ok(solver.arithmetic_unknown(Unknown::Unsupported(
                            "nonintegral mixed model".into(),
                        )));
                    }
                    assignment.reserve(active.len());
                    for (atom, symbol) in active {
                        let key = cx
                            .symbol_key(cx.symbol_id(symbol)?.expect("atom"))
                            .expect("active atom");
                        assignment
                            .push((key.clone(), crate::BitVec::from_bool(atom.holds(&values)?)));
                    }
                    witness = Some(values);
                    Ok(assignment)
                } else {
                    Err((0..ps.len()).collect())
                };
                if let Some(status) =
                    solver.arithmetic_decision(cx, &ps, decision, DecidedBy::Linear)?
                {
                    if let Some(values) = witness {
                        self.values = values;
                    }
                    return Ok(status);
                }
                Status::Unknown(Unknown::Unsupported("invalid linear model".into()))
            }
        };
        solver.arithmetic_answer(&status, DecidedBy::Linear);
        Ok(status)
    }
}
