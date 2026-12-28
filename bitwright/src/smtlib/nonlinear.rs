//! Keep the arguments of products as affine forms and give each
//! product a column. Definitions are acyclic in creation order. Real
//! products use linear refinement. Integer products can also lower
//! the live definitions into a private word context.
//! Widths are exact within each interval. Exhausting a trial interval
//! cannot refute an open domain.

use super::equations::{Literal, Problem};
use super::{
    Atom, BinOp, Context, DecidedBy, Error, ExactModel, Expr, Form, HashMap, IdSet, Number, Rc,
    Solver, Status, Theory, Unknown, Width, Work, evaluate, large,
};
use crate::{BitVec, CmpOpExt, SymbolKey};
use std::borrow::Cow;
#[path = "nonlinear/bounds.rs"]
mod bounds;
use bounds::Span;
#[path = "nonlinear/grid.rs"]
mod grid;
#[path = "nonlinear/plan.rs"]
mod plan;
#[path = "nonlinear/probe.rs"]
mod probe;
#[path = "nonlinear/relax.rs"]
mod relax;
#[path = "nonlinear/residue.rs"]
mod residue;
use plan::{Definition, Plan};

type Factors = (Form, Form);

/// q and r are consecutive fresh integer columns. The definitions
/// live as long as their side conditions, including across nested scopes.
struct Division {
    n: Form,
    d: Form,
    q: usize,
    r: usize,
}

#[derive(Default)]
pub(super) struct Products {
    residues: residue::Residues,
    divisions: Vec<Division>,
    // Sticky. Losing this optimization on pop is safe. Re-enabling
    // it must never constrain a visible div-by-zero application.
    pub(super) quotient_observed: bool,
    pairs: HashMap<Rc<Factors>, u32>,
    rows: Vec<(u32, Rc<Factors>)>,
    /// Product columns through this index have been evaluated in
    /// the current model. A different candidate invalidates the prefix.
    pub(super) ready: usize,
}

impl Products {
    pub(super) fn freeze(
        &self,
        freeze: &mut impl FnMut(&[(u32, Number)]) -> Result<(), Unknown>,
    ) -> Result<(), Unknown> {
        for (i, pair) in &self.rows {
            freeze(&[(*i, Number::ONE)])?;
            freeze(&pair.0.row)?;
            freeze(&pair.1.row)?;
        }
        Ok(())
    }

    /// Forward evaluation in definition order makes repeated argument
    /// lookups linear in the total table size. An unrelated overflow
    /// only ends the fast path. Later rows can still be read on demand.
    pub(super) fn prepare(
        &mut self,
        values: &mut [Number],
        work: &mut Work<'_>,
    ) -> Result<(), Unknown> {
        let start = self
            .rows
            .partition_point(|(v, _)| *v as usize <= self.ready);
        for (i, key) in &self.rows[start..] {
            work.charge(1 + key.0.row.len() + key.1.row.len())?;
            let Ok(value) = product(key, values) else {
                break;
            };
            values[*i as usize] = value;
            self.ready = *i as usize;
        }
        Ok(())
    }

    pub(super) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub(super) fn forget(&mut self, n: usize) {
        self.ready = self.ready.min(n);
        self.residues.forget(n);
        while self.divisions.last().is_some_and(|x| x.r > n) {
            self.divisions.pop();
        }
        while self.rows.last().is_some_and(|(v, _)| *v as usize > n) {
            let (_, key) = self.rows.pop().expect("last");
            self.pairs.remove(&key);
        }
    }

    fn live(&self, n: usize, columns: impl Iterator<Item = u32>) -> Vec<bool> {
        let mut live = vec![false; n + 1];
        for v in columns {
            live[v as usize] = true;
        }
        for (v, key) in self.rows.iter().rev() {
            if live[*v as usize] {
                for f in [&key.0, &key.1] {
                    for &(i, _) in f.row.iter() {
                        live[i as usize] = true;
                    }
                }
            }
        }
        live
    }

    // A long get-value list can read many products. The validated
    // prefix needs no per-term recomputation in either kind of model.
    fn validated(&mut self, live: &[bool]) {
        self.ready = self
            .rows
            .iter()
            .take_while(|(i, _)| live[*i as usize])
            .last()
            .map_or(0, |(i, _)| *i as usize);
    }
}

fn product(key: &Factors, values: &[Number]) -> Result<Number, Error> {
    let term = |f: &Form| evaluate(&f.row, values)?.plus(f.offset);
    term(&key.0)?.times(term(&key.1)?)
}

impl Theory {
    /// A named term may contain products that were absent from the last
    /// check. Their columns were unconstrained in that model. Recompute
    /// precisely the reachable products, including nested definitions.
    /// Unrelated terms may overflow and must not prevent a value query.
    pub(super) fn model_values(&self, row: &[(u32, Number)]) -> Result<Cow<'_, [Number]>, Error> {
        if self.exact.is_some() {
            return Err(Error::Unsupported("a rational model is required".into()));
        }
        let Some(p) = &self.products else {
            return Ok(Cow::Borrowed(&self.values));
        };
        if !row.iter().any(|&(v, _)| {
            v as usize > p.ready && p.rows.binary_search_by_key(&v, |&(i, _)| i).is_ok()
        }) {
            return Ok(Cow::Borrowed(&self.values));
        }
        let live = p.live(self.variables.len(), row.iter().map(|&(i, _)| i));
        let mut values = self.values.clone();
        values.resize(live.len(), Number::ZERO);
        for (i, key) in &p.rows {
            if live[*i as usize] {
                values[*i as usize] = product(key, &values)?;
            }
        }
        Ok(Cow::Owned(values))
    }

    pub(super) fn exact_form<V: Copy + Default>(
        &self,
        stored: &[V],
        row: &[(u32, Number)],
        offset: Number,
        read: impl Fn(&[(u32, Number)], &[V], Number) -> Result<V, Error>,
        product: impl Fn(V, V) -> Result<V, Error>,
    ) -> Result<V, Error> {
        let p = self.products.as_ref().expect("real products");
        if !row.iter().any(|&(v, _)| {
            v as usize >= stored.len()
                || (v as usize > p.ready && p.rows.binary_search_by_key(&v, |&(i, _)| i).is_ok())
        }) {
            return read(row, stored, offset);
        }
        let live = p.live(self.variables.len(), row.iter().map(|&(i, _)| i));
        let mut values = stored.to_vec();
        values.resize(live.len(), V::default());
        for (i, key) in &p.rows {
            if live[*i as usize] {
                let term = |x: &Form| read(&x.row, &values, x.offset);
                values[*i as usize] = product(term(&key.0)?, term(&key.1)?)?;
            }
        }
        read(row, &values, offset)
    }

    pub(super) fn multiply(&mut self, terms: &[Form], read: bool) -> Result<Form, Error> {
        let mut scalar = Number::ONE;
        let mut vars = terms.iter().filter(|x| !x.row.is_empty());
        for x in terms.iter().filter(|x| x.row.is_empty()) {
            scalar = scalar.times(x.offset)?;
        }
        if read {
            for x in vars {
                scalar =
                    scalar.times(evaluate(&x.row, &self.model_values(&x.row)?)?.plus(x.offset)?)?;
            }
            return Ok(Form::constant(scalar));
        }
        let Some(first) = vars.next() else {
            return Ok(Form::constant(scalar));
        };
        if scalar == Number::ZERO {
            return Ok(Form::default());
        }
        let mut acc = first.clone();
        for next in vars {
            let mut key = (acc, next.clone());
            let map = &self.products.as_ref().expect("products").pairs;
            let found = map.get(&key).or_else(|| {
                std::mem::swap(&mut key.0, &mut key.1);
                map.get(&key)
            });
            let column = if let Some(&v) = found {
                v
            } else {
                self.fresh(None, self.real)?;
                let v = self.variables.len() as u32;
                let pairs = self.products.as_mut().expect("products");
                let key = Rc::new(key);
                pairs.pairs.insert(key.clone(), v);
                pairs.rows.push((v, key));
                v
            };
            acc = Form {
                row: Rc::from([(column, Number::ONE)]),
                offset: Number::ZERO,
            };
        }
        acc.scaled(scalar)
    }
}

impl Span {
    fn width(self) -> Width {
        let bits = |n: i128| {
            129 - if n < 0 {
                n.leading_ones()
            } else {
                n.leading_zeros()
            }
        };
        Width::new(bits(self.lo).max(bits(self.hi)) as u16).expect("signed width")
    }
}

#[derive(Clone, Copy)]
struct Word {
    expr: Expr,
    span: Span,
}

impl Word {
    fn at(self, cx: &mut Context, width: Width) -> Result<Expr, Error> {
        let w = cx.width(self.expr)?;
        if w == width {
            Ok(self.expr)
        } else if w.bits() < width.bits() {
            cx.sext(self.expr, width)
        } else {
            cx.trunc(self.expr, width)
        }
    }

    fn times(self, cx: &mut Context, b: Self) -> Result<Self, Error> {
        let span = self.span.times(b.span).ok_or_else(large)?;
        let w = span.width();
        let a = self.at(cx, w)?;
        let b = b.at(cx, w)?;
        Ok(Self {
            expr: cx.bin(BinOp::Mul, a, b)?,
            span,
        })
    }
}

struct Encoding {
    cx: Context,
    vars: Vec<Option<Word>>,
    inputs: Vec<(SymbolKey, usize, i128)>,
    tests: Vec<Expr>,
}

impl Encoding {
    /// Represent a variable by its offset from the lower endpoint.
    /// Use the full signed width for the sum, even when the offset is narrow.
    fn variable(&mut self, v: usize, span: Span) -> Result<(), Error> {
        let width = span.width();
        let mut expr = self.cx.constant_i128(width, span.lo)?;
        let max = span.lo.abs_diff(span.hi);
        if max != 0 {
            let bits = Width::new((128 - max.leading_zeros()) as u16)?;
            let shift = self.cx.fresh_symbol(bits)?;
            let id = self.cx.symbol_id(shift)?.expect("fresh variable");
            self.inputs.push((
                self.cx.symbol_key(id).expect("input key").clone(),
                v,
                span.lo,
            ));
            if !max.wrapping_add(1).is_power_of_two() && max != u128::MAX {
                let bound = self.cx.constant_u128(bits, max)?;
                self.tests.push(self.cx.cmp(CmpOpExt::Ule, shift, bound)?);
            }
            let delta = if bits == width {
                shift
            } else {
                self.cx.zext(shift, width)?
            };
            expr = self.cx.bin(BinOp::Add, expr, delta)?;
        }
        self.vars[v] = Some(Word { expr, span });
        Ok(())
    }

    fn form(&mut self, row: &[(u32, Number)], offset: Number) -> Result<Word, Error> {
        let mut span = Span::point(offset.num);
        let mut width = span.width();
        for &(i, c) in row {
            let x = self.vars[i as usize].expect("live column");
            let coeff = Span::point(c.num);
            let term = coeff.times(x.span).ok_or_else(large)?;
            span = span.plus(term).ok_or_else(large)?;
            width = width.max(coeff.width()).max(span.width());
        }
        let mut expr = self.cx.constant_i128(width, offset.num)?;
        for &(i, c) in row {
            let word = self.vars[i as usize].expect("live column");
            let mut x = word.at(&mut self.cx, width)?;
            if c != Number::ONE {
                let coefficient = self.cx.constant_i128(width, c.num)?;
                x = self.cx.bin(BinOp::Mul, x, coefficient)?;
            }
            expr = self.cx.bin(BinOp::Add, expr, x)?;
        }
        Ok(Word { expr, span })
    }

    fn compare(&mut self, a: &Atom) -> Result<Expr, Error> {
        let sum = self.form(&a.row, Number::ZERO)?;
        let w = sum.span.width().max(Span::point(a.bound.num).width());
        let lhs = sum.at(&mut self.cx, w)?;
        let rhs = self.cx.constant_i128(w, a.bound.num)?;
        self.cx.cmp(
            if a.lower {
                CmpOpExt::Sge
            } else {
                CmpOpExt::Sle
            },
            lhs,
            rhs,
        )
    }

    fn product(&mut self, v: usize, f: &Factors) -> Result<(), Error> {
        let x = self.form(&f.0.row, f.0.offset)?;
        let y = if f.0 == f.1 {
            x
        } else {
            self.form(&f.1.row, f.1.offset)?
        };
        self.vars[v] = Some(x.times(&mut self.cx, y)?);
        Ok(())
    }

    fn values(&self, model: &[(SymbolKey, BitVec)], plan: &Plan) -> Result<Vec<Number>, Error> {
        let assignment: HashMap<_, _> = model.iter().map(|(k, v)| (k, v)).collect();
        let mut values: Vec<_> = self
            .vars
            .iter()
            .map(|w| Number::integer(w.map_or(0, |x| x.span.lo)))
            .collect();
        for (k, v, lo) in &self.inputs {
            if let Some(x) = assignment.get(k) {
                values[*v] = Number::integer(
                    lo.checked_add_unsigned(x.to_u128().ok_or_else(large)?)
                        .ok_or_else(large)?,
                );
            }
        }
        for (i, def) in plan {
            let term = |f: &Form| evaluate(&f.row, &values)?.plus(f.offset);
            values[*i] = match def {
                Definition::Input => continue,
                Definition::Sum(f) => term(f)?,
                Definition::Product(key) => term(&key.0)?.times(term(&key.1)?)?,
            };
        }
        Ok(values)
    }
}

type Assignment = Vec<(SymbolKey, BitVec)>;

#[derive(Clone, Copy)]
enum Search {
    Integer,
    RationalSample,
}

enum Trial {
    Infeasible,
    Point(Vec<Number>, Assignment),
    Limit(Unknown),
}

struct Query<'a> {
    roots: &'a [Expr],
    divisions: &'a [Division],
    active: Vec<(&'a Atom, Expr)>,
    symbols: Vec<(SymbolKey, Width)>,
    bounds: Vec<bounds::Bounds>,
    plan: Plan,
}

impl Query<'_> {
    /// Evaluate the unscaled definitions exactly before mapping
    /// the comparison keys back into the original Boolean problem.
    fn validate(
        &self,
        cx: &Context,
        values: &[Number],
        assignment: &mut Assignment,
    ) -> Result<bool, Error> {
        let term = |f: &Form| evaluate(&f.row, values)?.plus(f.offset);
        for (i, d) in &self.plan {
            let expected = match d {
                Definition::Input => continue,
                Definition::Sum(f) => term(f)?,
                Definition::Product(pair) => term(&pair.0)?.times(term(&pair.1)?)?,
            };
            if expected != values[*i] {
                return Ok(false);
            }
        }
        for &(a, e) in &self.active {
            let k = cx
                .symbol_key(cx.symbol_id(e)?.expect("comparison"))
                .expect("key");
            assignment.push((k.clone(), BitVec::from_bool(a.holds(values)?)));
        }
        Ok(true)
    }

    fn words(
        &self,
        mode: Search,
        cx: &Context,
        bits: u32,
        mut cfg: crate::solve::Config,
        work: &mut Work<'_>,
    ) -> Result<Trial, Error> {
        let mut enc = Encoding {
            cx: Context::new(),
            vars: vec![None; self.bounds.len()],
            inputs: Vec::new(),
            tests: Vec::new(),
        };
        let mut keep = HashMap::new();
        // Allocate all original non-arithmetic keys before creating any
        // new ones. Only these keys return to the session's Boolean model.
        for (k, w) in &self.symbols {
            enc.cx.symbol(k.clone(), *w)?;
            keep.insert(k.clone(), BitVec::zero(*w));
        }
        let cap = cfg.prove.max_nodes;
        for (i, def) in &self.plan {
            let effort = match def {
                Definition::Input => 1,
                Definition::Sum(f) => 1 + f.row.len(),
                Definition::Product(pair) => 1 + pair.0.row.len() + pair.1.row.len(),
            };
            if let Err(why) = work.charge(effort) {
                return Ok(Trial::Limit(why));
            }
            match def {
                Definition::Input => enc.variable(*i, self.bounds[*i].trial(bits))?,
                Definition::Sum(f) => enc.vars[*i] = Some(enc.form(&f.row, f.offset)?),
                Definition::Product(pair) => enc.product(*i, pair)?,
            }
            if enc.cx.len() > cap {
                return Ok(Trial::Limit(Unknown::TooLarge {
                    nodes: enc.cx.len(),
                }));
            }
        }
        let mut map = Vec::with_capacity(self.active.len());
        for &(a, sym) in &self.active {
            if let Err(why) = work.charge(a.row.len() + 1) {
                return Ok(Trial::Limit(why));
            }
            map.push((sym.index(), enc.compare(a)?.index()));
            if enc.cx.len() > cap {
                return Ok(Trial::Limit(Unknown::TooLarge {
                    nodes: enc.cx.len(),
                }));
            }
        }
        enc.tests
            .extend(enc.cx.import_mapped(cx, self.roots, &map)?);
        if enc.cx.len() > cap {
            return Ok(Trial::Limit(Unknown::TooLarge {
                nodes: enc.cx.len(),
            }));
        }
        if work.expired() {
            return Ok(Trial::Limit(Unknown::Deadline));
        }
        cfg.prove.max_propagations = cfg
            .prove
            .max_propagations
            .min(work.limit.saturating_sub(work.propagations));
        let point = |enc: &Encoding, model: &[(SymbolKey, BitVec)]| {
            let values = enc.values(model, &self.plan)?;
            for (k, v) in model {
                if let Some(x) = keep.get_mut(k) {
                    *x = *v;
                }
            }
            Ok(Trial::Point(values, keep.into_iter().collect()))
        };
        if let Search::RationalSample = mode {
            // The grid only supplies points. Skip core extraction and
            // word-level proof passes on its very small numerators.
            use crate::prove::{Incremental, IncrementalAnswer, Limits};
            let mut probe = Incremental::new(cfg.prove.max_nodes);
            let limits = Limits {
                conflicts: cfg.prove.max_conflicts,
                propagations: cfg.prove.max_propagations,
            };
            let answer = probe.solve_until(&mut enc.cx, &enc.tests, limits, work.deadline)?;
            work.conflicts = work.conflicts.saturating_add(probe.conflicts());
            work.propagations = work.propagations.saturating_add(probe.propagations());
            return match answer {
                IncrementalAnswer::Sat(model) => point(&enc, &model),
                IncrementalAnswer::Unsat(_) => Ok(Trial::Infeasible),
                IncrementalAnswer::Unknown(why) => Ok(Trial::Limit(why)),
            };
        }
        let mut words = Solver::new(cfg);
        for &e in &enc.tests {
            words.assert(&enc.cx, e)?;
        }
        match words.check_within(&mut enc.cx, &[], work.deadline)? {
            Status::Unsat => Ok(Trial::Infeasible),
            Status::Unknown(why) => Ok(Trial::Limit(why)),
            Status::Sat => point(&enc, words.model().expect("SAT model")),
        }
    }

    fn nonnegative_inputs(&self) -> bool {
        self.plan
            .iter()
            .all(|&(i, ref d)| !matches!(d, Definition::Input) || self.bounds[i].nonnegative())
    }

    fn unbounded(&self) -> usize {
        self.plan
            .iter()
            .filter(|(i, d)| matches!(d, Definition::Input) && self.bounds[*i].span().is_none())
            .count()
    }

    fn search(
        &self,
        cx: &Context,
        mut cfg: crate::solve::Config,
        work: &mut Work<'_>,
    ) -> Result<Trial, Error> {
        let open = self.unbounded();
        if open == 0 {
            return self.words(Search::Integer, cx, 0, cfg, work);
        }
        let explore = cfg.prove.max_conflicts >= 1024 && work.unlimited;
        let mut widths: &[u32] = if !explore {
            &[5]
        } else if open <= 8 {
            &[2, 5, 9]
        } else {
            &[1, 2, 4]
        };
        if explore && self.plan.len() <= 512 {
            // Try a small box before paying for general integer cuts.
            // Reserve its conflict allowance even on an inconclusive trial.
            if let Some(quick) = cfg.quick
                && (!self.divisions.is_empty() || open >= 3 && self.nonnegative_inputs())
            {
                let mut small = cfg.clone();
                small.quick = None;
                small.prove = quick;
                small.prove.max_nodes = quick.max_nodes.min(cfg.prove.max_nodes);
                let conflicts = quick.max_conflicts.min(cfg.prove.max_conflicts / 8);
                small.prove.max_conflicts = conflicts;
                small.prove.max_propagations = quick.max_propagations.min(1_000_000);
                cfg.prove.max_conflicts -= conflicts;
                let bits = if self.divisions.is_empty() {
                    widths[0]
                } else {
                    3
                };
                match self.words(Search::Integer, cx, bits, small, work) {
                    Ok(t @ Trial::Point(..)) => return Ok(t),
                    Ok(Trial::Infeasible) => {
                        widths = &widths[widths.partition_point(|&w| w <= bits)..]
                    }
                    _ => {}
                }
            }
            if work.expired() {
                return Ok(Trial::Limit(Unknown::Deadline));
            }
            // The relaxation is optional. Restrict its propagation work
            // and pass the remaining conflict budget to the word search.
            let prior = work.conflicts;
            let before = (work.limit, work.whole);
            work.limit = work.propagations.saturating_add(15_000_000);
            work.whole = work.limit;
            let result = relax::attempt(cx, self, work, &cfg.prove);
            (work.limit, work.whole) = before;
            if let Some(t) = result {
                return Ok(t);
            }
            cfg.prove.max_conflicts = cfg
                .prove
                .max_conflicts
                .saturating_sub(work.conflicts.saturating_sub(prior));
        }
        cfg.prove.max_conflicts /= widths.len() as u64;
        for &bits in widths {
            if work.expired() {
                return Ok(Trial::Limit(Unknown::Deadline));
            }
            match self.words(Search::Integer, cx, bits, cfg.clone(), work)? {
                Trial::Infeasible => continue,
                other => return Ok(other),
            }
        }
        Ok(Trial::Limit(Unknown::Unsupported(
            "incomplete integer product domains".into(),
        )))
    }
}

enum RealModel {
    Rational(Vec<Number>),
    Exact(Box<ExactModel>),
}

impl Theory {
    fn solve_reals(
        &self,
        cx: &mut Context,
        solver: &mut Solver,
        ps: &[Expr],
        active: &[(&Atom, Expr)],
        live: &[bool],
        work: &mut Work<'_>,
    ) -> Result<Option<RealModel>, Unknown> {
        use relax::real::field::{Outcome, solve};

        // Try exhaustive single-field roots on small systems and a
        // witness-only projection for coupled squares. Keep both
        // shortcuts restricted to unrestricted polynomial checks.
        let eligible = self.only_zero_divisors(|i| !live[i]);
        if eligible
            && self.applications() == 0
            && work.unlimited
            && work.deadline.is_none()
            && solver.config().prove.max_nodes >= 4096
            && live.len() <= 256
            && active.len() <= 128
            && ps.len() <= 256
        {
            match solve::<true>(cx, solver, ps, self, active, live, work) {
                Ok(Outcome::Sat(m)) => return Ok(Some(m)),
                Ok(Outcome::Refuted) => return Ok(None),
                Ok(Outcome::Open) | Err(Unknown::Unsupported(_)) => {}
                Err(why) => return Err(why),
            }
        }
        let reason = match relax::real::attempt(cx, solver, ps, self, active, live, work) {
            Ok(answer) => return Ok(answer.map(RealModel::Rational)),
            Err(why @ Unknown::Unsupported(_)) => why,
            Err(why) => return Err(why),
        };
        if let Some(values) = grid::witness(cx, solver, ps, self, active, live, work) {
            return Ok(Some(RealModel::Rational(values)));
        }
        if eligible {
            match solve::<false>(cx, solver, ps, self, active, live, work) {
                Ok(Outcome::Sat(m)) => return Ok(Some(m)),
                Ok(Outcome::Refuted) => return Ok(None),
                Ok(Outcome::Open) | Err(Unknown::Unsupported(_)) => {}
                Err(why) => return Err(why),
            }
        }
        if relax::real::refute_products(cx, ps, self, live, work)? {
            return Ok(None);
        }
        Err(reason)
    }

    pub(super) fn solve_products(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        ps: &[Expr],
        work: &mut Work<'_>,
    ) -> Result<Option<Status>, Error> {
        let products = self.products.as_ref().expect("products");
        let ids = cx.symbols_in(ps)?;
        let active: Vec<_> = ids
            .iter()
            .filter_map(|id| {
                let (atom, sym, _) = &self.atoms[*self.by_symbol.get(id)?];
                Some((atom, *sym))
            })
            .collect();
        let n = self.variables.len();
        let live = products.live(
            n,
            active
                .iter()
                .flat_map(|(a, _)| a.row.iter().map(|&(i, _)| i)),
        );
        if !products.rows.iter().any(|(i, _)| live[*i as usize]) {
            return Ok(None);
        }
        // Integer interval propagation, rounding, cuts and finite word
        // domains are all inapplicable to real variables.
        if self.real {
            return match self.solve_reals(cx, solver, ps, &active, &live, work) {
                Ok(Some(model)) => {
                    self.products.as_mut().expect("products").validated(&live);
                    match model {
                        RealModel::Rational(values) => self.values = values,
                        RealModel::Exact(m) => {
                            self.values.clear();
                            self.exact = Some(m);
                        }
                    }
                    Ok(Some(Status::Sat))
                }
                Ok(None) => solver.arithmetic_decision(
                    cx,
                    ps,
                    Err((0..ps.len()).collect()),
                    DecidedBy::RealProducts,
                ),
                Err(why) => Ok(Some(solver.arithmetic_unknown(why))),
            };
        }
        let mut cfg = solver.config().clone();
        cfg.prove.max_conflicts = cfg.prove.max_conflicts.saturating_sub(work.conflicts);
        let problem = Problem { cx, t: self };
        let by = DecidedBy::IntegerProducts;
        let unsat = |cx: &mut Context, solver: &mut Solver| {
            solver.arithmetic_decision(cx, ps, Err((0..ps.len()).collect()), by)
        };
        let bounds = match products.infer(&problem, ps, &live, work) {
            Err(why) => return Ok(Some(solver.arithmetic_unknown(why))),
            Ok(None) => return unsat(cx, solver),
            Ok(Some(bounds)) => bounds,
        };
        let plan = match products.plan(&problem, ps, &live, work) {
            Ok(p) => p,
            Err(why) => return Ok(Some(solver.arithmetic_unknown(why))),
        };
        let mut symbols = Vec::new();
        for id in ids {
            if !self.by_symbol.contains_key(&id) {
                symbols.push((
                    cx.symbol_key(id).expect("live key").clone(),
                    cx.symbol_width(id).expect("width"),
                ));
            }
        }
        let query = Query {
            roots: ps,
            divisions: &products.divisions,
            active,
            symbols,
            bounds,
            plan,
        };
        if cfg.probes > 0
            && cfg.prove.simplify
            && cfg.prove.max_conflicts >= 1024
            && work.unlimited
            && query.symbols.is_empty()
            && query.plan.len() <= 8192
            && query.unbounded() > 0
            && let Some(values) = probe::attempt(&problem, ps, &query.plan, &query.bounds, work)
        {
            if work.expired() {
                return Ok(Some(solver.arithmetic_unknown(Unknown::Deadline)));
            }
            let mut m = Vec::new();
            if query.validate(cx, &values, &mut m)?
                && let Some(status) = solver.arithmetic_decision(cx, ps, Ok(m), by)?
            {
                self.values = values;
                return Ok(Some(status));
            }
        }
        let trial = query.search(cx, cfg, work)?;
        if work.expired() {
            return Ok(Some(solver.arithmetic_unknown(Unknown::Deadline)));
        }
        match trial {
            Trial::Infeasible => unsat(cx, solver),
            Trial::Limit(why) => Ok(Some(solver.arithmetic_unknown(why))),
            Trial::Point(values, mut model) => {
                if query.validate(cx, &values, &mut model)?
                    && let Some(status) = solver.arithmetic_decision(cx, ps, Ok(model), by)?
                {
                    self.values = values;
                    Ok(Some(status))
                } else {
                    Ok(Some(solver.arithmetic_unknown(Unknown::Unsupported(
                        "invalid product model".into(),
                    ))))
                }
            }
        }
    }
}
