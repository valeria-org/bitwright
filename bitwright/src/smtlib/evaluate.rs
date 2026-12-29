//! Reads terms on explicit stacks, so a term, a `let` or a chain of definitions can nest as
//! deeply as memory allows whatever stack the calling thread has.
//!
//! One list of tasks and one of values serve the term and every function body it expands. A
//! [`Frame`] holds what a body hides: the form being read, its bindings and its caller. A body is
//! read once for each tuple of argument values ([`Calls`]), hence a chain of definitions costs
//! what its shared graph does.

use super::*;
use hashbrown::HashTable;
use std::cell::{Cell, OnceCell};

/// A `define-fun` with parameters, or the closed term a query named: parsed once and reused at
/// each application.
pub(super) struct Fun {
    /// Tells apart the functions of an environment, also those a scope has closed.
    pub(super) id: u32,
    pub(super) params: Vec<(String, Sort)>,
    /// A named term has the sort it was read with.
    pub(super) result: Option<Sort>,
    pub(super) body: Rc<ParsedBody>,
    pub(super) root: u32,
    /// Its body is being read. SMT-LIB has a body use only what was defined before it, and
    /// reading one again inside itself would never end.
    active: Cell<bool>,
}

impl Fun {
    pub(super) fn new(
        id: u32,
        params: Vec<(String, Sort)>,
        result: Option<Sort>,
        body: Rc<ParsedBody>,
        root: u32,
    ) -> Rc<Self> {
        Rc::new(Fun {
            id,
            params,
            result,
            body,
            root,
            active: Cell::new(false),
        })
    }
}

type Chunk = Box<[OnceCell<Rc<Fun>>]>;

/// The functions whose bodies one command reads. Names in a body are borrowed from its text, and
/// a body's reading is suspended while it reads another's. The list grows behind a shared
/// reference: chunk `k` has `2^k` places and never moves.
#[derive(Default)]
pub(in crate::smtlib) struct Bodies {
    chunks: [OnceCell<Chunk>; 32],
    len: Cell<u32>,
}

impl Bodies {
    fn keep(&self, fun: Rc<Fun>) -> &Fun {
        let place = self.len.get() + 1;
        self.len.set(place);
        let k = place.ilog2();
        let chunk = self.chunks[k as usize]
            .get_or_init(|| (0..1u32 << k).map(|_| OnceCell::new()).collect());
        chunk[(place - (1 << k)) as usize].get_or_init(|| fun)
    }
}

/// The values of the applications read so far, by function and arguments.
#[derive(Default)]
pub(super) struct Calls {
    made: Vec<(u32, Box<[Val]>, Val)>,
    index: HashTable<u32>,
}

impl Calls {
    fn hash(fun: u32, args: &[Val]) -> u64 {
        use std::hash::BuildHasher;
        crate::hash::IdBuild.hash_one((fun, args))
    }

    fn get(&self, fun: u32, args: &[Val]) -> Option<Val> {
        let k = self.index.find(Self::hash(fun, args), |&k| {
            let (f, a, _) = &self.made[k as usize];
            *f == fun && **a == *args
        })?;
        Some(self.made[*k as usize].2)
    }

    pub(super) fn insert(&mut self, fun: u32, args: Box<[Val]>, v: Val) {
        let k = self.made.len() as u32;
        let hash = Self::hash(fun, &args);
        self.made.push((fun, args, v));
        let made = &self.made;
        self.index.insert_unique(hash, k, |&k| {
            let (f, a, _) = &made[k as usize];
            Self::hash(*f, a)
        });
    }

    pub(super) fn len(&self) -> usize {
        self.made.len()
    }

    /// Drops the applications after the first `len`.
    pub(super) fn truncate(&mut self, len: usize) {
        if len == 0 {
            self.made.clear();
            self.index.clear();
            return;
        }
        while self.made.len() > len {
            let k = self.made.len() as u32 - 1;
            if let Some((f, a, _)) = self.made.pop()
                && let Ok(entry) = self.index.find_entry(Self::hash(f, &a), |&j| j == k)
            {
                entry.remove();
            }
        }
    }
}

/// Values the environment numbers in the order they were made. A call's arguments name the first
/// of those with the same content, or equal arguments would look different at every call.
#[derive(Default)]
pub(super) struct Shared {
    wides: HashMap<(u32, Vec<Expr>), u32>,
    reals: HashMap<crate::fp::exact::Rational, u32>,
    wide_arrays: HashMap<(WideShape, Vec<crate::ArrayExpr>), u32>,
    #[cfg(feature = "prove")]
    pub(super) arithmetic: arithmetic::Forms,
}

impl Shared {
    pub(super) fn clear(&mut self) {
        self.wides.clear();
        self.reals.clear();
        self.wide_arrays.clear();
        #[cfg(feature = "prove")]
        self.arithmetic.clear();
    }
}

/// An application whose value is that of a function's body.
pub(super) struct Call {
    fun: Rc<Fun>,
    args: Box<[Val]>,
}

/// Terms that are different are told so in pairs up to this many.
#[cfg(feature = "prove")]
const PAIRED: usize = 16;

/// Points of quantifiers, with those around them, that the combined solver reads one by one.
const LISTED: u64 = 1 << 6;

/// What a term is read as.
#[derive(Copy, Clone)]
enum Goal {
    Term,
    /// An operand of a store or a conditional. Along a chain of these a wrong number of
    /// operands is an error before any of them is read.
    Link,
    /// An asserted formula, or with `false` the operand of an asserted negation.
    Asserted(bool),
}

/// A step still to do. Each reads its operands from the end of the list of values and leaves its
/// own value there.
enum Task<'s> {
    Read(u32, Goal),
    /// A value known before its turn.
    Value(u32, Val),
    /// Reads the binding at this position of a `let`, or its body after the last one.
    Let(u32, u32, Goal),
    /// Drops the bindings after the first so many. The last value is that of this term.
    Leave(usize, u32),
    /// Names an annotated term. The number is where a closed term around it begins.
    Annotated(u32, Option<usize>),
    Apply(u32, &'s str, usize),
    /// Applies an operator with numerals, as in `((_ extract 7 0) x)`.
    Indexed(u32, usize),
    ConstantArray(u32, Sort),
    Quantifier(Box<Enumeration<'s>>),
    /// Closes a quantifier over the body read.
    #[cfg(feature = "prove")]
    Close(Box<Closing>),
    /// Says that so many terms are all different.
    #[cfg(feature = "prove")]
    Distinct(u32, usize),
    /// Reads this case of a `match`, or chooses between them all.
    #[cfg(feature = "prove")]
    Match(u32, u32, Vec<Expr>),
    /// The parts of an assertion.
    Formula(u32),
    Not,
    Fold(Box<Fold>),
    Implies(usize),
    /// The body of the innermost frame is read.
    Return,
}

/// A quantifier read once for each point of its variables' domain.
struct Enumeration<'s> {
    at: u32,
    forall: bool,
    body: u32,
    bound: Vec<(&'s str, BoundSort)>,
    point: u64,
    total: u64,
    acc: Expr,
    /// What the state had outside the quantifier.
    outer: usize,
    readings: u64,
    replaying: bool,
}

/// A quantifier whose body is read once, for variables that stand for any value.
#[cfg(feature = "prove")]
struct Closing {
    at: u32,
    forall: bool,
    vars: Vec<u32>,
    /// How many terms each pattern has.
    patterns: Vec<usize>,
    /// How many bindings there were outside.
    outer: usize,
}

/// An asserted conjunction, or a denied disjunction, combined operand by operand.
struct Fold {
    at: u32,
    args: Vec<u32>,
    next: usize,
    positive: bool,
    acc: Option<Expr>,
}

/// A body being read, and what its caller goes on with afterwards.
struct Frame<'s> {
    call: Call,
    at: u32,
    sx: Option<Sx<'s>>,
    scope: Scope<'s>,
    replaying: bool,
    not_real: Option<u32>,
}

impl<'a, 's> State<'a, 's> {
    /// The value of a term in the current scope. After an error the state is of no use: the
    /// command that failed ends there.
    pub(in crate::smtlib) fn term(&mut self, sx: &Sx<'s>, id: u32) -> Result<Val, Error> {
        self.evaluate(sx, id, Goal::Term)
    }

    /// An asserted term. A quantifier that only asks for a witness here (`exists` asserted,
    /// `forall` denied) binds its variables to new symbols, whatever their sorts' sizes,
    /// including through top-level `not`, `and` (positive), `or`/`=>` (negative), and `let`
    /// bindings.
    pub(super) fn assertion(&mut self, sx: &Sx<'s>, id: u32) -> Result<Expr, Error> {
        match self.evaluate(sx, id, Goal::Asserted(true))? {
            Val::Bool(e) => Ok(e),
            _ => Err(sx.err(id, "an assertion must be Boolean")),
        }
    }

    fn evaluate(&mut self, sx: &Sx<'s>, id: u32, goal: Goal) -> Result<Val, Error> {
        let mut frames = Vec::new();
        // The forms of another command have the same numbers.
        self.not_real = None;
        let result = self.run(sx, id, goal, &mut frames);
        self.expanding = 0;
        for frame in frames {
            frame.call.fun.active.set(false);
        }
        result
    }

    fn run(
        &mut self,
        top: &Sx<'s>,
        id: u32,
        goal: Goal,
        frames: &mut Vec<Frame<'s>>,
    ) -> Result<Val, Error> {
        let mut tasks = vec![Task::Read(id, goal)];
        let mut values: Vec<(u32, Val)> = Vec::new();
        // The body being read, once inside a function.
        let mut body: Option<Sx<'s>> = None;
        while let Some(task) = tasks.pop() {
            let sx = body.as_ref().unwrap_or(top);
            let (at, v) = match task {
                Task::Read(at, goal) => {
                    if let Goal::Asserted(positive) = goal
                        && self.read_assertion(sx, at, positive, &mut tasks, &mut values)?
                    {
                        continue;
                    }
                    let linked = matches!(goal, Goal::Link);
                    match self.read_term(sx, at, linked, &mut tasks)? {
                        Some(v) => (at, v),
                        None => continue,
                    }
                }
                Task::Value(at, v) => (at, v),
                Task::Let(at, k, goal) => {
                    self.binding(sx, at, k, goal, &mut tasks, &mut values)?;
                    continue;
                }
                Task::Leave(len, at) => {
                    self.scope.truncate(len);
                    values.last_mut().expect("body").0 = at;
                    continue;
                }
                Task::Annotated(at, closed) => {
                    self.scope.closed = closed;
                    let last = values.last_mut().expect("annotated term");
                    last.0 = at;
                    self.annotated(sx, at, last.1)?;
                    continue;
                }
                Task::Apply(at, op, n) => {
                    let base = values.len() - n;
                    let v = self.apply(sx, at, op, &values[base..])?;
                    values.truncate(base);
                    (at, v)
                }
                Task::Indexed(at, n) => {
                    let base = values.len() - n;
                    let v = self.indexed(sx, at, &values[base..])?;
                    values.truncate(base);
                    (at, v)
                }
                Task::ConstantArray(at, sort) => {
                    let element = values.pop().expect("array element");
                    (at, self.constant_array_of(sx, at, sort, element)?)
                }
                Task::Quantifier(q) => {
                    self.enumerate(sx, q, &mut tasks, &mut values)?;
                    continue;
                }
                #[cfg(feature = "prove")]
                Task::Close(q) => (q.at, self.close(sx, *q, &mut values)?),
                #[cfg(feature = "prove")]
                Task::Distinct(at, n) => {
                    let base = values.len() - n;
                    let v = match self.all_different(&values[base..])? {
                        Some(v) => v,
                        None => self.apply(sx, at, "distinct", &values[base..])?,
                    };
                    values.truncate(base);
                    (at, v)
                }
                #[cfg(feature = "prove")]
                Task::Match(at, k, conditions) => {
                    match self.case(sx, at, k, conditions, &mut tasks, &mut values)? {
                        Some(v) => (at, v),
                        None => continue,
                    }
                }
                Task::Formula(at) => {
                    let &(_, v) = values.last().expect("formula");
                    if !matches!(v, Val::Bool(_)) {
                        return Err(sx.err(at, "an assertion must be Boolean"));
                    }
                    continue;
                }
                Task::Not => {
                    let (at, e) = formula(&mut values);
                    (at, Val::Bool(self.cx.un(UnOp::Not, e)?))
                }
                Task::Fold(mut fold) => {
                    if fold.next > 0 {
                        let (_, e) = formula(&mut values);
                        fold.acc = Some(match fold.acc {
                            Some(acc) if fold.positive => self.cx.bin(BinOp::And, acc, e)?,
                            Some(acc) => self.cx.bin(BinOp::Or, acc, e)?,
                            None => e,
                        });
                    }
                    if let Some(&a) = fold.args.get(fold.next) {
                        let goal = Goal::Asserted(fold.positive);
                        fold.next += 1;
                        tasks.push(Task::Fold(fold));
                        tasks.push(Task::Read(a, goal));
                        continue;
                    }
                    (fold.at, Val::Bool(fold.acc.expect("nonempty operands")))
                }
                Task::Implies(premises) => {
                    let (at, mut acc) = formula(&mut values);
                    for _ in 0..premises {
                        let (_, p) = formula(&mut values);
                        let np = self.cx.un(UnOp::Not, p)?;
                        acc = self.cx.bin(BinOp::Or, np, acc)?;
                    }
                    (at, Val::Bool(acc))
                }
                Task::Return => {
                    let (_, mut v) = values.pop().expect("function body");
                    let frame = frames.pop().expect("a frame for each body");
                    let fun = &frame.call.fun;
                    // The frame is gone, so an error below leaves no other trace of it.
                    fun.active.set(false);
                    if let Some(result) = fun.result {
                        self.check_sort(sx, fun.root, v, result)?;
                        v = self.promoted(v, result)?;
                    }
                    self.calls().insert(fun.id, frame.call.args, v);
                    self.expanding -= 1;
                    self.scope = frame.scope;
                    self.replaying = frame.replaying;
                    self.not_real = frame.not_real;
                    body = frame.sx;
                    (frame.at, v)
                }
            };
            // The value stands for an application until the function's body is read.
            let Some(call) = self.call.take() else {
                values.push((at, v));
                continue;
            };
            let fun: &'s Fun = self.bodies.keep(Rc::clone(&call.fun));
            fun.active.set(true);
            let mut scope = Scope::default();
            for ((name, _), &v) in fun.params.iter().zip(&call.args) {
                scope.push(name, Some(v));
            }
            frames.push(Frame {
                call,
                at,
                sx: body.replace(fun.body.as_sx()),
                // A body does not see its caller's bindings.
                scope: std::mem::replace(&mut self.scope, scope),
                replaying: std::mem::replace(&mut self.replaying, true),
                not_real: self.not_real.take(),
            });
            self.expanding += 1;
            tasks.push(Task::Return);
            tasks.push(Task::Read(fun.root, Goal::Term));
        }
        let (_, v) = values.pop().expect("one value for the term");
        Ok(v)
    }

    /// Reads a part of an assertion that is itself a formula to assert. `false` leaves it to be
    /// read as any other term.
    fn read_assertion(
        &mut self,
        sx: &Sx<'s>,
        at: u32,
        positive: bool,
        tasks: &mut Vec<Task<'s>>,
        values: &mut Vec<(u32, Val)>,
    ) -> Result<bool, Error> {
        let goal = Goal::Asserted(positive);
        if let Some(&[head, ref args @ ..]) = sx.list(at) {
            let op = sx.sym(head);
            #[cfg(feature = "prove")]
            if let (Some(op @ ("<" | "<=" | ">" | ">=")), &[lhs, rhs]) = (op, args)
                && let Some(bound) = self.flat_bound(sx, op, lhs, rhs)
            {
                values.push((at, Val::Bool(bound?)));
                return Ok(true);
            }
            #[cfg(not(feature = "prove"))]
            let _ = values;
            match (op, args) {
                (Some("not"), &[t]) => {
                    tasks.push(Task::Not);
                    tasks.push(Task::Read(t, Goal::Asserted(!positive)));
                    return Ok(true);
                }
                (Some(op @ ("and" | "or")), args)
                    if (op == "and") == positive && !args.is_empty() =>
                {
                    tasks.push(Task::Fold(Box::new(Fold {
                        at,
                        args: sx.operands(op, args, 1)?.into_owned(),
                        next: 0,
                        positive,
                        acc: None,
                    })));
                    return Ok(true);
                }
                // `(=> a b c)` is `!a | !b | c`: under a negation the premises are asserted and
                // the conclusion is denied. Premises come first, so the conclusion can refer to
                // the definitions they introduce inline.
                (Some("=>"), [premises @ .., conclusion]) if !positive && !premises.is_empty() => {
                    tasks.push(Task::Implies(premises.len()));
                    tasks.push(Task::Read(*conclusion, goal));
                    tasks.extend(
                        premises
                            .iter()
                            .rev()
                            .map(|&a| Task::Read(a, Goal::Asserted(true))),
                    );
                    return Ok(true);
                }
                (Some("let"), _) => {
                    tasks.push(Task::Let(at, 0, goal));
                    return Ok(true);
                }
                #[cfg(feature = "prove")]
                (Some("distinct"), args)
                    if positive && args.len() > PAIRED && self.env.combines() =>
                {
                    tasks.push(Task::Distinct(at, args.len()));
                    tasks.extend(args.iter().rev().map(|&a| Task::Read(a, Goal::Term)));
                    return Ok(true);
                }
                (Some(q @ ("exists" | "forall")), &[bindings, body])
                    if (q == "exists") == positive =>
                {
                    let outer = self.scope.len();
                    for (name, sort) in self.bound(sx, bindings)? {
                        let v = self.witness(sort)?;
                        self.scope.push(name, Some(v));
                    }
                    tasks.push(Task::Leave(outer, at));
                    tasks.push(Task::Read(body, goal));
                    return Ok(true);
                }
                _ => {}
            }
        }
        tasks.push(Task::Formula(at));
        Ok(false)
    }

    /// Starts reading a term: its value if that needs no other term, or the tasks that give it.
    fn read_term(
        &mut self,
        sx: &Sx<'s>,
        at: u32,
        linked: bool,
        tasks: &mut Vec<Task<'s>>,
    ) -> Result<Option<Val>, Error> {
        let k = match sx.tok(at) {
            Tok::Lit(s) => return self.literal(sx, at, s).map(Some),
            Tok::Sym(s) => return self.symbol(sx, at, s).map(Some),
            Tok::List(first, end) => &sx.kids[first as usize..end as usize],
        };
        let Some((&head, args)) = k.split_first() else {
            return Err(sx.err(at, "empty term"));
        };
        let Some(op) = sx.sym(head) else {
            let Some(h) = sx.list(head) else {
                return Err(sx.err(head, "expected an operator"));
            };
            #[cfg(feature = "prove")]
            if self.env.combines() {
                tasks.push(Task::Indexed(at, args.len()));
                tasks.extend(args.iter().rev().map(|&a| Task::Read(a, Goal::Term)));
                return Ok(None);
            }
            // A constant array: `((as const (Array I E)) v)`.
            if let [a, c, sort] = *h
                && sx.sym(a) == Some("as")
                && sx.sym(c) == Some("const")
            {
                let shape = self.sort(sx, sort)?;
                if !matches!(
                    shape,
                    Sort::IntArray | Sort::Rows(_) | Sort::WideArray(_) | Sort::Array(_)
                ) {
                    return Err(sx.err(sort, "expected an array sort"));
                }
                let [v] = *args else {
                    return Err(sx.err(
                        at,
                        if shape == Sort::IntArray {
                            "one array element expected"
                        } else {
                            "wrong number of operands"
                        },
                    ));
                };
                tasks.push(Task::ConstantArray(at, shape));
                tasks.push(Task::Read(v, Goal::Term));
                return Ok(None);
            }
            // An indexed operator applied: `((_ extract i j) t)`.
            self.check_indexed(sx, at, h, args)?;
            tasks.push(Task::Indexed(at, args.len()));
            // A real constant to convert: the reader of words has no terms for its parts.
            if let ([_, f, ..], &[mode, x]) = (h, args)
                && sx.sym(*f) == Some("to_fp")
                && let Some(r) = self.real_constant(sx, x)
            {
                tasks.push(Task::Value(x, self.save_real(r)?));
                tasks.push(Task::Read(mode, Goal::Term));
                return Ok(None);
            }
            tasks.extend(args.iter().rev().map(|&a| Task::Read(a, Goal::Term)));
            return Ok(None);
        };
        let flat;
        let mut args = args;
        let mut goal = Goal::Term;
        match op {
            "let" => {
                tasks.push(Task::Let(at, 0, Goal::Term));
                return Ok(None);
            }
            "_" => return self.indexed_constant(sx, at, args).map(Some),
            "!" => {
                let Some((&t, attrs)) = args.split_first() else {
                    return Err(sx.err(at, "an annotation needs a term"));
                };
                tasks.push(Task::Annotated(at, self.scope.closed));
                if attrs.iter().any(|&a| sx.sym(a) == Some(":named")) {
                    self.scope.closed = Some(self.scope.len());
                }
                tasks.push(Task::Read(t, Goal::Term));
                return Ok(None);
            }
            "forall" | "exists" => {
                #[cfg(feature = "prove")]
                if self.env.combines() {
                    return match self.quantifier(sx, at, op == "forall", args) {
                        Ok(q) => {
                            tasks.push(Task::Quantifier(Box::new(q)));
                            Ok(None)
                        }
                        // Too many values to list.
                        Err(Error::Unsupported(_)) => {
                            self.open(sx, at, op == "forall", args, tasks)?;
                            Ok(None)
                        }
                        Err(e) => Err(e),
                    };
                }
                let q = self.quantifier(sx, at, op == "forall", args)?;
                tasks.push(Task::Quantifier(Box::new(q)));
                return Ok(None);
            }
            #[cfg(feature = "prove")]
            "match" if self.env.combines() => {
                let &[x, _] = args else {
                    return Err(sx.err(at, "expected a term and its cases"));
                };
                tasks.push(Task::Match(at, 0, Vec::new()));
                tasks.push(Task::Read(x, Goal::Term));
                return Ok(None);
            }
            #[cfg(feature = "prove")]
            "as" if self.env.combines() => {
                return self.combined_qualified(sx, at, k, &[]).map(Some);
            }
            #[cfg(feature = "prove")]
            "as" => {
                if let &[name, sort] = args
                    && let Some(name) = sx.sym(name)
                    && name.starts_with('@')
                    && self.model.is_some()
                    && self.sort(sx, sort)? == Sort::Real
                    && let Some(v) = self.abstract_real(name)
                {
                    return v.map(Some);
                }
            }
            // A rational literal can have a denominator much wider than a word. Read it before
            // lowering its children as signed integers. Arithmetic sessions own their literals.
            "/" if !self.env.funs.contains_key("/") && !self.env.ufs.contains_key("/") => {
                #[cfg(feature = "prove")]
                let word_session = self.env.arithmetic.is_none() && !self.env.combines();
                #[cfg(not(feature = "prove"))]
                let word_session = true;
                if word_session && let Some(r) = self.real_constant(sx, at) {
                    return self.save_real(r).map(Some);
                }
            }
            "store" | "ite" => {
                let link = |&a: &u32| {
                    matches!(sx.list(a), Some(&[h, ..])
                        if matches!(sx.sym(h), Some("store" | "ite")))
                };
                if linked || args.iter().any(link) {
                    if args.len() != 3 {
                        return Err(sx.err(at, "wrong number of operands"));
                    }
                    goal = Goal::Link;
                }
            }
            "and" | "or" | "+" | "*" => {
                let least = if matches!(op, "+" | "*") { 2 } else { 1 };
                if args.len() < least {
                    return Err(sx.err(at, "wrong number of operands"));
                }
                flat = sx.operands(op, args, least)?;
                args = &flat;
            }
            _ => {}
        }
        tasks.push(Task::Apply(at, op, args.len()));
        tasks.extend(args.iter().rev().map(|&a| Task::Read(a, goal)));
        Ok(None)
    }

    /// The value of a symbol.
    fn symbol(&mut self, sx: &Sx<'s>, id: u32, s: &'s str) -> Result<Val, Error> {
        match s {
            "true" => return Ok(Val::Bool(self.cx.bool(true)?)),
            "false" => return Ok(Val::Bool(self.cx.bool(false)?)),
            _ => {}
        }
        if self.scope.hides(s) {
            return Err(sx.err(id, "a named term must be closed"));
        }
        if let Some(v) = self.lookup(s) {
            return match v {
                Val::RealKey(key) => self.read_projection(sx, id, key),
                Val::Projection(e, f) => self.project_real(sx, id, e, f),
                _ => Ok(v),
            };
        }
        // Evaluate the original closed term in this command's interpretation. A label can appear
        // in both later model queries and later assertions. Only the latter should introduce
        // symbolic applications and witnesses.
        #[cfg(feature = "prove")]
        if let Some(fun) = self.env.labels.bodies.get(s).cloned() {
            return self.call(sx, id, fun, Box::default());
        }
        #[cfg(feature = "prove")]
        if s.starts_with('@')
            && let Some(v) = self.abstract_real(s)
        {
            return v;
        }
        #[cfg(feature = "prove")]
        if self.env.combines()
            && let Some(v) = self.combined_symbol(sx, id, s)?
        {
            return Ok(v);
        }
        rounding_mode(s)
            .map(Val::Rm)
            .ok_or_else(|| sx.err(id, "undeclared symbol"))
    }

    /// Reads binding `k` of the `let` at `at`, or binds them all and goes on with the body.
    /// Bindings are parallel: each is read in the outer scope.
    fn binding(
        &mut self,
        sx: &Sx<'s>,
        at: u32,
        k: u32,
        goal: Goal,
        tasks: &mut Vec<Task<'s>>,
        values: &mut Vec<(u32, Val)>,
    ) -> Result<(), Error> {
        let Some(&[_, binds, body]) = sx.list(at) else {
            return Err(sx.err(at, "let takes bindings and a body"));
        };
        let Some(bs) = sx.list(binds) else {
            return Err(sx.err(binds, "expected let bindings"));
        };
        if let Some(&b) = bs.get(k as usize) {
            let Some(&[n, t]) = sx.list(b) else {
                return Err(sx.err(b, "expected (name term)"));
            };
            sx.name(n)?;
            tasks.push(Task::Let(at, k + 1, goal));
            tasks.push(Task::Read(t, Goal::Term));
            return Ok(());
        }
        // The last body of a chain of `let`s leaves them all at once.
        if !matches!(tasks.last(), Some(Task::Leave(..))) {
            tasks.push(Task::Leave(self.scope.len(), at));
        }
        let base = values.len() - bs.len();
        for (&b, (_, v)) in bs.iter().zip(values.drain(base..)) {
            if let Some(&[n, _]) = sx.list(b) {
                self.scope.push(sx.name(n)?, Some(v));
            }
        }
        tasks.push(Task::Read(body, goal));
        Ok(())
    }

    /// Reads case `k` of the `match` at `at` with its pattern bound, or gives the value of
    /// the first case that applies. The term matched is below the values of the cases.
    #[cfg(feature = "prove")]
    fn case(
        &mut self,
        sx: &Sx<'s>,
        at: u32,
        k: u32,
        mut conditions: Vec<Expr>,
        tasks: &mut Vec<Task<'s>>,
        values: &mut Vec<(u32, Val)>,
    ) -> Result<Option<Val>, Error> {
        let cases = sx.list(at).and_then(|l| sx.list(l[2]));
        let cases = cases.filter(|c| !c.is_empty());
        let cases = cases.ok_or_else(|| sx.err(at, "expected the cases of a match"))?;
        let base = values.len() - k as usize;
        let (_, x) = values[base - 1];
        if let Some(&c) = cases.get(k as usize) {
            let Some(&[pattern, body]) = sx.list(c) else {
                return Err(sx.err(c, "expected (pattern term)"));
            };
            let (is, bound) = self.pattern(sx, pattern, x)?;
            conditions.push(is);
            tasks.push(Task::Match(at, k + 1, conditions));
            tasks.push(Task::Leave(self.scope.len(), body));
            for (name, v) in bound {
                self.scope.push(name, Some(v));
            }
            tasks.push(Task::Read(body, Goal::Term));
            return Ok(None);
        }
        let mut all = values
            .drain(base - 1..)
            .skip(1)
            .collect::<Vec<_>>()
            .into_iter()
            .rev();
        // The cases cover every constructor, so the last one needs no test.
        let mut v = all.next().expect("at least one case").1;
        for ((i, w), c) in all.zip(conditions.into_iter().rev().skip(1)) {
            v = self.apply(sx, i, "ite", &[(at, Val::Bool(c)), (i, w), (at, v)])?;
        }
        Ok(Some(v))
    }

    /// A new symbol for a variable of a quantifier that asks for a witness.
    fn witness(&mut self, sort: BoundSort) -> Result<Val, Error> {
        Ok(match sort {
            // (Arithmetic has elements of such a sort as terms of its own.)
            #[cfg(feature = "prove")]
            BoundSort::Free(_) if self.env.arithmetic.is_some() => {
                return Err(Error::Unsupported(
                    "a witness of an uninterpreted sort next to arithmetic".into(),
                ));
            }
            BoundSort::Free(id) => Val::Free(self.private_symbol(Width::W64)?, id),
            BoundSort::Bool => Val::Bool(self.private_symbol(Width::W1)?),
            BoundSort::Bv(w) => Val::Bv(self.private_symbol(w)?),
            BoundSort::Fp(f) => Val::Fp(self.private_symbol(f.width())?, f),
            #[cfg(feature = "prove")]
            BoundSort::Term(sort) => self.combined_witness(sort),
            BoundSort::Rm => {
                let w3 = Width::new(3).unwrap_or(Width::W1);
                let e = self.private_symbol(w3)?;
                let five = self.cx.constant(&BitVec::wrapping_from_u64(w3, 5))?;
                let in_range = self.cx.cmp(CmpOpExt::Ult, e, five)?;
                self.env.out.assertions.push(in_range);
                Val::RmVar(e)
            }
        })
    }

    /// `(forall (…) t)` or `(exists (…) t)` anywhere in a term: `t` is read once for every
    /// value of the variables, up to `2^QUANTIFIED_BITS` points (`RoundingMode` has 5 points).
    fn quantifier(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        forall: bool,
        args: &[u32],
    ) -> Result<Enumeration<'s>, Error> {
        let &[bindings, body] = args else {
            return Err(sx.err(id, "expected the bound variables and a term"));
        };
        let bound = self.bound(sx, bindings)?;
        let mut total = 1u64;
        for &(_, bsort) in &bound {
            let card = match bsort {
                BoundSort::Free(_) => {
                    return Err(Error::Unsupported(
                        "enumerating a quantified uninterpreted sort".into(),
                    ));
                }
                #[cfg(feature = "prove")]
                BoundSort::Term(sort) => self.combined_count(sort).ok_or_else(|| {
                    Error::Unsupported("enumerating a quantified sort without end".into())
                })?,
                BoundSort::Bool => 2u64,
                BoundSort::Rm => 5u64,
                BoundSort::Bv(w) => 1u64.checked_shl(u32::from(w.bits())).unwrap_or(u64::MAX),
                BoundSort::Fp(f) => 1u64
                    .checked_shl(u32::from(f.width().bits()))
                    .unwrap_or(u64::MAX),
            };
            total = total.saturating_mul(card);
        }
        let readings = self.readings;
        let all = readings.saturating_mul(total);
        // Where a formula with variables can be kept, only a few points are worth writing out.
        let (most, nested) = if self.env.combines() {
            (LISTED, LISTED)
        } else {
            (1 << QUANTIFIED_BITS, 1 << (2 * QUANTIFIED_BITS))
        };
        if total > most || all > nested {
            return Err(Error::Unsupported(format!(
                "a quantifier over more than {QUANTIFIED_BITS} bits, other than an asserted \
                 exists or a denied forall"
            )));
        }
        self.readings = all;
        Ok(Enumeration {
            at: id,
            forall,
            body,
            bound,
            point: 0,
            total,
            acc: self.cx.bool(forall)?,
            outer: self.scope.len(),
            readings,
            replaying: self.replaying,
        })
    }

    /// Binds the variables of a quantifier, and reads its body and patterns.
    #[cfg(feature = "prove")]
    fn open(
        &mut self,
        sx: &Sx<'s>,
        at: u32,
        forall: bool,
        args: &[u32],
        tasks: &mut Vec<Task<'s>>,
    ) -> Result<(), Error> {
        let &[bindings, mut body] = args else {
            return Err(sx.err(at, "expected the bound variables and a term"));
        };
        let outer = self.scope.len();
        let mut vars = Vec::new();
        for (name, sort) in self.bound(sx, bindings)? {
            let (v, t) = self.combined_variable(sort)?;
            self.scope.push(name, Some(v));
            vars.push(t);
        }
        let (mut patterns, mut terms) = (Vec::new(), Vec::new());
        while let Some(&[head, t, ref attributes @ ..]) = sx.list(body)
            && sx.sym(head) == Some("!")
            && !attributes.iter().any(|&a| sx.sym(a) == Some(":named"))
        {
            for pair in attributes.windows(2) {
                if sx.sym(pair[0]) == Some(":pattern")
                    && let Some(list) = sx.list(pair[1])
                {
                    patterns.push(list.len());
                    terms.extend_from_slice(list);
                }
            }
            body = t;
        }
        tasks.push(Task::Close(Box::new(Closing {
            at,
            forall,
            vars,
            patterns,
            outer,
        })));
        tasks.extend(terms.iter().rev().map(|&t| Task::Read(t, Goal::Term)));
        tasks.push(Task::Read(body, Goal::Term));
        Ok(())
    }

    #[cfg(feature = "prove")]
    fn close(
        &mut self,
        sx: &Sx<'s>,
        q: Closing,
        values: &mut Vec<(u32, Val)>,
    ) -> Result<Val, Error> {
        self.scope.truncate(q.outer);
        let count: usize = q.patterns.iter().sum();
        let mut terms = values.split_off(values.len() - count).into_iter();
        let Some((_, Val::Bool(body))) = values.pop() else {
            return Err(sx.err(q.at, "a quantified term must be Boolean"));
        };
        let mut patterns = Vec::with_capacity(q.patterns.len());
        for n in q.patterns {
            let list: Result<Vec<_>, _> = (terms.by_ref().take(n))
                .map(|(_, v)| self.term_of(v))
                .collect();
            patterns.push(list?.into());
        }
        self.quantified(q.forall, &q.vars, body, patterns)
    }

    /// Takes the body's value at the last point and reads it at the next, or gives the
    /// quantifier's value after them all.
    fn enumerate(
        &mut self,
        sx: &Sx<'s>,
        mut q: Box<Enumeration<'s>>,
        tasks: &mut Vec<Task<'s>>,
        values: &mut Vec<(u32, Val)>,
    ) -> Result<(), Error> {
        if q.point > 0 {
            self.scope.truncate(q.outer);
            let Some((_, Val::Bool(e))) = values.pop() else {
                return Err(sx.err(q.body, "a quantified term must be Boolean"));
            };
            let op = if q.forall { BinOp::And } else { BinOp::Or };
            q.acc = self.cx.bin(op, q.acc, e)?;
        }
        if q.point == q.total {
            self.readings = q.readings;
            self.replaying = q.replaying;
            values.push((q.at, Val::Bool(q.acc)));
            return Ok(());
        }
        let mut rem = q.point;
        for &(name, bsort) in &q.bound {
            let v = match bsort {
                BoundSort::Free(_) => unreachable!("not enumerated"),
                #[cfg(feature = "prove")]
                BoundSort::Term(sort) => {
                    let count = self.combined_count(sort).expect("enumerated");
                    let v = self.combined_value(sort, rem % count)?;
                    rem /= count;
                    v
                }
                BoundSort::Rm => {
                    let mode = RoundingMode::ALL[(rem % 5) as usize];
                    rem /= 5;
                    Val::Rm(mode)
                }
                BoundSort::Bool => {
                    let bit = rem & 1 != 0;
                    rem >>= 1;
                    Val::Bool(self.cx.bool(bit)?)
                }
                BoundSort::Bv(w) => {
                    let v = self.cx.constant(&BitVec::wrapping_from_u64(w, rem))?;
                    rem >>= u32::from(w.bits());
                    Val::Bv(v)
                }
                BoundSort::Fp(f) => {
                    let w = f.width();
                    let mut v = BitVec::wrapping_from_u64(w, rem);
                    if f.test(crate::fp::FpTest::Nan, &v)? {
                        // All of them are one value.
                        v = f.nan();
                    }
                    rem >>= u32::from(w.bits());
                    Val::Fp(self.cx.constant(&v)?, f)
                }
            };
            self.scope.push(name, Some(v));
        }
        // Names given inside the body are bound at the first point only.
        self.replaying |= q.point > 0;
        q.point += 1;
        let body = q.body;
        tasks.push(Task::Quantifier(q));
        tasks.push(Task::Read(body, Goal::Term));
        Ok(())
    }

    /// Names the value `v` of the term annotated at `id`. Attributes other than `:named` are
    /// read past.
    fn annotated(&mut self, sx: &Sx<'s>, id: u32, v: Val) -> Result<(), Error> {
        // Nested annotations were already bound in postorder on the first read.
        if self.replaying {
            return Ok(());
        }
        let Some([_, term, attrs @ ..]) = sx.list(id) else {
            return Ok(());
        };
        #[cfg(not(feature = "prove"))]
        let _ = term;
        let mut k = 0;
        while k < attrs.len() {
            if sx.sym(attrs[k]) != Some(":named") {
                // An attribute, and its value when the next element is not another keyword.
                let valued = (attrs.get(k + 1))
                    .is_some_and(|&a| !sx.sym(a).is_some_and(|s| s.starts_with(':')));
                k += 1 + usize::from(valued);
                continue;
            }
            let Some(&n) = attrs.get(k + 1) else {
                return Err(sx.err(id, ":named needs a name"));
            };
            let name = sx.name(n)?;
            k += 2;
            #[cfg(feature = "prove")]
            if self.model.is_some() {
                self.label(sx, n, name, *term, v)?;
                continue;
            }
            self.bind_global(sx, n, name, v)?;
            if let Some(e) = v.expr() {
                self.env.out.definitions.push((name.to_string(), e));
            }
        }
        Ok(())
    }

    /// Names a term of a model query. Later commands read the term itself again.
    #[cfg(feature = "prove")]
    fn label(&mut self, sx: &Sx<'s>, at: u32, name: &str, term: u32, v: Val) -> Result<(), Error> {
        if self.taken(name) {
            return Err(sx.err(at, "already declared"));
        }
        // All names of a command share its text. Reading that again numbers its forms as they
        // are numbered here, the command itself last.
        let body = match &self.env.labels.command {
            Some(body) => Rc::clone(body),
            None => {
                let whole = sx.nodes.len() as u32 - 1;
                let body = Rc::new(ParsedBody::parse(sx.text(whole).to_owned())?);
                self.env.labels.command = Some(Rc::clone(&body));
                body
            }
        };
        let id = self.env.fun_id();
        let labels = &mut self.env.labels;
        labels
            .bodies
            .insert(name.to_owned(), Fun::new(id, Vec::new(), None, body, term));
        labels.names.push(name.to_owned());
        labels.calls.insert(id, Box::default(), v);
        Ok(())
    }

    /// `(f a…)` of a declared or defined function.
    pub(super) fn expand(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        if let Some(uf) = self.env.ufs.get(op).cloned() {
            return self.apply_uf(sx, id, AppFunction::Declared(op.to_owned()), &uf, args);
        }
        let Some(fun) = self.env.funs.get(op).cloned() else {
            return Err(Error::Unsupported(format!("the operator {op}")));
        };
        if fun.params.len() != args.len() {
            return Err(sx.err(id, "wrong number of operands"));
        }
        for (&(_, sort), &(a, v)) in fun.params.iter().zip(args) {
            self.check_sort(sx, a, v, sort)?;
        }
        let mut vals = Vec::with_capacity(args.len());
        for (&(_, sort), &(_, v)) in fun.params.iter().zip(args) {
            let v = self.promoted(v, sort)?;
            vals.push(self.shared(v));
        }
        self.call(sx, id, fun, vals.into())
    }

    /// The value of a function at these arguments if it is known. Otherwise asks [`Self::run`]
    /// for the body, and what is returned here only holds the place of its value.
    fn call(&mut self, sx: &Sx<'s>, id: u32, fun: Rc<Fun>, args: Box<[Val]>) -> Result<Val, Error> {
        if let Some(v) = self.calls().get(fun.id, &args) {
            return Ok(v);
        }
        if fun.active.get() {
            return Err(sx.err(
                id,
                "function definitions nested too deeply: a function is defined by itself",
            ));
        }
        self.call = Some(Call { fun, args });
        Ok(Val::Rm(RoundingMode::Rne))
    }

    /// The applications known in this interpretation: values read in a model are of no use
    /// outside the query.
    fn calls(&mut self) -> &mut Calls {
        #[cfg(feature = "prove")]
        if self.model.is_some() {
            return &mut self.env.labels.calls;
        }
        &mut self.env.calls
    }

    /// The first value with the content of `v`.
    fn shared(&mut self, v: Val) -> Val {
        let env = &mut *self.env;
        let shared = &mut env.shared;
        match v {
            Val::Wide(i) => {
                let w = &env.wides[i as usize];
                let key = (w.bits, w.limbs.clone());
                Val::Wide(*shared.wides.entry(key).or_insert(i))
            }
            Val::Real(i) => Val::Real(*shared.reals.entry(env.reals[i as usize]).or_insert(i)),
            Val::WideArray(i, shape) => {
                let key = (shape, env.wide_arrays.terms[i as usize].clone());
                Val::WideArray(*shared.wide_arrays.entry(key).or_insert(i), shape)
            }
            #[cfg(feature = "prove")]
            Val::Arithmetic(i) | Val::Abstract(i, _) => {
                let theory = env.arithmetic.as_ref().expect("arithmetic");
                let i = shared.arithmetic.first(theory, i);
                match v {
                    Val::Abstract(_, sort) => Val::Abstract(i, sort),
                    _ => Val::Arithmetic(i),
                }
            }
            _ => v,
        }
    }

    /// A value where one of `sort` is expected: an integer as the real it is.
    fn promoted(&mut self, v: Val, sort: Sort) -> Result<Val, Error> {
        #[cfg(feature = "prove")]
        return self.promote_parameter(v, sort);
        #[cfg(not(feature = "prove"))]
        {
            let _ = sort;
            Ok(v)
        }
    }
}

/// The last value, which a part of an assertion left.
fn formula(values: &mut Vec<(u32, Val)>) -> (u32, Expr) {
    match values.pop() {
        Some((at, Val::Bool(e))) => (at, e),
        _ => unreachable!("the parts of an assertion are Boolean"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forgotten_applications_are_read_again() {
        let mut calls = Calls::default();
        let args = |k| -> Box<[Val]> { Box::new([Val::Wide(k)]) };
        for k in 0..100 {
            calls.insert(k % 3, args(k), Val::Real(k));
        }
        calls.truncate(40);
        for k in 0..100 {
            let want = (k < 40).then_some(Val::Real(k));
            assert_eq!(calls.get(k % 3, &args(k)), want);
            assert_eq!(calls.get(k % 3 + 1, &args(k)), None);
        }
        calls.insert(7, args(3), Val::Real(3));
        assert_eq!(calls.get(7, &args(3)), Some(Val::Real(3)));
        calls.truncate(0);
        assert_eq!(calls.get(0, &args(0)), None);
    }
}
