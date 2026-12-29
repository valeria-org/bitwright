//! One search for all theories. The SAT solver assigns the atoms of formulas and
//! words. Equality classes and linear bounds follow its trail step by step. A
//! complete assignment both accept goes to the remaining theories, which either add
//! lemmas about it or leave a model.

use std::cell::Cell;

use super::agenda::{Agenda, Duty, Step};
use super::big::{Int, Rat};
use super::graph::{FALSE, Graph, Implied, NONE, Reason, Symbol, TRUE};
use super::simplex::{Delta, Simplex, Why};
use super::sorts::Sorts;
use super::terms::{Atom, Id, Leaf, Op, Sort, Store, Term};
use super::{Budget, Stop};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::prove::aig::{self, Aig, Cnf, L};
use crate::prove::blast::Bits;
use crate::prove::lazy;
use crate::prove::sat::{self, Follow, Lit, Next, Style};
use crate::prove::{Blaster, Limits, Unknown};
use crate::{BinOp, BitVec, CmpOpExt, Context, Expr, UnOp};

/// Numbers of the functions every session has. Declared ones follow.
pub(super) const SELECT: Symbol = Symbol::Function(0);
pub(super) const STORE: Symbol = Symbol::Function(1);
/// The first of the string operators, by their place in [`Engine::text_operators`].
const TEXT: u32 = 16;
/// Sums with at most this many terms pass bounds on.
const SHORT: usize = 8;
/// Assignments given up before a check is.
const PASSES: u32 = 64;
/// The first declared function.
pub(super) const FIRST: u32 = 1 << 16;

/// How the search goes about it.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Way {
    /// The SAT solver decides everything in its own order, rather than what the assertions
    /// still need.
    pub(super) own: bool,
    /// Matches every term there is, not only those the assignment rests on.
    pub(super) every: bool,
    /// Adds all instances of an age, not only those that are false now, and before it is
    /// settled which numbers are equal.
    pub(super) eager: bool,
    /// Every function with a definition is replaced by it, also where other quantifiers
    /// speak of it.
    pub(super) defined: bool,
    /// Formulas that give a function by recursion are what it is in a model, and instances of
    /// all formulas come from models only. Else each would call for the next, and there would
    /// be no model.
    pub(super) ruled: bool,
    /// Instances do not wait for all that can be said of products, which may have no end either.
    pub(super) hasty: bool,
    /// Rules are supposed that values of functions suggest.
    pub(super) guessed: bool,
}

/// What happens in the theories when a literal becomes true.
#[derive(Clone)]
enum Event {
    Bound {
        column: u32,
        upper: bool,
        value: Delta,
    },
    Equal(u32),
    Differ(u32),
    Holds(u32, bool),
}

/// A formula valid in the theories, given that some literals of the search hold.
pub(super) struct Lemma {
    pub(super) any: Vec<Expr>,
    pub(super) unless: Vec<Lit>,
}

/// What the theories make of a complete assignment.
#[derive(Default)]
pub(super) struct Round {
    pub(super) lemmas: Vec<Lemma>,
    /// Formulas to decide, true first.
    pub(super) prefer: Vec<Expr>,
    /// Values to try before anything else is decided: the lemmas could settle them the other
    /// way by the numbers of now.
    pub(super) attempts: Vec<Expr>,
    /// Lists of formulas, one of each to be assumed from now on: the first as long as nothing
    /// speaks against it, then the next.
    pub(super) wishes: Vec<Vec<Expr>>,
}

impl Round {
    pub(super) fn is_empty(&self) -> bool {
        self.lemmas.is_empty()
            && self.prefer.is_empty()
            && self.attempts.is_empty()
            && self.wishes.is_empty()
    }

    pub(super) fn lemma(&mut self, any: Vec<Expr>) {
        self.lemmas.push(Lemma {
            any,
            unless: Vec::new(),
        });
    }
}

/// What a column of the simplex stands for.
#[derive(Clone, Copy)]
pub(super) enum Column {
    Term(Id),
    Row(u32),
}

/// The literal of an expression, if anybody wanted to know.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Asked {
    Never,
    None,
    Some(Lit),
}

pub(super) enum Outcome {
    /// Which of the literals asked for contradict the formulas.
    Unsat(Vec<usize>),
    Sat(Box<super::model::Model>),
}

type Circuit = (Aig, IdMap<u32, Bits>, Vec<(u32, Bits)>);

pub(super) struct Engine<'a, 'w> {
    pub(super) cx: &'a mut Context,
    pub(super) store: &'a mut Store,
    pub(super) sorts: &'a mut Sorts,
    pub(super) budget: Budget<'w>,
    pub(super) limits: (usize, u64),
    circuit: Circuit,
    cnf: Cnf,
    /// The literals of expressions, as far as they were asked for.
    lits: Vec<Cell<Asked>>,
    /// Wide products and divisions that are not in the circuit yet.
    records: lazy::Records,
    sat: sat::Solver,
    top: Lit,
    pub(super) graph: Graph,
    pub(super) simplex: Simplex,
    nodes: Vec<u32>,
    /// The term of each node.
    pub(super) terms: Vec<Id>,
    /// Expression nodes whose leaves are known here.
    seen: IdSet<u32>,
    exprs: Vec<Expr>,
    fresh: Vec<Id>,
    /// Formulas that say what a term is. They matter whenever the term does.
    pub(super) definitions: IdMap<Id, Vec<Expr>>,
    columns: IdMap<Id, u32>,
    rows: IdMap<u32, u32>,
    pub(super) owners: Vec<Column>,
    /// Bounds on each row, by strength, with their literals.
    ladders: IdMap<u32, Vec<(Rat, bool, Lit)>>,
    /// Sums as their rows define them: the variable of each, and its terms.
    sums: Vec<(u32, Vec<(u32, Rat)>)>,
    /// The sums each column occurs in, or stands for.
    uses: Vec<Vec<u32>>,
    /// The row whose ladder bounds a column.
    laddered: IdMap<u32, u32>,
    /// Literals that follow from bounds, with those bounds.
    forced: Vec<(Lit, Vec<Why>)>,
    /// Equalities of words the script compares whose sides are not both nodes yet.
    loose: Vec<(Id, Id, Expr)>,
    /// How many equalities of the store have been looked at since they were made.
    taken: usize,
    /// Those whose literal the graph knows.
    tied: IdSet<u32>,
    watches: Vec<Vec<Event>>,
    assigned: Vec<u8>,
    trail: Vec<Lit>,
    marks: Vec<(usize, usize)>,
    /// Literals the theories asked to decide.
    preferred: Vec<(Lit, u32)>,
    /// How many of them, at the end, are the attempts of the last round.
    attempts: usize,
    /// What is assumed only as long as nothing speaks against it.
    wishes: Vec<std::vec::IntoIter<Lit>>,
    pub(super) agenda: Agenda,
    /// How often each factor of a product had a value tried.
    pub(super) tries: IdMap<Id, u32>,
    /// Rounds in a row that were about products while instances waited.
    pub(super) waited: u32,
    pub(super) patience: super::reals::Patience,
    /// The literals of each lemma, with the formulas of those that have one.
    pub(super) lemmas: Vec<Vec<(Lit, Option<u32>)>>,
    /// Every formula is about atoms of the theories, none about bits.
    logical: bool,
    /// The row and value that make two numeric nodes equal.
    unions: IdMap<(u32, u32), Option<(u32, Rat)>>,
    pub(super) extended: IdSet<u32>,
    /// Truth of each circuit node in the last complete assignment.
    truth: Vec<bool>,
    pub(super) roots: Vec<Expr>,
    pub(super) rounds: u32,
    /// Assignments given up without a proof that they are wrong.
    passed: u32,
    text_operators: Vec<super::terms::TextOp>,
    pub(super) instances: super::instances::Instances,
    pub(super) way: Way,
    pub(super) recursion: super::rules::Recursion,
    pub(super) interest: super::interest::Interest,
    /// Asked by another search, about one of its models.
    pub(super) inner: bool,
    /// Elements of uninterpreted sorts that formulas may name, so that every model has them.
    pub(super) elements: std::collections::HashMap<Sort, u32>,
    epsilon: Rat,
}

/// What the equality graph knows a term's operator as, if the term is of interest for more
/// than being equal to others there.
pub(super) fn symbol_of(store: &Store, t: Id) -> Option<Symbol> {
    let term = store.get(t);
    Some(match term.op {
        Op::Apply(f) => Symbol::Function(FIRST + f),
        Op::Select => SELECT,
        Op::Store => STORE,
        Op::Fill => Symbol::Fill(term.sort),
        Op::FloatValue => Symbol::FloatValue(store.sort(term.args[0])),
        Op::Round => Symbol::Round(term.sort),
        Op::Construct(c) => Symbol::Construct(c),
        Op::Field(c, i) => Symbol::Field(c, i),
        Op::Product if term.args.len() == 2 => Symbol::Times,
        Op::Quotient | Op::Divide if store.as_number(term.args[1]).is_none() => Symbol::Over,
        _ => return None,
    })
}

impl<'a, 'w> Engine<'a, 'w> {
    pub(super) fn new(
        cx: &'a mut Context,
        store: &'a mut Store,
        sorts: &'a mut Sorts,
        words: &[(Expr, Expr, Expr)],
        budget: Budget<'w>,
        limits: (usize, u64),
    ) -> Self {
        let mut sat = sat::Solver::new();
        let top = Lit::pos(sat.new_var());
        sat.add_clause(&[top]);
        let circuit = (Aig::new(), IdMap::default(), Vec::new());
        let truths = [true, false].map(|v| {
            let e = cx.bool(v).expect("a constant");
            store.word(e, Sort::Bool)
        });
        let mut nodes = vec![NONE; store.terms.len()];
        nodes[truths[0] as usize] = TRUE;
        nodes[truths[1] as usize] = FALSE;
        let store_equalities = store.equalities.len();
        let elements = sorts.elements.clone();
        // Words compared in the script are terms only where something else needs them.
        let mut loose = Vec::new();
        for &(a, b, e) in words {
            for x in store.terms_of_word(a) {
                let alike = |&y: &Id| store.sort(y) == store.sort(x);
                loose.extend(store.terms_of_word(b).find(alike).map(|y| (x, y, e)));
            }
        }
        Self {
            cx,
            store,
            sorts,
            budget,
            limits,
            circuit,
            cnf: Cnf::empty(false),
            lits: Vec::new(),
            records: lazy::Records::new(lazy::Floor::SEARCH),
            sat,
            top,
            graph: Graph::new(),
            simplex: Simplex::default(),
            nodes,
            terms: truths.to_vec(),
            seen: IdSet::default(),
            exprs: Vec::new(),
            fresh: Vec::new(),
            definitions: IdMap::default(),
            columns: IdMap::default(),
            rows: IdMap::default(),
            owners: Vec::new(),
            ladders: IdMap::default(),
            sums: Vec::new(),
            uses: Vec::new(),
            laddered: IdMap::default(),
            forced: Vec::new(),
            loose,
            // (Those there are already are found by their terms.)
            taken: store_equalities,
            tied: IdSet::default(),
            watches: Vec::new(),
            assigned: Vec::new(),
            trail: Vec::new(),
            marks: Vec::new(),
            preferred: Vec::new(),
            attempts: 0,
            wishes: Vec::new(),
            agenda: Agenda::default(),
            tries: IdMap::default(),
            waited: 0,
            patience: super::reals::Patience::default(),
            lemmas: Vec::new(),
            logical: true,
            unions: IdMap::default(),
            extended: IdSet::default(),
            truth: Vec::new(),
            roots: Vec::new(),
            rounds: 0,
            passed: 0,
            text_operators: Vec::new(),
            instances: super::instances::Instances::default(),
            way: Way::default(),
            recursion: super::rules::Recursion::default(),
            interest: super::interest::Interest::default(),
            inner: false,
            elements,
            epsilon: Rat::ONE,
        }
    }

    pub(super) fn node(&self, t: Id) -> Option<u32> {
        let &n = self.nodes.get(t as usize)?;
        (n != NONE).then_some(n)
    }

    /// The term of a node other than a test.
    pub(super) fn term(&self, n: u32) -> Id {
        self.terms[n as usize]
    }

    /// Tells the wide products and divisions the assertions read what an assignment gets
    /// wrong about them. Whether there was anything.
    fn refine_records(&mut self, model: &[bool]) -> Result<bool, Stop> {
        if self.records.is_empty() {
            return Ok(false);
        }
        let read: Vec<L> = (self.circuit.1.iter())
            .filter(|(e, _)| self.seen.contains(e))
            .flat_map(|(_, bits)| bits.iter().copied())
            .collect();
        let which = self.records.read_by(&self.circuit.0, read);
        let before = self.circuit.0.len();
        let told = (self.records)
            .refine(
                &mut self.circuit.0,
                &mut self.cnf,
                &mut self.sat,
                model,
                &which,
                self.limits.0,
            )
            .map_err(Stop)?;
        self.budget
            .charge(self.circuit.0.len() - before + which.len())?;
        Ok(told > 0)
    }

    /// The bits of an expression, each with a variable of the search.
    fn bits(&mut self, e: Expr) -> Result<Bits, Stop> {
        let (graph, bits, symbols) = std::mem::take(&mut self.circuit);
        let cap = self.limits.0;
        let before = graph.len();
        let mut b = Blaster::resume(
            self.cx,
            graph,
            bits,
            symbols,
            Vec::new(),
            Default::default(),
            cap,
        );
        let made = self.records.len() as u32;
        let floor = lazy::Floor::SEARCH;
        b.records = Some(std::mem::replace(
            &mut self.records,
            lazy::Records::new(floor),
        ));
        let out = b.blast(e.index());
        let nodes = b.g.len();
        self.records = b.records.take().expect("as given");
        let (graph, bits, symbols, ..) = b.into_parts();
        self.circuit = (graph, bits, symbols);
        self.budget.charge(nodes - before + 1)?;
        let Ok(out) = out else {
            return Err(Stop(Unknown::TooLarge { nodes }));
        };
        let mut roots = out.clone();
        self.records
            .operands(made..self.records.len() as u32, &mut roots);
        self.cnf
            .extend(&self.circuit.0, &roots, &mut self.sat, false);
        Ok(out)
    }

    /// The literal of a formula. Its leaves join the theories at the next chance.
    pub(super) fn literal(&mut self, e: Expr) -> Result<Lit, Stop> {
        self.exprs.push(e);
        let bit = self.bits(e)?[0];
        Ok(self.lit(bit))
    }

    fn lit(&self, bit: L) -> Lit {
        match bit {
            aig::TRUE => self.top,
            aig::FALSE => !self.top,
            _ => self.cnf.lit(bit),
        }
    }

    fn watch(&mut self, l: Lit, event: Event) {
        let at = l.0 as usize;
        if self.watches.len() <= at {
            self.watches.resize_with(at + 1, Vec::new);
        }
        self.watches[at].push(event);
    }

    /// Makes a term and all it contains nodes of the equality graph.
    pub(super) fn need(&mut self, id: Id) -> Result<u32, Stop> {
        self.nodes.resize(self.store.terms.len(), NONE);
        let mut stack = vec![(id, false)];
        while let Some((t, ready)) = stack.pop() {
            if self.nodes[t as usize] != NONE {
                continue;
            }
            if ready {
                self.enter(t)?;
                continue;
            }
            stack.push((t, true));
            let Term { op, args, .. } = self.store.get(t);
            // What a quantified formula mentions concerns only its instances.
            if matches!(op, Op::Forall(_)) {
                continue;
            }
            let nodes = &self.nodes;
            stack
                .extend((args.iter().filter(|&&a| nodes[a as usize] == NONE)).map(|&a| (a, false)));
        }
        Ok(self.nodes[id as usize])
    }

    fn enter(&mut self, t: Id) -> Result<(), Stop> {
        self.budget.charge(4)?;
        self.inherit_age(t);
        let term = self.store.get(t).clone();
        let sort = term.sort;
        debug_assert!(!matches!(term.op, Op::Bound(_)), "a variable by itself");
        let symbol = match term.op {
            Op::Word(e) => match self.cx.as_const(e)? {
                Some(_) => Symbol::Value,
                None => {
                    self.exprs.push(e);
                    Symbol::Leaf
                }
            },
            Op::Number(_) | Op::Letters(_) | Op::Abstract(_) => Symbol::Value,
            Op::Text(op) if sort != Sort::Language => {
                let known = self.text_operators.iter().position(|&o| o == op);
                Symbol::Function(
                    TEXT + known.unwrap_or_else(|| {
                        self.text_operators.push(op);
                        self.text_operators.len() - 1
                    }) as u32,
                )
            }
            _ => symbol_of(self.store, t).unwrap_or(Symbol::Leaf),
        };
        let args: Vec<_> = match symbol {
            Symbol::Leaf | Symbol::Value => Vec::new(),
            _ => term.args.iter().map(|&a| self.nodes[a as usize]).collect(),
        };
        let n = self.graph.add(symbol, &args);
        self.nodes[t as usize] = n;
        debug_assert_eq!(self.terms.len(), n as usize);
        self.terms.push(t);
        if sort == Sort::Bool {
            let e = self.store.expr(self.cx, t)?;
            let l = self.literal(e)?;
            self.graph.observe(n, l);
            self.watch(l, Event::Holds(n, true));
            self.watch(!l, Event::Holds(n, false));
        } else if sort.is_word() {
            let e = self.store.expr(self.cx, t)?;
            // What an expression contains has yet to be looked at.
            if !matches!(term.op, Op::Word(_)) {
                self.seen.insert(e.index());
            }
            self.bits(e)?;
        } else if sort.is_number() && !matches!(term.op, Op::Number(_) | Op::Sum(..)) {
            let c = self.simplex.add_var(sort == Sort::Int);
            self.owners.push(Column::Term(t));
            self.columns.insert(t, c);
        }
        self.fresh.push(t);
        Ok(())
    }

    /// The simplex variable of a row.
    fn column(&mut self, row: u32) -> Result<u32, Stop> {
        if let Some(&c) = self.rows.get(&row) {
            return Ok(c);
        }
        let terms = self.store.rows[row as usize].terms.clone();
        let mut sum = Vec::with_capacity(terms.len());
        for (t, k) in &terms {
            if !self.columns.contains_key(t) {
                self.need(*t)?;
            }
            sum.push((self.columns[t], k.clone()));
        }
        sum.sort_unstable_by_key(|t| t.0);
        let c = match &*sum {
            [(c, k)] if k.is_one() => *c,
            _ => {
                self.budget.charge(sum.len())?;
                self.owners.push(Column::Row(row));
                let c = self.simplex.add_row(&sum);
                if sum.len() <= SHORT {
                    let i = self.sums.len() as u32;
                    self.uses.resize_with(self.owners.len(), Vec::new);
                    self.uses[c as usize].push(i);
                    for (t, _) in &sum {
                        self.uses[*t as usize].push(i);
                    }
                    self.sums.push((c, sum));
                }
                c
            }
        };
        self.rows.insert(row, c);
        self.laddered.insert(c, row);
        Ok(c)
    }

    /// Adds a formula that always holds.
    pub(super) fn assert(&mut self, e: Expr) -> Result<(), Stop> {
        #[cfg(test)]
        self.audit("a root or definition", &[e], &[]);
        let l = self.literal(e)?;
        self.sat.add_clause(&[l]);
        Ok(())
    }

    pub(super) fn define(&mut self, t: Id, e: Expr) -> Result<(), Stop> {
        self.definitions.entry(t).or_default().push(e);
        self.assert(e)
    }

    /// Ties the literal of an equality to its two nodes.
    fn tie(&mut self, a: Id, b: Id, e: Expr) -> Result<(), Stop> {
        debug_assert_eq!(self.store.sort(a), self.store.sort(b));
        let (x, y) = (self.nodes[a as usize], self.nodes[b as usize]);
        if x == y {
            return Ok(());
        }
        if let Some(v) = self.cx.as_const(e)? {
            if !v.is_zero() {
                self.graph.unite(x, y);
            }
            return Ok(());
        }
        let l = self.literal(e)?;
        let eq = self.graph.equality(x, y, l);
        self.watch(l, Event::Equal(eq));
        self.watch(!l, Event::Differ(eq));
        Ok(())
    }

    fn observe(&mut self, i: u32) -> Result<(), Stop> {
        let (atom, e) = self.store.atoms[i as usize].clone();
        match atom {
            Atom::Below { row, bound, strict } => {
                let l = self.literal(e)?;
                let column = self.column(row)?;
                let int = self.store.rows[row as usize].int;
                let (above, over) = if int {
                    (bound.add(&Rat::ONE), Rat::ZERO)
                } else {
                    (bound.clone(), if strict { Rat::ZERO } else { Rat::ONE })
                };
                let under = if strict { Rat::MINUS_ONE } else { Rat::ZERO };
                let value = Delta {
                    a: bound.clone(),
                    b: under,
                };
                let upper = Event::Bound {
                    column,
                    upper: true,
                    value,
                };
                let lower = Event::Bound {
                    column,
                    upper: false,
                    value: Delta { a: above, b: over },
                };
                self.watch(l, upper);
                self.watch(!l, lower);
                // A bound implies the next weaker one on the same row.
                let ladder = self.ladders.entry(row).or_default();
                let at = ladder.partition_point(|(b, s, _)| (b, !s) < (&bound, !strict));
                let below = at.checked_sub(1).map(|i| ladder[i].2);
                let next = ladder.get(at).map(|r| r.2);
                ladder.insert(at, (bound, strict, l));
                if let Some(p) = below {
                    self.sat.add_clause(&[!p, l]);
                }
                if let Some(n) = next {
                    self.sat.add_clause(&[!l, n]);
                }
            }
            Atom::Same(a, b) => {
                self.need(a)?;
                self.need(b)?;
                self.tie(a, b, e)?;
            }
            Atom::Test(c, t) => {
                let x = self.need(t)?;
                let l = self.literal(e)?;
                let n = self.graph.add(Symbol::Test(c), &[x]);
                self.terms.push(NONE);
                self.graph.observe(n, l);
                self.watch(l, Event::Holds(n, true));
                self.watch(!l, Event::Holds(n, false));
                let shape = self.rebuilt(c, t)?;
                let not = self.cx.un(UnOp::Not, e)?;
                let e = self.cx.bin(BinOp::Or, not, shape)?;
                self.define(t, e)?;
            }
            Atom::Truth(t) => {
                self.need(t)?;
            }
        }
        Ok(())
    }

    /// That `t` is constructor `c` of its own fields.
    pub(super) fn rebuilt(&mut self, c: u32, t: Id) -> Result<Expr, Stop> {
        let made = &self.sorts.constructors[c as usize];
        let sort = Sort::Data(made.data);
        let fields: Vec<_> = made.fields.iter().map(|f| f.1).collect();
        let args: Vec<_> = (fields.iter().enumerate())
            .map(|(i, &s)| self.store.add(Op::Field(c, i as u32), &[t], s))
            .collect();
        let whole = self.store.add(Op::Construct(c), &args, sort);
        Ok(self.store.same(self.cx, t, whole)?)
    }

    fn compare(&mut self, a: Id, b: Id, strict: bool) -> Result<Expr, Stop> {
        Ok(self.store.compare(self.cx, a, b, strict)?)
    }

    fn both(&mut self, a: Expr, b: Expr) -> Result<Expr, Stop> {
        Ok(self.cx.bin(BinOp::And, a, b)?)
    }

    pub(super) fn implies(&mut self, a: Expr, b: Expr) -> Result<Expr, Stop> {
        let a = self.cx.un(UnOp::Not, a)?;
        Ok(self.cx.bin(BinOp::Or, a, b)?)
    }

    /// `0 <= x - whole` and `x - whole < size`.
    fn remainder(&mut self, x: Id, whole: Id, size: Id) -> Result<Expr, Stop> {
        let sort = self.store.sort(x);
        let r = (self.store).sum(&[(x, Rat::ONE), (whole, Rat::MINUS_ONE)], Rat::ZERO, sort);
        let zero = self.store.number(Rat::ZERO, sort);
        let (low, high) = (self.compare(zero, r, false)?, self.compare(r, size, true)?);
        self.both(low, high)
    }

    /// Adds what a term's operator says about it.
    fn explain_term(&mut self, t: Id) -> Result<(), Stop> {
        let term = self.store.get(t).clone();
        match (&term.op, &*term.args) {
            (Op::If(c), &[a, b]) => {
                if term.sort == Sort::Text {
                    self.define_string(t)?;
                }
                let (x, y) = (
                    self.store.plainly_same(self.cx, t, a)?,
                    self.store.plainly_same(self.cx, t, b)?,
                );
                let e = self.cx.select(*c, x, y)?;
                self.define(t, e)?;
            }
            (Op::Quotient, &[x, y]) => {
                let zero = self.store.number(Rat::ZERO, Sort::Int);
                if let Some(k) = self.store.as_number(y).cloned() {
                    let whole = self.store.scale(t, k);
                    let e = self.remainder(x, whole, y)?;
                    return self.define(t, e);
                }
                let whole = self.store.product(y, t, Sort::Int);
                let minus = self.store.scale(y, Rat::MINUS_ONE);
                for (size, positive) in [(y, true), (minus, false)] {
                    let c = if positive {
                        self.compare(zero, y, true)?
                    } else {
                        self.compare(y, zero, true)?
                    };
                    let e = self.remainder(x, whole, size)?;
                    let e = self.implies(c, e)?;
                    self.define(t, e)?;
                }
            }
            (Op::Divide, &[x, y]) => {
                let zero = self.store.number(Rat::ZERO, Sort::Real);
                let p = self.store.product(y, t, Sort::Real);
                let open = self.store.same(self.cx, y, zero)?;
                let e = self.store.same(self.cx, p, x)?;
                let e = self.cx.bin(BinOp::Or, open, e)?;
                self.define(t, e)?;
            }
            (Op::Floor, &[x]) => {
                let (whole, one) = (self.store.real(t), self.store.number(Rat::ONE, Sort::Real));
                let e = self.remainder(x, whole, one)?;
                self.define(t, e)?;
            }
            (&Op::FromWord(signed), &[w]) => {
                let e = self.store.expr(self.cx, w)?;
                let width = self.cx.width(e)?.bits();
                let mut items = Vec::with_capacity(width.into());
                for i in 0..width {
                    let bit = self.cx.extract(e, i, crate::Width::W1)?;
                    let one = self.store.number(Rat::ONE, Sort::Int);
                    let zero = self.store.number(Rat::ZERO, Sort::Int);
                    let digit = self.store.choose(self.cx, bit, one, zero)?;
                    let mut weight = Rat::from(Int::power_of_two(i.into()));
                    if signed && i + 1 == width {
                        weight = weight.neg();
                    }
                    items.push((digit, weight));
                }
                let sum = self.store.sum(&items, Rat::ZERO, Sort::Int);
                let e = self.store.same(self.cx, t, sum)?;
                self.define(t, e)?;
            }
            (Op::Round, _) => {
                let Sort::Float(f) = term.sort else {
                    unreachable!("a float")
                };
                let x = self.store.expr(self.cx, t)?;
                let nan = self.cx.fp_test(f, crate::fp::FpTest::Nan, x)?;
                let e = self.cx.un(UnOp::Not, nan)?;
                self.define(t, e)?;
            }
            (Op::ToWord, &[x]) => {
                let width = term.sort.width().expect("a word").bits();
                let n = self.store.add(Op::FromWord(false), &[t], Sort::Int);
                let size = self
                    .store
                    .number(Int::power_of_two(width.into()).into(), Sort::Int);
                let q = self.store.add(Op::Quotient, &[x, size], Sort::Int);
                let size = Rat::from(Int::power_of_two(width.into()));
                let items = [(x, Rat::ONE), (q, size.neg())];
                let r = self.store.sum(&items, Rat::ZERO, Sort::Int);
                let e = self.store.same(self.cx, n, r)?;
                self.define(t, e)?;
            }
            _ if term.sort == Sort::Text => self.define_string(t)?,
            (&Op::Text(op), args) => self.define_text(t, op, args)?,
            _ => {}
        }
        // A word another theory yields is no expression that could promise this.
        if !matches!(term.op, Op::Word(_)) {
            match term.sort {
                Sort::Float(f) => {
                    let x = self.store.expr(self.cx, t)?;
                    let e = self.cx.fp_one_nan(f, x)?;
                    self.define(t, e)?;
                }
                Sort::Rounding => {
                    let x = self.store.expr(self.cx, t)?;
                    let five = BitVec::wrapping_from_u64(self.cx.width(x)?, 5);
                    let five = self.cx.constant(&five)?;
                    let e = self.cx.cmp(CmpOpExt::Ult, x, five)?;
                    self.define(t, e)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Takes back the assignment and brings in everything new.
    fn settle(&mut self) -> Result<(), Stop> {
        self.graph.backtrack(0);
        self.simplex.backtrack(0);
        self.trail.clear();
        self.marks.clear();
        self.assigned.iter_mut().for_each(|v| *v = 0);
        loop {
            if let Some(e) = self.exprs.pop() {
                let seen = &self.seen;
                let new =
                    (self.cx).post_order_ids_pruned(&[e.index()], |e| seen.contains(&e.index()));
                self.budget.charge(new.len() + 1)?;
                for i in new {
                    self.logical &= self.is_logical(i);
                    self.seen.insert(i);
                    match self.store.leaves.get(&i) {
                        Some(&Leaf::Atom(a)) => self.observe(a)?,
                        Some(&Leaf::Term(t)) => {
                            self.need(t)?;
                        }
                        None => {}
                    }
                }
            } else if let Some(t) = self.fresh.pop() {
                self.explain_term(t)?;
                let count = self.store.equalities_of.get(&t).map_or(0, Vec::len);
                self.budget.charge(count)?;
                for k in 0..count {
                    self.equate(self.store.equalities_of[&t][k])?;
                }
            } else if self.taken < self.store.equalities.len() {
                self.taken += 1;
                self.equate(self.taken as u32 - 1)?;
            } else {
                let mut rest = Vec::new();
                for (a, b, e) in std::mem::take(&mut self.loose) {
                    if self.node(a).is_some() && self.node(b).is_some() {
                        self.tie(a, b, e)?;
                    } else {
                        rest.push((a, b, e));
                    }
                }
                self.loose = rest;
                if self.exprs.is_empty() && self.fresh.is_empty() {
                    break;
                }
            }
        }
        self.graph.backtrack(0);
        // What has a literal keeps it, and what has none can have got one.
        for slot in &self.lits {
            if slot.get() == Asked::None {
                slot.set(Asked::Never);
            }
        }
        self.lits.resize(self.cx.len(), Cell::new(Asked::Never));
        Ok(())
    }

    /// Ties an equality of the store to the graph if both its terms matter.
    fn equate(&mut self, i: u32) -> Result<(), Stop> {
        let (a, b, e) = self.store.equalities[i as usize];
        let known = [a, b].map(|t| self.node(t).is_some());
        // A number is worth a node where something equals it, which leads here again.
        for (known, other) in [(known[0], b), (known[1], a)] {
            if known && matches!(self.store.get(other).op, Op::Number(_)) {
                self.need(other)?;
            }
        }
        if known == [true; 2] && self.tied.insert(i) {
            self.tie(a, b, e)?;
        }
        Ok(())
    }

    pub(super) fn trail_length(&self) -> usize {
        self.trail.len()
    }

    /// The expressions that have a circuit.
    #[cfg(test)]
    pub(super) fn bits_of(&self) -> impl Iterator<Item = u32> {
        self.circuit.1.keys().copied()
    }

    /// The literal of an expression that has one.
    pub(super) fn known_literal(&self, e: u32) -> Option<Lit> {
        let slot = self.lits.get(e as usize);
        match slot.map(Cell::get) {
            Some(Asked::Some(l)) => return Some(l),
            Some(Asked::None) => return None,
            _ => {}
        }
        let found = (self.circuit.1.get(&e)).and_then(|bits| match bits[0] {
            aig::TRUE => Some(self.top),
            aig::FALSE => Some(!self.top),
            bit => self.cnf.mapped_lit(bit),
        });
        if let Some(slot) = slot {
            slot.set(found.map_or(Asked::None, Asked::Some));
        }
        found
    }

    /// The value the search has given an expression.
    pub(super) fn value_in_search(&self, e: u32) -> Option<BitVec> {
        if let Some(v) = self.cx.const_val(e) {
            return Some(v);
        }
        if self.cx.wid(e) == 1 {
            let l = self.known_literal(e)?;
            return self.value(l).map(BitVec::from_bool);
        }
        (self.circuit.1.contains_key(&e)).then(|| self.word_value(self.cx.handle(e)))
    }

    /// Whether a comparison holds for the numbers the simplex has now.
    pub(super) fn leaning(&self, l: Lit) -> Option<bool> {
        self.watches
            .get(l.0 as usize)?
            .iter()
            .find_map(|e| match e {
                Event::Bound {
                    column,
                    upper,
                    value,
                } => {
                    let x = self.simplex.recent(*column);
                    Some(if *upper { x <= value } else { x >= value })
                }
                _ => None,
            })
    }

    /// Whether the search has assigned this formula false.
    pub(super) fn denied_already(&self, e: Expr) -> bool {
        self.assigned_already(e) == Some(false)
    }

    /// What the search has assigned this formula.
    pub(super) fn assigned_already(&self, e: Expr) -> Option<bool> {
        self.known_literal(e.index()).and_then(|l| self.value(l))
    }

    pub(super) fn value(&self, l: Lit) -> Option<bool> {
        match self.assigned.get(l.var() as usize) {
            Some(1) => Some(!l.is_neg()),
            Some(2) => Some(l.is_neg()),
            _ => None,
        }
    }

    pub(super) fn reasons(&mut self, whys: &[Why]) -> Vec<Lit> {
        let mut lits = Vec::new();
        let mut pairs = Vec::new();
        for w in whys {
            match *w {
                Why::Lit(l) => lits.push(l),
                Why::Same(a, b) => pairs.push((a, b)),
            }
        }
        if !pairs.is_empty() {
            lits.extend(self.graph.explain(&pairs));
        }
        lits.sort_unstable();
        lits.dedup();
        lits
    }

    /// Performs merges and hands new equalities of numbers to the simplex.
    fn close(&mut self) -> Result<Option<Vec<Lit>>, Stop> {
        let conflict = self.graph.propagate();
        let explained = std::mem::take(&mut self.graph.work);
        self.budget
            .charge(1 + 4 * self.graph.merged.len() + explained)?;
        if conflict.is_some() {
            return Ok(conflict);
        }
        for (a, b) in std::mem::take(&mut self.graph.merged) {
            let (s, t) = (self.terms[a as usize], self.terms[b as usize]);
            if s == NONE || t == NONE || !self.store.sort(s).is_number() {
                continue;
            }
            let union = match self.unions.get(&(a, b)) {
                Some(u) => u.clone(),
                None => {
                    let u = match self.store.difference(s, t) {
                        // Numerals are equal nodes only if they are the same.
                        None => None,
                        Some((row, value)) => Some((self.column(row)?, value)),
                    };
                    self.unions.insert((a, b), u.clone());
                    u
                }
            };
            let Some((column, value)) = union else {
                return Ok(Some(self.graph.explain(&[(a, b)])));
            };
            if self.simplex.is_int(column) && !value.is_int() {
                return Ok(Some(self.graph.explain(&[(a, b)])));
            }
            for upper in [false, true] {
                let (v, why) = (Delta::from(value.clone()), Why::Same(a, b));
                if let Some(w) = (self.simplex).assert(column, upper, &v, why, &mut self.budget)? {
                    return Ok(Some(self.reasons(&w)));
                }
            }
        }
        Ok(None)
    }

    fn follow(&mut self, l: Lit) -> Result<Option<Vec<Lit>>, Stop> {
        let Some(events) = self.watches.get_mut(l.0 as usize) else {
            return self.close();
        };
        // (Nothing watches the literal meanwhile.)
        let events = std::mem::take(events);
        let refuted = self.happen(l, &events);
        self.watches[l.0 as usize] = events;
        match refuted? {
            None => self.close(),
            refuted => Ok(refuted),
        }
    }

    fn happen(&mut self, l: Lit, events: &[Event]) -> Result<Option<Vec<Lit>>, Stop> {
        for e in events {
            match *e {
                Event::Bound {
                    column,
                    upper,
                    ref value,
                } => {
                    let why = Why::Lit(l);
                    let w = (self.simplex).assert(column, upper, value, why, &mut self.budget)?;
                    if let Some(w) = w {
                        return Ok(Some(self.reasons(&w)));
                    }
                }
                Event::Equal(e) => self.graph.assert_equality(e),
                Event::Differ(e) => {
                    let refuted = self.graph.refuted(e);
                    if refuted.is_some() {
                        return Ok(refuted);
                    }
                }
                Event::Holds(n, value) => {
                    let to = if value { TRUE } else { FALSE };
                    self.graph.merge(n, to, Reason::Lit(l));
                }
            }
        }
        Ok(None)
    }

    /// Follows the trail of the search: a clause it must learn, if any.
    fn step(
        &mut self,
        trail: &[Lit],
        keep: usize,
        hint: &mut Option<Lit>,
    ) -> Result<Option<Vec<Lit>>, Stop> {
        let keep = keep.min(self.trail.len());
        if let Some(&(g, s)) = self.marks.get(keep) {
            self.graph.backtrack(g);
            self.simplex.backtrack(s);
            self.marks.truncate(keep);
        }
        for l in self.trail.drain(keep..) {
            self.assigned[l.var() as usize] = 0;
        }
        for &l in &trail[keep..] {
            let v = l.var() as usize;
            if self.assigned.len() <= v {
                self.assigned.resize(v + 1, 0);
            }
            self.assigned[v] = if l.is_neg() { 2 } else { 1 };
        }
        self.trail.extend_from_slice(&trail[keep..]);
        self.agenda.backtrack(keep);
        let clause = |reasons: Vec<Lit>| -> Vec<Lit> { reasons.into_iter().map(|l| !l).collect() };
        for &l in &trail[self.marks.len()..] {
            self.marks.push((self.graph.mark(), self.simplex.mark()));
            if let Some(reasons) = self.follow(l)? {
                return Ok(Some(clause(reasons)));
            }
        }
        while let Some((_, Implied { lit, because })) = self.graph.implied.pop_front() {
            if self.value(lit) == Some(true) {
                continue;
            }
            let mut c = vec![lit];
            c.extend(clause(self.graph.explain(&because)));
            return Ok(Some(c));
        }
        if let Some(c) = self.force()? {
            return Ok(Some(c));
        }
        if let Some(w) = self.simplex.check(&mut self.budget)? {
            let reasons = self.reasons(&w);
            return Ok(Some(clause(reasons)));
        }
        if !self.logical
            && let Some((l, _)) = (self.preferred.iter().rev()).find(|p| self.value(p.0).is_none())
        {
            *hint = Some(*l);
        }
        Ok(None)
    }

    /// Finds comparisons that the bounds of their terms decide.
    fn force(&mut self) -> Result<Option<Vec<Lit>>, Stop> {
        loop {
            let Some(&v) = self.simplex.changed.last() else {
                return Ok(None);
            };
            while let Some((l, whys)) = self.forced.pop() {
                if self.value(l) == Some(true) {
                    continue;
                }
                let mut c = vec![l];
                c.extend(self.reasons(&whys).into_iter().map(|l| !l));
                // The others are found again if they still hold then.
                self.forced.clear();
                return Ok(Some(c));
            }
            self.simplex.changed.pop();
            for k in 0..self.uses.get(v as usize).map_or(0, Vec::len) {
                self.pass_on(self.uses[v as usize][k])?;
            }
            if !self.forced.is_empty() {
                self.simplex.changed.push(v);
            }
        }
    }

    /// Bounds each part of a sum by the others.
    fn pass_on(&mut self, i: u32) -> Result<(), Stop> {
        let (whole, terms) = &self.sums[i as usize];
        self.budget.charge(terms.len())?;
        for upper in [false, true] {
            // Up to one part may lack a bound in this direction, and only it gets one.
            let mut total = Delta::ZERO;
            let mut open: Option<usize> = None;
            let mut count = 0;
            for (j, (c, k)) in terms.iter().enumerate() {
                match self.simplex.bound(*c, upper != k.is_negative()) {
                    Some((b, _)) => total = total.plus(k, b),
                    None => {
                        open = Some(j);
                        count += 1;
                    }
                }
            }
            if count == 0
                && let Some(l) = self.decided_by(*whole, upper, &total)
            {
                let whys = self.bounds_of(terms, upper, None);
                self.forced.push((l, whys));
            }
            // From the other side: a bound on the whole and on all other parts.
            let Some((w, why)) = self.simplex.bound(*whole, !upper) else {
                continue;
            };
            if count > 1 {
                continue;
            }
            for (j, (c, k)) in terms.iter().enumerate() {
                if open.is_some_and(|o| o != j) || !self.laddered.contains_key(c) {
                    continue;
                }
                let mut rest = total.clone();
                if open.is_none() {
                    let (b, _) = self
                        .simplex
                        .bound(*c, upper != k.is_negative())
                        .expect("bounded");
                    rest = rest.plus(&k.neg(), b);
                }
                // whole - rest bounds k * c on the side of the bound of the whole.
                let part = w.plus(&Rat::MINUS_ONE, &rest);
                let part = Delta::ZERO.plus(&k.recip(), &part);
                if let Some(l) = self.decided_by(*c, upper == k.is_negative(), &part) {
                    let mut whys = self.bounds_of(terms, upper, Some(j));
                    whys.push(why);
                    self.forced.push((l, whys));
                }
            }
        }
        Ok(())
    }

    fn bounds_of(&self, terms: &[(u32, Rat)], upper: bool, but: Option<usize>) -> Vec<Why> {
        (terms.iter().enumerate())
            .filter(|&(j, _)| Some(j) != but)
            .filter_map(|(_, (c, k))| self.simplex.bound(*c, upper != k.is_negative()))
            .map(|(_, why)| why)
            .collect()
    }

    /// The strongest comparison on a column that a bound decides and nothing has yet.
    fn decided_by(&self, column: u32, upper: bool, bound: &Delta) -> Option<Lit> {
        let ladder = self.ladders.get(self.laddered.get(&column)?)?;
        let int = self.simplex.is_int(column);
        let below = |(b, strict, _): &(Rat, bool, Lit)| {
            // Is the comparison's own bound under the given one?
            match b.cmp(&bound.a) {
                std::cmp::Ordering::Equal => {
                    let own = if *strict { Rat::MINUS_ONE } else { Rat::ZERO };
                    own < bound.b
                }
                o => o.is_lt(),
            }
        };
        let at = ladder.partition_point(below);
        let l = if upper {
            // Everything from here on is at least the bound, so it holds. Between
            // integers a fraction less than one below will do.
            if int && at > 0 && ladder[at - 1].0.add(&Rat::ONE) > bound.a {
                ladder[at - 1].2
            } else {
                ladder.get(at)?.2
            }
        } else {
            // Everything before is under a lower bound, so it fails.
            !ladder.get(at.checked_sub(1)?)?.2
        };
        (self.value(l) != Some(true)).then_some(l)
    }

    /// Searches for a model of `hard` and of as many of `soft` as all of them.
    pub(super) fn solve(&mut self, hard: &[Expr], soft: &[Expr]) -> Result<Outcome, Stop> {
        match self.search(hard, soft)? {
            Outcome::Unsat(_) if self.passed > 0 => Err(incomplete()),
            outcome => Ok(outcome),
        }
    }

    fn search(&mut self, hard: &[Expr], soft: &[Expr]) -> Result<Outcome, Stop> {
        self.roots = hard.iter().chain(soft).copied().collect();
        for &e in hard {
            self.assert(e)?;
        }
        let assumed = soft
            .iter()
            .map(|&e| self.literal(e))
            .collect::<Result<Vec<_>, _>>()?;
        loop {
            self.settle()?;
            if let Some(reasons) = self.close()? {
                debug_assert!(reasons.is_empty());
                return Ok(Outcome::Unsat(Vec::new()));
            }
            let first = self
                .roots
                .iter()
                .map(|e| Duty::Formula(e.index(), Some(true)));
            let lemmas = (0..self.lemmas.len() as u32).map(Duty::Lemma);
            let (others, attempts) = self
                .preferred
                .split_at(self.preferred.len() - self.attempts);
            let either = |p: &(Lit, u32)| Duty::Either(p.1);
            let (others, attempts) = (others.iter().map(either), attempts.iter().map(either));
            self.agenda
                .restart(first.chain(attempts).chain(lemmas).chain(others));
            self.rounds += 1;
            let wished = self.wishes.iter().filter_map(|w| w.as_slice().first());
            let all: Vec<Lit> = assumed.iter().chain(wished).copied().collect();
            let mut sat = std::mem::take(&mut self.sat);
            let c0 = sat.conflicts;
            let limits = Limits {
                conflicts: self.limits.1,
                propagations: self.budget.left(),
            };
            let follower = Follower {
                engine: self,
                propagations: 0,
            };
            let answer = sat.solve_guided_under(&all, limits, follower);
            self.limits.1 = self.limits.1.saturating_sub(sat.conflicts - c0);
            let failed = sat.failed().to_vec();
            self.sat = sat;
            match answer? {
                sat::Answer::Unsat => {
                    let named = |l: &Lit| failed.contains(l);
                    // The one that has come least far has most left.
                    let refuted = (self.wishes.iter_mut())
                        .filter(|w| w.as_slice().first().is_some_and(named))
                        .max_by_key(|w| w.len());
                    if let Some(w) = refuted {
                        w.next();
                        continue;
                    }
                    let core = (assumed.iter().enumerate())
                        .filter_map(|(i, l)| named(l).then_some(i))
                        .collect();
                    return Ok(Outcome::Unsat(core));
                }
                sat::Answer::Unknown => return Err(self.budget.spent()),
                sat::Answer::Sat(bits) => {
                    if self.refine_records(&bits)? {
                        continue;
                    }
                    let mut truth = std::mem::take(&mut self.truth);
                    self.complete(&bits, &mut truth);
                    self.truth = truth;
                    match self.refine()? {
                        super::model::Refined::Model(m) => return Ok(Outcome::Sat(m)),
                        super::model::Refined::Round(round) => {
                            if !self.learn(round)? {
                                return Ok(Outcome::Unsat(Vec::new()));
                            }
                        }
                        super::model::Refined::Stuck(wrong) => {
                            // There may be a model elsewhere. Without a proof that there is
                            // none here, one can still be found, but no contradiction.
                            self.passed += 1;
                            self.graph.backtrack(0);
                            self.simplex.backtrack(0);
                            let other: Vec<_> = wrong.into_iter().map(|l| !l).collect();
                            if self.passed > PASSES || !self.sat.add_clause(&other) {
                                return Err(incomplete());
                            }
                        }
                    }
                }
            }
        }
    }

    /// Adds the lemmas of a round. `false` when they leave nothing.
    fn learn(&mut self, round: Round) -> Result<bool, Stop> {
        // Nodes can only join while nothing is assigned.
        self.graph.backtrack(0);
        self.simplex.backtrack(0);
        for Lemma { any, unless } in round.lemmas {
            let mut lemma: Vec<_> = unless.into_iter().map(|l| (!l, None)).collect();
            for e in any {
                lemma.push((self.literal(e)?, Some(e.index())));
            }
            let clause: Vec<_> = lemma.iter().map(|l| l.0).collect();
            #[cfg(test)]
            self.audit("a lemma", &[], &clause);
            if !self.sat.add_clause(&clause) {
                return Ok(false);
            }
            self.lemmas.push(lemma);
        }
        for all in round.wishes {
            let all: Result<Vec<Lit>, Stop> = all.into_iter().map(|e| self.literal(e)).collect();
            self.wishes.push(all?.into_iter());
        }
        self.attempts = round.attempts.len();
        for e in round.prefer.into_iter().chain(round.attempts) {
            let l = self.literal(e)?;
            self.preferred.push((l, e.index()));
        }
        Ok(true)
    }

    /// The value of every circuit node under an assignment of the search.
    fn complete(&mut self, model: &[bool], truth: &mut Vec<bool>) {
        let g = &self.circuit.0;
        truth.clear();
        truth.reserve(g.len());
        for n in 0..g.len() {
            let v = match g.gate(n) {
                Some((a, b)) => Aig::value(truth, a) && Aig::value(truth, b),
                // An input without a variable matters nowhere.
                None => (self.cnf.mapped_lit((n as L) << 1))
                    .is_some_and(|l| model[l.var() as usize] != l.is_neg()),
            };
            truth.push(v);
        }
    }

    /// The value of an expression in the last complete assignment.
    pub(super) fn word_value(&self, e: Expr) -> BitVec {
        if let Some(v) = self.cx.const_val(e.index()) {
            return v;
        }
        let bits = &self.circuit.1[&e.index()];
        let mut limbs = vec![0u64; bits.len().div_ceil(64)];
        for (i, &b) in bits.iter().enumerate() {
            limbs[i / 64] |= u64::from(Aig::value(&self.truth, b)) << (i % 64);
        }
        let w = crate::Width::new(bits.len() as u16).expect("an expression's width");
        BitVec::wrapping_from_limbs(w, &limbs)
    }

    /// The value of each symbol the script itself declared.
    pub(super) fn circuit_symbols(&self) -> Vec<(u32, BitVec)> {
        let symbols = self.circuit.2.iter();
        symbols
            .filter(|(e, _)| !self.store.leaves.contains_key(e))
            .map(|(e, _)| (*e, self.word_value(self.cx.handle(*e))))
            .collect()
    }

    pub(super) fn column_of(&self, t: Id) -> Option<u32> {
        self.columns.get(&t).copied()
    }

    /// Fixes how small the infinitesimal of strict bounds is.
    pub(super) fn settle_numbers(&mut self) {
        self.epsilon = self.simplex.epsilon();
    }

    pub(super) fn column_value(&self, t: Id) -> Rat {
        self.column_of(t).map_or(Rat::ZERO, |c| {
            let v = self.simplex.value(c);
            v.a.add(&v.b.mul(&self.epsilon))
        })
    }

    pub(super) fn holds(&self, e: u32) -> Option<bool> {
        if let Some(v) = self.cx.const_val(e) {
            return Some(!v.is_zero());
        }
        let bits = self.circuit.1.get(&e)?;
        Some(Aig::value(&self.truth, bits[0]))
    }

    /// The terms and atoms the truth of the assertions rests on in this assignment.
    /// A disjunction needs one of its sides, a choice only the arm it takes.
    pub(super) fn relevant(&mut self) -> Result<Relevant, Stop> {
        if self.logical && self.is_settled() {
            return Ok(self.settled());
        }
        let mut out = Relevant::default();
        let mut done = IdSet::default();
        let mut terms = IdSet::default();
        let mut stack: Vec<u32> = self.roots.iter().map(|e| e.index()).collect();
        // Of each lemma, what makes it hold, unless that is one of its premises failing.
        for lemma in &self.lemmas {
            let mut held = lemma.iter().filter(|l| self.value(l.0) == Some(true));
            if held.clone().all(|l| l.1.is_some()) {
                stack.extend(held.next().and_then(|l| l.1));
            }
        }
        let mut wanted: Vec<Id> = Vec::new();
        loop {
            while let Some(t) = wanted.pop() {
                if !terms.insert(t) {
                    continue;
                }
                self.budget.charge(1)?;
                out.terms.push(t);
                if let Some(d) = self.definitions.get(&t) {
                    stack.extend(d.iter().map(|e| e.index()));
                }
                let term = self.store.get(t);
                match term.op {
                    Op::Word(e) => stack.push(e.index()),
                    Op::If(c) => {
                        stack.push(c.index());
                        let first = self.holds(c.index()) != Some(false);
                        wanted.push(term.args[usize::from(!first)]);
                    }
                    Op::Forall(_) => {}
                    _ => wanted.extend_from_slice(&term.args),
                }
            }
            let Some(e) = stack.pop() else { break };
            if !done.insert(e) {
                continue;
            }
            self.budget.charge(1)?;
            match self.store.leaves.get(&e) {
                Some(&Leaf::Term(t)) => {
                    wanted.push(t);
                    continue;
                }
                Some(&Leaf::Atom(a)) => {
                    let (atom, _) = &self.store.atoms[a as usize];
                    let value = self.holds(e) == Some(true);
                    match *atom {
                        Atom::Below { row, .. } => {
                            let row = &self.store.rows[row as usize];
                            wanted.extend(row.terms.iter().map(|t| t.0));
                        }
                        Atom::Same(x, y) => wanted.extend([x, y]),
                        Atom::Test(_, x) | Atom::Truth(x) => wanted.push(x),
                    }
                    out.atoms.push((a, value));
                    continue;
                }
                None => {}
            }
            let n = self.cx.node(e);
            let one = self.cx.wid(e) == 1;
            match n.op {
                OpCode::And | OpCode::Or if one => {
                    let v = self.holds(e);
                    if v == Some(n.op == OpCode::And) {
                        stack.extend([n.a, n.b]);
                    } else {
                        // Any side with the value of the whole will do.
                        let side = |x: u32| self.holds(x) == v;
                        let pick = match (side(n.a), side(n.b)) {
                            (true, true) if done.contains(&n.b) => n.b,
                            (true, _) => n.a,
                            _ => n.b,
                        };
                        stack.push(pick);
                    }
                }
                OpCode::Select => {
                    let (c, t, f) = (n.a, n.b, n.c);
                    stack.push(c);
                    stack.push(if self.holds(c) == Some(false) { f } else { t });
                }
                _ => stack.extend(n.children()),
            }
        }
        Ok(out)
    }
}

pub(super) fn incomplete() -> Stop {
    Stop(Unknown::Unsupported("incomplete combined reasoning".into()))
}

/// The engine at the side of a running search.
struct Follower<'e, 'a, 'w> {
    engine: &'e mut Engine<'a, 'w>,
    propagations: u64,
}

impl Follow<Stop> for Follower<'_, '_, '_> {
    fn step(
        &mut self,
        trail: &[Lit],
        retained: usize,
        _conflicts: u64,
        propagations: u64,
        hint: &mut Option<Lit>,
    ) -> Result<Option<Vec<Lit>>, Stop> {
        let new = propagations - self.propagations;
        self.engine.budget.charge(new as usize + 1)?;
        self.propagations = propagations;
        let clause = self.engine.step(trail, retained, hint)?;
        #[cfg(test)]
        if let Some(c) = &clause {
            self.engine.audit("a clause", &[], c);
        }
        Ok(clause)
    }

    /// The side of a comparison the numbers are on now cannot contradict them.
    fn phase(&mut self, v: sat::Var) -> Option<bool> {
        self.engine.leaning(Lit::pos(v))
    }

    fn style(&self) -> Style {
        if self.engine.logical && !self.engine.way.own {
            Style::Atoms
        } else {
            Style::Circuits
        }
    }

    fn next(&mut self) -> Next {
        if !self.engine.logical || self.engine.way.own {
            return Next::Own;
        }
        match self.engine.next_duty() {
            Step::Decide(l) => Next::Decide(l),
            Step::Enough => Next::Enough,
            Step::Lost => Next::Own,
        }
    }
}

/// What a complete assignment has to be right about.
#[derive(Default)]
pub(super) struct Relevant {
    pub(super) terms: Vec<Id>,
    /// Atoms with their truth.
    pub(super) atoms: Vec<(u32, bool)>,
}
