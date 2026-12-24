//! Quantifier-free monomorphic free datatypes. Sorts, terms and models
//! live only in a session that explicitly selected QF_DT or QF_UFDT.

use super::{Context, Deadline, Error, Scope, Session, Solver, Status, Sx, Symbol};
use crate::prove::Unknown;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

#[path = "datatype/aliases.rs"]
mod aliases;
#[path = "datatype/distance.rs"]
mod distance;
#[path = "datatype/encode.rs"]
mod encode;
#[path = "datatype/model.rs"]
mod model;
#[path = "datatype/read.rs"]
mod read;

type Sort = usize;
type Id = usize;
const BOOL: Sort = 0;
const MAX_NODES: usize = 100_000;
// Ground predicate and function tables can contain many independent
// tests. Keep the existing limit for ordinary datatype sessions.
const MAX_UF_NODES: usize = 250_000;
const MAX_SORTS: usize = 128;
// More than the total number of ground names admitted in one reduction.
const MANY: u64 = 1 << 32;

// A single n-ary term can require many thousands of operations.
// Use one shared counter for nested loops so short rows do not each
// need a separate clock read.
#[derive(Default)]
struct Timer<'a> {
    deadline: Option<Deadline<'a>>,
    steps: std::cell::Cell<u32>,
}

impl Timer<'_> {
    fn expired(&self) -> bool {
        self.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at)
    }

    fn tick(&self) -> Result<(), Error> {
        if let Some(d) = self.deadline {
            let n = self.steps.get() + 1;
            if n >= d.check_every {
                self.steps.set(0);
                if self.expired() {
                    return Err(Error::Unsupported("datatype deadline".into()));
                }
            } else {
                self.steps.set(n);
            }
        }
        Ok(())
    }
}

struct Data {
    name: String,
    constructors: std::ops::Range<usize>,
    fields: usize,
    inhabitant: Option<usize>,
    // One constructor and infinite argument for building fresh values.
    growth: Option<(usize, usize)>,
    // None for infinite sorts. Large finite counts saturate at MANY.
    count: Option<u64>,
}

impl Data {
    // Bool has cardinality two. A declared abstract sort has no
    // constructors and can accommodate every observed ground name.
    fn uninterpreted(&self) -> bool {
        self.constructors.is_empty() && self.count == Some(MANY)
    }

    fn enumeration(&self) -> bool {
        self.fields == 0 && !self.uninterpreted()
    }
}

struct Function {
    name: String,
    params: Vec<Sort>,
    result: Sort,
}

struct Constructor {
    sort: Sort,
    name: String,
    // Offset of the first field within the list of selectors of this sort.
    offset: usize,
    fields: Vec<Sort>,
}

#[derive(Clone, Copy)]
enum Binding {
    Value(Id),
    Function(usize),
    // A definition's formal parameters precede its body DAG.
    Definition {
        first: Id,
        arity: usize,
        end: Id,
        body: Id,
    },
    Constructor(usize),
    Selector(usize, usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Op {
    Constant(bool),
    Variable(usize),
    Parameter(usize),
    Apply(usize),
    // A qualified abstract value is valid only for a get-value request.
    ModelValue(Id),
    Construct(usize),
    Select(usize, usize),
    Test(usize),
    Not,
    And,
    Or,
    Xor,
    Implies,
    Equal,
    Distinct,
    Ite,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Node {
    sort: Sort,
    op: Op,
    args: Box<[Id]>,
}

struct Assertion {
    root: Id,
    text: String,
    name: Option<String>,
}

enum Last {
    Sat(model::Model),
    Unsat(Vec<String>),
    Unknown,
}

#[derive(Clone, Copy)]
struct Mark {
    sorts: usize,
    constructors: usize,
    names: usize,
    variables: usize,
    functions: usize,
    nodes: usize,
    assertions: usize,
}

#[derive(Default)]
pub(super) struct Theory {
    sorts: Vec<Data>,
    constructors: Vec<Constructor>,
    types: HashMap<String, Sort>,
    symbols: HashMap<String, Binding>,
    journal: Vec<(bool, String)>,
    variables: Vec<(String, Sort)>,
    uf: bool,
    functions: Vec<Function>,
    nodes: Vec<Node>,
    ids: HashMap<Node, Id>,
    assertions: Vec<Assertion>,
    scopes: Vec<Mark>,
    last: Option<Last>,
    base: Option<crate::Checkpoint>,
    pool: encode::Pool,
}

impl Theory {
    fn new(uf: bool) -> Self {
        let mut t = Self {
            uf,
            ..Self::default()
        };
        t.types.insert("Bool".into(), BOOL);
        t.sorts.push(Data {
            name: "Bool".into(),
            constructors: 0..0,
            fields: 0,
            inhabitant: None,
            growth: None,
            count: Some(2),
        });
        t
    }

    fn mark(&self) -> Mark {
        Mark {
            sorts: self.sorts.len(),
            constructors: self.constructors.len(),
            names: self.journal.len(),
            variables: self.variables.len(),
            functions: self.functions.len(),
            nodes: self.nodes.len(),
            assertions: self.assertions.len(),
        }
    }

    fn restore(&mut self, m: Mark) {
        for (sort, name) in self.journal.drain(m.names..) {
            if sort {
                self.types.remove(&name);
            } else {
                self.symbols.remove(&name);
            }
        }
        self.truncate(m.nodes);
        self.sorts.truncate(m.sorts);
        self.constructors.truncate(m.constructors);
        self.variables.truncate(m.variables);
        self.functions.truncate(m.functions);
        self.assertions.truncate(m.assertions);
    }

    fn finish_query(&mut self, mark: Mark) {
        let labels = &self.journal[mark.names..];
        if labels.is_empty() {
            self.truncate(mark.nodes);
            return;
        }
        let roots = labels.iter().map(|(_, name)| {
            let Binding::Value(id) = self.symbols[name] else {
                unreachable!("only closed terms are declared in a query");
            };
            id
        });
        let map = super::retain_query_terms(
            &mut self.nodes,
            &mut self.ids,
            mark.nodes,
            roots,
            |n| &n.args,
            |n| &mut n.args,
        );
        for (_, name) in labels {
            if let Some(Binding::Value(v)) = self.symbols.get_mut(name)
                && *v >= mark.nodes
            {
                *v = map[*v - mark.nodes];
            }
        }
    }

    fn truncate(&mut self, keep: usize) {
        for node in self.nodes.drain(keep..) {
            self.ids.remove(&node);
        }
    }

    // Base declarations can follow assertions, and definitions can refer to
    // earlier names. Keep exactly their transitive dependencies. No scope or
    // temporary reader survives reset-assertions, so IDs may be renumbered.
    fn reclaim(&mut self) -> Result<(), Error> {
        debug_assert!(self.scopes.is_empty() && self.assertions.is_empty());
        let mut roots = Vec::new();
        for b in self.symbols.values() {
            match *b {
                Binding::Value(v) => roots.push(v),
                Binding::Definition {
                    first, arity, body, ..
                } => {
                    // Even an unused formal occupies a substitution slot.
                    roots.extend(first..first + arity);
                    roots.push(body);
                }
                _ => {}
            }
        }
        let keep = self.live(&roots, &Timer::default())?;
        let prefix = keep.iter().take_while(|&&on| on).count();
        if !keep[prefix..].contains(&true) {
            // The common case has no interleaved declarations.
            self.truncate(prefix);
            return Ok(());
        }

        // map[i] is the number of retained nodes strictly before i. This
        // preserves DAG order and maps exclusive definition ends as well.
        let mut map = Vec::with_capacity(keep.len() + 1);
        map.push(0);
        for &on in &keep {
            map.push(map[map.len() - 1] + usize::from(on));
        }
        for b in self.symbols.values_mut() {
            match b {
                Binding::Value(v) => *v = map[*v],
                Binding::Definition {
                    first, end, body, ..
                } => {
                    *first = map[*first];
                    *end = map[*end];
                    *body = map[*body];
                }
                _ => {}
            }
        }
        self.ids.clear();
        let mut next = 0;
        self.nodes.retain_mut(|n| {
            let i = next;
            next += 1;
            if !keep[i] {
                return false;
            }
            if let Op::Parameter(id) = &mut n.op {
                *id = map[*id];
            }
            for arg in &mut n.args {
                *arg = map[*arg];
            }
            self.ids.insert(n.clone(), map[i]);
            true
        });
        Ok(())
    }

    fn node(&mut self, sort: Sort, op: Op, args: Vec<Id>) -> Result<Id, Error> {
        let n = Node {
            sort,
            op,
            args: args.into_boxed_slice(),
        };
        if let Some(&v) = self.ids.get(&n) {
            return Ok(v);
        }
        let i = self.nodes.len();
        let limit = if self.uf { MAX_UF_NODES } else { MAX_NODES };
        if i >= limit {
            return Err(Error::Unsupported("datatype term limit".into()));
        }
        self.ids.insert(n.clone(), i);
        self.nodes.push(n);
        Ok(i)
    }

    // Only the requested DAG participates. Discarded assumptions,
    // unused definitions and previous get-value terms are not premises.
    fn live(&self, roots: &[Id], timer: &Timer<'_>) -> Result<Vec<bool>, Error> {
        let mut marks = vec![false; self.nodes.len()];
        for &i in roots {
            timer.tick()?;
            marks[i] = true;
        }
        for (i, n) in self.nodes.iter().enumerate().rev() {
            timer.tick()?;
            if marks[i] {
                for &j in &n.args {
                    timer.tick()?;
                    marks[j] = true;
                }
            }
        }
        Ok(marks)
    }

    fn update(&mut self, sx: &Sx<'_>, id: u32, op: &str, args: &[u32]) -> Result<(), Error> {
        match (op, args) {
            ("push" | "pop", [] | [_]) => {
                let count = args.first().map_or(Ok(1), |&n| sx.numeral(n))? as usize;
                if count == 0 {
                    return Ok(());
                }
                if op == "push" {
                    if self.scopes.len().saturating_add(count) > super::MAX_PUSH_DEPTH {
                        return Err(sx.err(id, "too many nested scopes"));
                    }
                    self.scopes.resize(self.scopes.len() + count, self.mark());
                } else {
                    let keep = self
                        .scopes
                        .len()
                        .checked_sub(count)
                        .ok_or_else(|| sx.err(id, "pop exceeds push depth"))?;
                    self.restore(self.scopes[keep]);
                    self.scopes.truncate(keep);
                }
            }
            ("reset-assertions", []) => {
                if let Some(&m) = self.scopes.first() {
                    self.restore(m);
                }
                self.scopes.clear();
                self.assertions.clear();
                self.reclaim()?;
            }
            ("assert", [arg]) => {
                let root = self.read(sx, *arg)?;
                if self.nodes[root].sort != BOOL {
                    return Err(sx.err(*arg, "an assertion must be Boolean"));
                }
                self.assertions.push(Assertion {
                    root,
                    text: sx.text(*arg).into(),
                    name: super::named(sx, *arg).map(str::to_string),
                });
            }
            ("set-logic", _) => return Err(sx.err(id, "use reset before changing logic")),
            _ => self.declare(sx, id, op, args)?,
        }
        self.last = None;
        Ok(())
    }

    // The reduction uses only temporary assumptions. No datatype declaration,
    // assertion or public model holds a backend expression. Private words
    // and all corresponding solver references must go before ID reuse.
    fn release(&mut self, cx: &mut Context, solver: &mut Solver) -> Result<(), Error> {
        if let Some(at) = self.base {
            solver.forget_since(at)?;
            self.pool.clear();
            cx.rollback(at)?;
        }
        Ok(())
    }

    fn check(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        sx: &Sx<'_>,
        inputs: &[u32],
        deadline: Option<Deadline<'_>>,
    ) -> Result<Status, Error> {
        let mut roots: Vec<_> = self.assertions.iter().map(|a| a.root).collect();
        // Expanding a single assumption may instantiate a large definition.
        // Cancellation invalidates the previous model just like a solver timeout.
        let timer = Timer {
            deadline,
            ..Timer::default()
        };
        match self.read_terms(sx, inputs, &timer, true, &mut roots) {
            Err(Error::Unsupported(_)) if timer.expired() => {
                self.last = Some(Last::Unknown);
                return Ok(solver.arithmetic_unknown(Unknown::Deadline));
            }
            result => result?,
        }
        // Preserve the last decision and model across malformed requests.
        // On the next valid check, reuse small reductions while reserving
        // room for new work. Small caller arenas get their full space back.
        const REUSE: usize = 16_384;
        let base = self.base.get_or_insert_with(|| cx.checkpoint()).nodes() as usize;
        let capacity = (cx.config().max_nodes as usize).saturating_sub(base);
        let retain = REUSE.min(capacity.saturating_sub(REUSE));
        if cx.len() - base > retain {
            self.release(cx, solver)?;
        }
        let mut pool = std::mem::take(&mut self.pool);
        let result = encode::solve(self, cx, solver, &roots, deadline, &mut pool);
        self.pool = pool;
        let (status, last) = match result {
            Ok(Some(model)) => (Status::Sat, Last::Sat(model)),
            Ok(None) => (
                Status::Unsat,
                Last::Unsat(inputs.iter().map(|&i| sx.text(i).into()).collect()),
            ),
            Err(why) => (solver.arithmetic_unknown(why), Last::Unknown),
        };
        self.last = Some(last);
        Ok(status)
    }

    fn query(
        &mut self,
        sx: &Sx<'_>,
        id: u32,
        op: &str,
        args: &[u32],
    ) -> Result<Option<String>, Error> {
        let answer = match (op, args) {
            ("get-assertions", []) => format!(
                "({})",
                self.assertions
                    .iter()
                    .map(|a| a.text.as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            ("get-unsat-core" | "get-unsat-assumptions", []) => {
                let Some(Last::Unsat(assumed)) = &self.last else {
                    return Err(sx.err(id, "the last check was not unsat"));
                };
                // The whole asserted conjunction is a valid, non-minimal core.
                let items = if op == "get-unsat-core" {
                    self.assertions
                        .iter()
                        .filter_map(|a| a.name.as_ref())
                        .map(|n| Symbol(n).to_string())
                        .collect::<Vec<_>>()
                        .join(" ")
                } else {
                    assumed.join(" ")
                };
                format!("({items})")
            }
            ("get-model", []) => {
                let Some(Last::Sat(m)) = &self.last else {
                    return Err(sx.err(id, "no model: the last check was not sat"));
                };
                m.text(self)?
            }
            ("get-value", [list]) => {
                let terms = sx
                    .list(*list)
                    .filter(|v| !v.is_empty())
                    .ok_or_else(|| sx.err(*list, "expected a nonempty list of terms"))?;
                let mut roots = Vec::with_capacity(terms.len());
                self.read_terms(sx, terms, &Timer::default(), false, &mut roots)?;
                let Some(Last::Sat(m)) = &self.last else {
                    return Err(sx.err(id, "no model: the last check was not sat"));
                };
                let mut m = m.clone();
                let values = m.eval(self, &roots, &Timer::default())?;
                let mut text = String::from("(");
                for (j, (&i, &value)) in terms.iter().zip(&values).enumerate() {
                    if j > 0 {
                        text.push(' ');
                    }
                    let _ = write!(text, "({} ", sx.text(i));
                    m.print(self, value, &mut text)?;
                    text.push(')');
                }
                text.push(')');
                text
            }
            _ => {
                self.update(sx, id, op, args)?;
                return Ok(None);
            }
        };
        Ok(Some(answer))
    }
}

impl Session<'_> {
    pub(super) fn end_datatypes(&mut self) -> Result<(), Error> {
        if let Some(t) = self.datatypes.as_mut() {
            t.release(self.cx, &mut self.solver)?;
        }
        self.datatypes = None;
        Ok(())
    }

    pub(super) fn datatype_command(
        &mut self,
        sx: &Sx<'_>,
        id: u32,
        head: u32,
        args: &[u32],
    ) -> Option<Result<Option<String>, Error>> {
        let op = sx.sym(head).unwrap_or("");
        if self.datatypes.is_none() {
            if op != "set-logic" {
                return None;
            }
            let logic = sx.sym(*args.first()?)?;
            if !matches!(logic, "QF_DT" | "QF_UFDT") {
                return None;
            }
            if args.len() != 1
                || self.env.has_declarations()
                || self.env.arithmetic.is_some()
                || !self.frames.is_empty()
                || !self.solver.assertions().is_empty()
                || !self.objectives.is_empty()
            {
                return Some(Err(sx.err(
                    id,
                    &format!("select {logic} before declarations, scopes and assertions"),
                )));
            }
            self.solver.reset();
            self.datatypes = Some(Box::new(Theory::new(logic == "QF_UFDT")));
            return Some(Ok(None));
        }
        // A successful declaration or stack update invalidates the datatype
        // answer. The private solver may still retain its last candidate.
        if op == "get-info"
            && self.datatypes.as_ref().is_some_and(|t| t.last.is_none())
            && let [key] = args
            && let Some(key @ (":tier" | ":decided-by" | ":reason-unknown")) = sx.sym(*key)
        {
            return Some(Ok(Some(format!("({key} \"\")"))));
        }
        match op {
            "reset" | "exit" if args.is_empty() => {
                if let Err(e) = self.end_datatypes() {
                    return Some(Err(e));
                }
                return None;
            }
            "get-option" if args.len() == 1 && sx.sym(args[0]) == Some(":produce-proofs") => {
                return Some(Ok(Some("false".into())));
            }
            "set-info" | "get-info" | "set-option" | "get-option" | "exit" | "echo" => return None,
            _ => {}
        }
        let t = self.datatypes.as_mut().expect("selected");
        let mark = t.mark();
        if matches!(op, "check-sat" | "check-sat-assuming") {
            let inputs = match (op, args) {
                ("check-sat", []) => Some(&[][..]),
                ("check-sat-assuming", [a]) => sx.list(*a),
                _ => None,
            };
            let Some(inputs) = inputs else {
                return Some(Err(sx.err(id, "invalid check arguments")));
            };
            let deadline = self.limit.map(|(clock, ticks)| {
                Deadline::new(clock, clock.now_ticks().saturating_add(ticks))
            });
            let result = t.check(self.cx, &mut self.solver, sx, inputs, deadline);
            t.restore(mark);
            return Some(result.map(|status| Some(self.answer(&status))));
        }
        let depth = t.scopes.len();
        let result = t.query(sx, id, op, args);
        if result.is_err() {
            t.restore(mark);
        } else if op == "get-value" {
            t.finish_query(mark);
        }
        if result.is_ok() && (op == "reset-assertions" || t.scopes.len() < depth) {
            if let Err(e) = t.release(self.cx, &mut self.solver) {
                return Some(Err(e));
            }
            self.solver.reset();
        }
        Some(result)
    }
}
