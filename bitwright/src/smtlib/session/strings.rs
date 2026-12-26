//! String terms use Unicode code points and unbounded length semantics.
//! Keep ground evaluation, witness search, and global contradictions
//! separate. A failed search is never a proof of unsatisfiability.

use super::{Deadline, Error, Session, Status, Sx, Tok, named};
use crate::prove::Unknown;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::sync::Arc;

mod read;
pub(in crate::smtlib) mod regular;
mod solve;
pub(in crate::smtlib) mod value;

type Id = usize;
use value::Word;
type Model = Vec<Value>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Sort {
    Bool,
    Int,
    Str,
    Reg,
}

impl Sort {
    fn name(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::Str => "String",
            Self::Reg => "RegLan",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(in crate::smtlib) enum Value {
    Bool(bool),
    Int(i128),
    Str(Word),
    Reg(regular::Language),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(in crate::smtlib) enum Op {
    Var(usize),
    Const(Value),
    Ite,
    Eq,
    Distinct,
    Not,
    And,
    Or,
    Xor,
    Implies,
    Plus,
    Minus,
    Times,
    Le,
    Lt,
    Ge,
    Gt,
    Concat,
    Len,
    At,
    Substr,
    Contains,
    Prefix,
    Suffix,
    Index,
    Replace,
    ReplaceAll,
    ReplaceRe,
    ReplaceReAll,
    Before,
    BeforeEq,
    Digit,
    ToCode,
    FromCode,
    ToInt,
    FromInt,
    In,
    ToRe,
    Range,
    Sequence,
    Union,
    Inter,
    Star,
    Loop(u32, u32),
    OneOrMore,
    Optional,
    Complement,
    Diff,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Node {
    op: Op,
    args: Arc<[Id]>,
    sort: Sort,
}

#[derive(Default)]
struct Terms {
    nodes: Vec<Node>,
    known: HashMap<Node, Id>,
}

impl std::ops::Index<Id> for Terms {
    type Output = Node;
    fn index(&self, id: Id) -> &Node {
        &self.nodes[id]
    }
}

impl Terms {
    fn make(&mut self, op: Op, args: Vec<Id>, sort: Sort) -> Id {
        let n = Node {
            op,
            args: args.into(),
            sort,
        };
        if let Some(&id) = self.known.get(&n) {
            return id;
        }
        let id = self.nodes.len();
        self.known.insert(n.clone(), id);
        self.nodes.push(n);
        id
    }
    fn truncate(&mut self, len: usize) {
        while self.nodes.len() > len {
            self.known.remove(&self.nodes.pop().unwrap());
        }
    }
}

struct Binding {
    name: String,
    text: String,
    term: Id,
    declared: bool,
}
struct Assertion {
    term: Id,
    text: String,
    name: Option<String>,
}
#[derive(Copy, Clone)]
struct Mark {
    terms: usize,
    bindings: usize,
    assertions: usize,
    variables: usize,
}

#[derive(Default)]
pub(super) struct Theory {
    terms: Terms,
    names: HashMap<String, Id>,
    bindings: Vec<Binding>,
    variables: Vec<Id>,
    assertions: Vec<Assertion>,
    scopes: Vec<Mark>,
    last: Option<Status>,
    model: Option<Model>,
    assumptions: Vec<String>,
}

impl Theory {
    /// The answer to the last check.
    pub(super) fn last(&self) -> Option<&Status> {
        self.last.as_ref()
    }
}

impl Session<'_> {
    pub(super) fn string_command(
        &mut self,
        sx: &Sx<'_>,
        id: u32,
        command: Option<&str>,
        args: &[u32],
    ) -> Option<Result<Option<String>, Error>> {
        if command == Some("set-logic")
            && args.len() == 1
            && matches!(sx.sym(args[0]), Some("QF_S" | "QF_SLIA"))
        {
            if self.strings.is_some()
                || self.env.arithmetic.is_some()
                || self.env.has_declarations()
                || !self.frames.is_empty()
                || !self.solver.assertions().is_empty()
                || !self.objectives.is_empty()
            {
                return Some(Err(sx.err(
                    id,
                    "select a string logic before declarations, scopes and assertions",
                )));
            }
            self.solver.reset();
            self.strings = Some(Box::default());
            return Some(Ok(None));
        }
        let state = self.strings.as_mut()?;
        let Some(command) = command else {
            return Some(Err(sx.err(id, "expected a command")));
        };
        match command {
            "reset" if args.is_empty() => {
                self.strings = None;
                None
            }
            "exit" | "set-option" | "set-info" | "echo" => None,
            "get-option" if args.len() == 1 && sx.sym(args[0]) == Some(":produce-proofs") => {
                Some(Ok(Some("false".into())))
            }
            "get-option" => None,
            "get-info" if args.len() == 1 => {
                let reply = match sx.sym(args[0]) {
                    Some(":reason-unknown") => {
                        let reason = match &state.last {
                            Some(Status::Unknown(u)) => u.to_string(),
                            _ => String::new(),
                        };
                        format!("(:reason-unknown \"{}\")", reason.replace('"', "\"\""))
                    }
                    Some(":decided-by") => format!(
                        "(:decided-by \"{}\")",
                        if matches!(state.last, Some(Status::Sat | Status::Unsat)) {
                            "Strings"
                        } else {
                            ""
                        }
                    ),
                    _ => return None,
                };
                Some(Ok(Some(reply)))
            }
            "check-sat" | "check-sat-assuming" => {
                let limit = self.solver.config().prove.max_propagations;
                let deadline = self.limit.map(|(clock, ticks)| {
                    Deadline::new(clock, clock.now_ticks().saturating_add(ticks))
                });
                let status = state.check(sx, id, command, args, limit, deadline);
                Some(status.map(|answer| Some(self.answer(&answer))))
            }
            _ => Some(state.command(sx, id, command, args)),
        }
    }
}

impl Theory {
    fn invalidate(&mut self) {
        self.last = None;
        self.model = None;
        self.assumptions.clear();
    }
    fn mark(&self) -> Mark {
        Mark {
            terms: self.terms.nodes.len(),
            bindings: self.bindings.len(),
            assertions: self.assertions.len(),
            variables: self.variables.len(),
        }
    }
    fn restore(&mut self, mark: Mark) {
        for b in self.bindings.drain(mark.bindings..) {
            self.names.remove(&b.name);
        }
        self.assertions.truncate(mark.assertions);
        self.variables.truncate(mark.variables);
        self.terms.truncate(mark.terms);
    }

    fn pop(&mut self, n: usize) {
        let at = self.scopes.len() - n;
        if let Some(&mark) = self.scopes.get(at) {
            self.restore(mark);
            self.scopes.truncate(at);
        }
    }

    fn finish_query(&mut self, mark: Mark) {
        let labels = &mut self.bindings[mark.bindings..];
        if labels.is_empty() {
            self.terms.truncate(mark.terms);
            return;
        }
        let map = super::retain_query_terms(
            &mut self.terms.nodes,
            &mut self.terms.known,
            mark.terms,
            labels.iter().map(|b| b.term),
            |n| &n.args,
            |n| Arc::make_mut(&mut n.args),
        );
        for b in labels {
            if b.term >= mark.terms {
                b.term = map[b.term - mark.terms];
                self.names.insert(b.name.clone(), b.term);
            }
        }
    }

    fn bind(&mut self, sx: &Sx<'_>, at: u32, term: Id, declared: bool) -> Result<(), Error> {
        let name = sx.name(at)?;
        if self.names.contains_key(name)
            || matches!(name, "true" | "false" | "re.none" | "re.all" | "re.allchar")
        {
            return Err(sx.err(at, "name is already bound"));
        }
        self.bindings.push(Binding {
            name: name.into(),
            text: sx.text(at).into(),
            term,
            declared,
        });
        self.names.insert(name.into(), term);
        Ok(())
    }

    // A definition can use any earlier term, including a subterm of an
    // old assertion. Keep precisely the base-level bindings and their
    // dependencies. Variables retain their model positions.
    fn reset_assertions(&mut self) {
        self.pop(self.scopes.len());
        self.assertions.clear();
        let len = self.terms.nodes.len();
        if self.variables.len() == len {
            return;
        }
        let mut live = vec![false; len];
        for b in &self.bindings {
            live[b.term] = true;
        }
        for i in (0..len).rev() {
            if live[i] {
                for &arg in self.terms[i].args.iter() {
                    live[arg] = true;
                }
            }
        }
        let kept = live.iter().rposition(|&x| x).map_or(0, |i| i + 1);
        self.terms.truncate(kept);
        if live[..kept].iter().all(|&x| x) {
            return;
        }
        let mut ids = vec![0; kept];
        let nodes = std::mem::take(&mut self.terms).nodes;
        for (i, node) in nodes.into_iter().enumerate() {
            if live[i] {
                let args = node.args.iter().map(|&id| ids[id]).collect();
                ids[i] = self.terms.make(node.op, args, node.sort);
            }
        }
        for b in &mut self.bindings {
            b.term = ids[b.term];
        }
        for id in self.names.values_mut().chain(&mut self.variables) {
            *id = ids[*id];
        }
    }

    fn command(
        &mut self,
        sx: &Sx<'_>,
        id: u32,
        command: &str,
        args: &[u32],
    ) -> Result<Option<String>, Error> {
        let before = self.mark();
        let reply = self.run(sx, id, command, args);
        if reply.is_err() {
            self.restore(before);
        } else if command == "get-value" {
            self.finish_query(before);
        }
        reply
    }

    fn run(
        &mut self,
        sx: &Sx<'_>,
        id: u32,
        command: &str,
        args: &[u32],
    ) -> Result<Option<String>, Error> {
        let arity = || sx.err(id, "wrong number of arguments");
        match (command, args) {
            ("declare-const", [name, kind])
            | ("declare-fun", [name, _, kind])
            | ("define-fun", [name, _, kind, _]) => {
                if args.len() > 2 && sx.list(args[1]) != Some(&[]) {
                    return Err(sx.err(id, "only nullary string bindings are supported"));
                }
                let sort = read::sort(sx, *kind)?;
                let term = if command == "define-fun" {
                    let body = self.read(sx, args[3])?;
                    self.expect(sx, args[3], body, sort)?;
                    body
                } else {
                    if sort == Sort::Reg {
                        return Err(sx.err(*kind, "regular-language variables are not supported"));
                    }
                    let term = self.terms.make(Op::Var(self.variables.len()), vec![], sort);
                    self.variables.push(term);
                    term
                };
                self.bind(sx, *name, term, command != "define-fun")?;
            }
            ("assert", [expr]) => {
                let term = self.read(sx, *expr)?;
                self.expect(sx, *expr, term, Sort::Bool)?;
                let name = named(sx, *expr);
                self.assertions.push(Assertion {
                    term,
                    name: name.map(str::to_string),
                    text: sx.text(*expr).to_owned(),
                });
            }
            ("push" | "pop", [count]) => {
                let n = sx.numeral(*count)? as usize;
                if command == "pop" {
                    if n > self.scopes.len() {
                        return Err(sx.err(*count, "cannot pop past the outermost scope"));
                    }
                    self.pop(n);
                } else {
                    if n > 1_000_000usize.saturating_sub(self.scopes.len()) {
                        return Err(sx.err(*count, "too many scopes"));
                    }
                    for _ in 0..n {
                        self.scopes.push(self.mark());
                    }
                }
            }
            ("reset-assertions", []) => {
                self.reset_assertions();
            }
            ("get-assertions", []) => {
                return Ok(Some(format!(
                    "({})",
                    self.assertions
                        .iter()
                        .map(|a| a.text.as_str())
                        .collect::<Vec<_>>()
                        .join("\n ")
                )));
            }
            ("get-unsat-core" | "get-unsat-assumptions", []) => {
                if !matches!(self.last, Some(Status::Unsat)) {
                    return Err(sx.err(id, "the last check was not unsat"));
                }
                let names = if command == "get-unsat-core" {
                    self.assertions
                        .iter()
                        .filter_map(|a| a.name.as_deref().map(|s| super::Symbol(s).to_string()))
                        .collect::<Vec<_>>()
                        .join(" ")
                } else {
                    self.assumptions.join(" ")
                };
                return Ok(Some(format!("({names})")));
            }
            ("get-model", []) => {
                let model = self
                    .model
                    .as_ref()
                    .ok_or_else(|| sx.err(id, "the last check was not sat"))?;
                let mut answer = String::from("(\n");
                let mut first = true;
                for b in &self.bindings {
                    if b.declared
                        && let Op::Var(i) = self.terms[b.term].op
                    {
                        if !first {
                            answer.push('\n');
                        }
                        first = false;
                        write!(
                            &mut answer,
                            "  (define-fun {} () {} {})",
                            b.text,
                            self.terms[b.term].sort.name(),
                            model[i].text()?
                        )
                        .unwrap();
                    }
                }
                answer.push_str("\n)");
                return Ok(Some(answer));
            }
            ("get-value", [exprs]) => {
                let exprs = sx
                    .list(*exprs)
                    .filter(|xs| !xs.is_empty())
                    .ok_or_else(arity)?;
                let roots = exprs
                    .iter()
                    .map(|&x| self.read(sx, x))
                    .collect::<Result<Vec<_>, _>>()?;
                let model = self
                    .model
                    .as_ref()
                    .ok_or_else(|| sx.err(id, "the last check was not sat"))?;
                let mut work = Work::new(u64::MAX, None);
                let vals = self
                    .terms
                    .evaluate(&roots, model, &mut work)
                    .map_err(|why| Error::Unsupported(why.to_string()))?;
                let mut answer = String::from("(");
                for (i, (&x, v)) in exprs.iter().zip(vals).enumerate() {
                    if i != 0 {
                        answer.push(' ');
                    }
                    write!(&mut answer, "({} {})", sx.text(x), v.text()?).unwrap();
                }
                answer.push(')');
                return Ok(Some(answer));
            }
            ("set-logic", _) => return Err(sx.err(id, "use reset before changing logic")),
            _ => {
                return Err(sx.err(
                    id,
                    "unsupported command or invalid arguments in string session",
                ));
            }
        }
        self.invalidate();
        Ok(None)
    }

    fn check(
        &mut self,
        sx: &Sx<'_>,
        id: u32,
        cmd: &str,
        args: &[u32],
        limit: u64,
        deadline: Option<Deadline<'_>>,
    ) -> Result<Status, Error> {
        let expressions = match (cmd, args) {
            ("check-sat", []) => &[][..],
            ("check-sat-assuming", [xs]) => sx
                .list(*xs)
                .ok_or_else(|| sx.err(*xs, "expected assumptions"))?,
            _ => return Err(sx.err(id, "wrong number of arguments")),
        };
        let before = self.mark();
        let mut roots = self.assertions.iter().map(|a| a.term).collect::<Vec<_>>();
        let mut assumptions = Vec::new();
        for &x in expressions {
            let item = self
                .read(sx, x)
                .and_then(|i| self.expect(sx, x, i, Sort::Bool).map(|_| i));
            match item {
                Ok(term) => {
                    roots.push(term);
                    assumptions.push(sx.text(x).to_string());
                }
                Err(e) => {
                    self.restore(before);
                    return Err(e);
                }
            }
        }
        let mut work = Work::new(limit, deadline);
        let outcome = self.solve(&roots, &mut work).and_then(|r| {
            work.spend(0)?;
            Ok(r)
        });
        self.restore(before);
        self.invalidate();
        self.assumptions = assumptions;
        let status = match outcome {
            Ok(Some(model)) => {
                self.model = Some(model);
                Status::Sat
            }
            Ok(None) => Status::Unsat,
            Err(u) => Status::Unknown(u),
        };
        self.last = Some(status.clone());
        Ok(status)
    }
}

pub(in crate::smtlib) struct Work<'a> {
    limit: u64,
    used: u64,
    deadline: Option<Deadline<'a>>,
}

impl<'a> Work<'a> {
    fn new(limit: u64, deadline: Option<Deadline<'a>>) -> Self {
        Self {
            limit,
            used: 0,
            deadline,
        }
    }

    /// Room for so many steps, for a ground evaluation in another session.
    pub(in crate::smtlib) fn steps(limit: u64) -> Self {
        Self::new(limit, None)
    }

    fn spend(&mut self, n: usize) -> Result<(), Unknown> {
        if self.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
            return Err(Unknown::Deadline);
        }
        if n as u64 > self.limit.saturating_sub(self.used) {
            return Err(Unknown::Budget {
                conflicts: 0,
                propagations: self.used,
            });
        }
        self.used += n as u64;
        if self.used > 64_000_000 {
            return Err(limit());
        }
        Ok(())
    }
}

fn limit() -> Unknown {
    Unknown::Unsupported("string reasoning limit".into())
}
