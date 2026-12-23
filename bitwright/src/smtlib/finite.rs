//! Propagate unconditional equations, optionally enumerating finite domains.
//!
//! Collect forced equations and disjunctions of equalities. A table entry
//! is usable only when both the argument tuple and its value are known.
//! Propagate those consequences for every product of the selected domains.
//! Only a conflict for every possible choice establishes UNSAT. An open
//! branch gives a trial assignment for exact replay. Unsupported cases and
//! exhausted work leave the question to the general solver.

use super::super::{Atom, DecidedBy, Error, Solver, Status, Unknown, Work};
use super::{Argument, Call, Context, Expr, HashMap, Name, Number, Theory, Val};
use crate::expr::OpCode;

type Values = [Option<Number>];
type Result<T> = core::result::Result<T, ()>;

use super::super::equations::{Literal, Problem};

impl Problem<'_> {
    /// Keep a domain only if *all* disjuncts force the same variable.
    pub(in super::super) fn domain(
        &self,
        l: Literal,
        work: &mut Work<'_>,
    ) -> Option<(usize, Vec<Number>)> {
        self.domain_except(l, work, |_| false)
    }

    /// The caller must prove that every excluded disjunct is false.
    pub(in super::super) fn domain_except(
        &self,
        l: Literal,
        work: &mut Work<'_>,
        excluded: impl Fn(Literal) -> bool,
    ) -> Option<(usize, Vec<Number>)> {
        let mut stack = vec![l];
        let mut var = None;
        let mut values = Vec::new();
        let mut skipped = 0;
        while let Some(node) = stack.pop() {
            work.step().ok()?;
            if stack.len() + values.len() + skipped >= 256 {
                return None;
            }
            if excluded(node) {
                skipped += 1;
                continue;
            }
            if let Some(pair) = self.split(node, false) {
                stack.extend(pair);
                continue;
            }
            let eq = self.equation(node)?;
            let &[(v, Number::ONE)] = &*eq.row else {
                return None;
            };
            if var.replace(v).is_some_and(|x| x != v) {
                return None;
            }
            values.push(eq.bound);
        }
        values.sort_unstable();
        values.dedup();
        Some((var? as usize, values))
    }

    /// Only known inputs determine a truth value. Leave arbitrary
    /// Booleans and unsupported expressions unassigned.
    fn truth(
        &self,
        id: u32,
        vars: &Values,
        work: &mut Work<'_>,
        depth: u8,
    ) -> Result<Option<bool>> {
        if depth == 0 {
            return Ok(None);
        }
        work.step().map_err(|_| ())?;
        let n = self.cx.node(id);
        if n.width != 1 {
            return Ok(None);
        }
        let get = |child, work: &mut Work<'_>| self.truth(child, vars, work, depth - 1);
        Ok(match n.op {
            OpCode::Const => self.cx.const_val(id).map(|v| !v.is_zero()),
            OpCode::Sym => {
                let Some(a) = self.bound(Literal(id, true)) else {
                    return Ok(None);
                };
                let Some(v) = eval(&a.row, Number::ZERO, vars, work)? else {
                    return Ok(None);
                };
                Some(if v == a.bound {
                    !a.strict
                } else {
                    (v > a.bound) == a.lower
                })
            }
            OpCode::Not => get(n.a, work)?.map(|x| !x),
            OpCode::Select => match get(n.a, work)? {
                Some(c) => get(if c { n.b } else { n.c }, work)?,
                None => None,
            },
            OpCode::And | OpCode::Or | OpCode::Eq | OpCode::Ne | OpCode::Xor => {
                let a = get(n.a, work)?;
                if (n.op == OpCode::And && a == Some(false))
                    || (n.op == OpCode::Or && a == Some(true))
                {
                    return Ok(a);
                }
                let b = get(n.b, work)?;
                match n.op {
                    OpCode::And if a == Some(false) || b == Some(false) => Some(false),
                    OpCode::Or if a == Some(true) || b == Some(true) => Some(true),
                    OpCode::And | OpCode::Or => a.and(b),
                    _ => a.zip(b).map(|(x, y)| (x == y) == (n.op == OpCode::Eq)),
                }
            }
            _ => None,
        })
    }
}

fn eval(
    row: &[(u32, Number)],
    mut value: Number,
    vars: &Values,
    work: &mut Work<'_>,
) -> Result<Option<Number>> {
    work.charge(row.len()).map_err(|_| ())?;
    for &(v, c) in row {
        let Some(x) = vars[v as usize] else {
            return Ok(None);
        };
        value = value.add_product(c, x).map_err(|_| ())?;
    }
    Ok(Some(value))
}

enum Step {
    Pending,
    Stable,
    Changed(usize),
    Conflict,
}

fn assign(vars: &mut Values, v: usize, value: Number) -> Step {
    match vars[v] {
        Some(x) if x != value => Step::Conflict,
        Some(_) => Step::Stable,
        None => {
            vars[v] = Some(value);
            Step::Changed(v)
        }
    }
}

/// Solve exactly for the last unassigned term. A nonintegral solution
/// to an integer equation refutes the branch.
fn enforce(eq: &Atom, vars: &mut Values, real: bool, work: &mut Work<'_>) -> Result<Step> {
    let mut missing = None;
    let mut total = Number::ZERO;
    work.charge(eq.row.len()).map_err(|_| ())?;
    for &(v, c) in eq.row.iter() {
        let v = v as usize;
        if let Some(x) = vars[v] {
            total = total.add_product(c, x).map_err(|_| ())?;
        } else if missing.replace((v, c)).is_some() {
            return Ok(Step::Pending);
        }
    }
    let Some((v, c)) = missing else {
        return Ok(if total == eq.bound {
            Step::Stable
        } else {
            Step::Conflict
        });
    };
    let x = eq
        .bound
        .plus(total.negate().map_err(|_| ())?)
        .and_then(|d| d.divide(c))
        .map_err(|_| ())?;
    if !real && x.den != 1 {
        return Ok(Step::Conflict);
    }
    Ok(assign(vars, v, x))
}

enum Rule {
    Equation(Atom),
    Choice(u32, Atom, Atom),
}

struct Read<'a> {
    args: &'a [Argument],
    result: usize,
    table: &'a HashMap<Vec<Number>, Number>,
}

impl Read<'_> {
    fn lookup(
        &self,
        vars: &mut Values,
        args: &mut Vec<Number>,
        work: &mut Work<'_>,
    ) -> Result<Step> {
        args.clear();
        work.charge(self.args.len()).map_err(|_| ())?;
        for arg in self.args {
            let Argument::Numeric(f) = arg else {
                return Ok(Step::Stable);
            };
            let Some(x) = eval(&f.row, f.offset, vars, work)? else {
                return Ok(Step::Pending);
            };
            args.push(x);
        }
        Ok(self
            .table
            .get(args)
            .map_or(Step::Stable, |&v| assign(vars, self.result, v)))
    }
}

impl Problem<'_> {
    /// Index the tasks that may gain a consequence when a variable is
    /// fixed. Static rows and lookup keys need no further rescanning.
    fn dependents(
        &self,
        rules: &[Rule],
        reads: &[Read<'_>],
        work: &mut Work<'_>,
    ) -> Result<Vec<Vec<usize>>> {
        let mut watchers = vec![Vec::new(); self.t.variables.len() + 1];
        let mut row = |id: usize, r: &[(u32, Number)]| {
            for &(v, _) in r {
                let v = &mut watchers[v as usize];
                if v.last() != Some(&id) {
                    v.push(id);
                }
            }
        };
        for (i, rule) in rules.iter().enumerate() {
            match rule {
                Rule::Equation(a) => {
                    work.charge(a.row.len()).map_err(|_| ())?;
                    row(i, &a.row);
                }
                Rule::Choice(id, a, b) => {
                    work.charge(a.row.len() + b.row.len()).map_err(|_| ())?;
                    row(i, &a.row);
                    row(i, &b.row);
                    let mut stack = vec![*id];
                    let mut seen = crate::hash::IdSet::default();
                    while let Some(node) = stack.pop() {
                        work.step().map_err(|_| ())?;
                        if !seen.insert(node) {
                            continue;
                        }
                        if let Some(a) = self.bound(Literal(node, true)) {
                            work.charge(a.row.len()).map_err(|_| ())?;
                            row(i, &a.row);
                        } else {
                            stack.extend(self.cx.node(node).children());
                        }
                    }
                }
            }
        }
        for (i, r) in reads.iter().enumerate() {
            for a in r.args {
                if let Argument::Numeric(f) = a {
                    work.charge(f.row.len()).map_err(|_| ())?;
                    row(i + rules.len(), &f.row);
                }
            }
        }
        Ok(watchers)
    }

    fn propagate(&self, rule: &Rule, vars: &mut Values, work: &mut Work<'_>) -> Result<Step> {
        let eq = match rule {
            Rule::Equation(eq) => eq,
            Rule::Choice(id, t, f) => match self.truth(*id, vars, work, 64)? {
                Some(true) => t,
                Some(false) => f,
                None => return Ok(Step::Pending),
            },
        };
        enforce(eq, vars, self.t.real, work)
    }
}

struct Rows<'a> {
    tables: HashMap<Name, HashMap<Vec<Number>, Number>>,
    pending: Vec<(&'a Call, usize)>,
}

struct Plan<'a> {
    initial: Vec<Option<Number>>,
    rules: Vec<Rule>,
    reads: Vec<Read<'a>>,
    goals: Vec<Literal>,
    domains: std::collections::BTreeMap<usize, Vec<Number>>,
    cases: u64,
}

enum Trial {
    Impossible,
    Candidate(Vec<Number>),
}

impl Problem<'_> {
    fn rows(&self, initial: &Values, work: &mut Work<'_>) -> Result<Rows<'_>> {
        let Some(f) = &self.t.functions else {
            return Ok(Rows {
                tables: HashMap::new(),
                pending: Vec::new(),
            });
        };
        let mut tables: HashMap<Name, HashMap<Vec<Number>, Number>> = HashMap::new();
        let mut pending = Vec::new();
        for (call, result) in &f.calls {
            work.charge(call.args.len() + 1).map_err(|_| ())?;
            let Val::Arithmetic(i) = *result else {
                continue;
            };
            let Some(v) = self.t.terms[i as usize].variable() else {
                continue;
            };
            if let Some(value) = initial[v]
                && let Some(args) = call
                    .args
                    .iter()
                    .map(|a| match a {
                        Argument::Numeric(f) if f.row.is_empty() => Some(f.offset),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()
            {
                tables
                    .entry(call.name.clone())
                    .or_default()
                    .insert(args, value);
            } else {
                pending.push((call, v));
            }
        }
        Ok(Rows { tables, pending })
    }

    fn trial(&self, roots: &[Expr], work: &mut Work<'_>, limit: u64) -> Result<Trial> {
        let mut initial = vec![None; self.t.variables.len() + 1];
        let mut domains = std::collections::BTreeMap::new();
        let mut rules = Vec::new();
        let mut goals = Vec::new();
        let mut stack: Vec<_> = roots.iter().map(|r| Literal(r.index(), true)).collect();
        let mut seen = crate::hash::IdSet::default();
        while let Some(root) = stack.pop() {
            if !seen.insert((u64::from(root.0) << 1) | u64::from(root.1)) {
                continue;
            }
            work.step().map_err(|_| ())?;
            if let Some(eq) = self.equation(root) {
                if eq.row.len() == 1 {
                    if matches!(
                        enforce(&eq, &mut initial, self.t.real, work)?,
                        Step::Conflict
                    ) {
                        return Ok(Trial::Impossible);
                    }
                } else {
                    rules.push(Rule::Equation(eq));
                }
            } else if let Some(pair) = self.split(root, true) {
                stack.extend(pair);
            } else if let Some((v, choices)) = self.domain(root, work) {
                domains.insert(v, choices);
            } else {
                let Literal(id, sign) = self.signed(root);
                let n = self.cx.node(id);
                if n.op == OpCode::Select
                    && let Some(a) = self.equation(Literal(n.b, sign))
                    && let Some(b) = self.equation(Literal(n.c, sign))
                {
                    rules.push(Rule::Choice(n.a, a, b));
                } else {
                    goals.push(root);
                }
            }
        }
        // A single trial is enough when there are no domain choices.
        // Leave unconstrained inequalities to the regular search.
        if domains.is_empty() && !initial.iter().any(Option::is_some) {
            return Err(());
        }
        let cases = domains
            .values()
            .try_fold(1u64, |acc, d| acc.checked_mul(d.len() as u64))
            .ok_or(())?;
        if cases > limit.min(4096) {
            return Err(());
        }
        let rows = self.rows(&initial, work)?;
        let reads: Vec<_> = rows
            .pending
            .into_iter()
            .filter_map(|(call, result)| {
                Some(Read {
                    args: &call.args,
                    result,
                    table: rows.tables.get(&call.name)?,
                })
            })
            .collect();
        if reads.is_empty() && rules.is_empty() && domains.is_empty() {
            return Err(());
        }
        let plan = Plan {
            initial,
            rules,
            goals,
            reads,
            domains,
            cases,
        };
        self.enumerate(plan, work)
    }

    fn enumerate(&self, plan: Plan<'_>, work: &mut Work<'_>) -> Result<Trial> {
        let Plan {
            initial,
            rules,
            reads,
            domains,
            goals,
            cases,
        } = plan;
        let watchers = self.dependents(&rules, &reads, work)?;
        let mut args = Vec::new();
        let jobs = rules.len() + reads.len();
        let mut stack = Vec::with_capacity(jobs);
        let mut waiting = vec![false; jobs];
        'case: for mut code in 0..cases {
            work.charge(initial.len()).map_err(|_| ())?;
            let mut vars = initial.clone();
            for (&v, choices) in &domains {
                let n = choices.len() as u64;
                if matches!(
                    assign(&mut vars, v, choices[(code % n) as usize]),
                    Step::Conflict
                ) {
                    continue 'case;
                }
                code /= n;
            }
            // Only a task which is still waiting can be queued again.
            // An assigned value is final within this branch.
            work.charge(jobs).map_err(|_| ())?;
            waiting.fill(false);
            stack.clear();
            stack.extend(0..jobs);
            while let Some(i) = stack.pop() {
                work.step().map_err(|_| ())?;
                let step = if let Some(rule) = rules.get(i) {
                    self.propagate(rule, &mut vars, work)?
                } else {
                    reads[i - rules.len()].lookup(&mut vars, &mut args, work)?
                };
                match step {
                    Step::Pending => waiting[i] = true,
                    Step::Stable => {}
                    Step::Conflict => continue 'case,
                    Step::Changed(v) => {
                        work.charge(watchers[v].len()).map_err(|_| ())?;
                        for &task in &watchers[v] {
                            if std::mem::take(&mut waiting[task]) {
                                stack.push(task);
                            }
                        }
                    }
                }
            }
            for goal in &goals {
                if self.truth(goal.0, &vars, work, 64)? == Some(!goal.1) {
                    continue 'case;
                }
            }
            return Ok(Trial::Candidate(
                vars.into_iter().map(Option::unwrap_or_default).collect(),
            ));
        }
        Ok(Trial::Impossible)
    }
}

impl Theory {
    pub(in crate::smtlib::import::arithmetic) fn try_finite(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        ps: &[Expr],
        work: &mut Work<'_>,
    ) -> core::result::Result<Option<Status>, Error> {
        if self.variables.len() > 8192 || ps.len() > 16384 || work.limit != u64::MAX {
            return Ok(None);
        }
        let budget = solver
            .config()
            .prove
            .max_conflicts
            .saturating_sub(work.conflicts);
        let tables = self.applications() >= 2;
        if !tables {
            // Look for a chain of equations before paying for the general
            // search. This is especially helpful with changing assumptions.
            let p = Problem { cx, t: self };
            if !self.linear
                || self.has_arrays()
                || !ps
                    .iter()
                    .take(16)
                    .any(|e| p.equation(Literal(e.index(), true)).is_some())
            {
                return Ok(None);
            }
        }
        let budget = if tables { budget } else { budget.min(128) };
        let mut trial = Work::new(if tables { 8_000_000 } else { 500_000 }, work.deadline);
        let outcome = Problem { cx, t: self }.trial(ps, &mut trial, budget);
        work.propagations = work.propagations.saturating_add(trial.propagations);
        if work.expired() {
            return Ok(Some(solver.arithmetic_unknown(Unknown::Deadline)));
        }
        let values = match outcome {
            Err(()) => return Ok(None),
            Ok(Trial::Impossible) => {
                return solver.arithmetic_decision(
                    cx,
                    ps,
                    Err((0..ps.len()).collect()),
                    DecidedBy::Linear,
                );
            }
            Ok(Trial::Candidate(values)) => values,
        };
        // A branch can leave arbitrary Boolean symbols or free table
        // entries open. Check the original formula before accepting this
        // numeric candidate. The normal congruence pass must follow.
        let mut model = Vec::new();
        for id in cx.symbols_in(ps)? {
            let Some(&i) = self.by_symbol.get(&id) else {
                return Ok(None);
            };
            let Ok(value) = self.atoms[i].0.holds(&values) else {
                return Ok(None);
            };
            let key = cx.symbol_key(id).expect("live comparison");
            model.push((key.clone(), crate::BitVec::from_bool(value)));
        }
        if work.expired() {
            return Ok(Some(solver.arithmetic_unknown(Unknown::Deadline)));
        }
        let status = solver.arithmetic_decision(cx, ps, Ok(model), DecidedBy::Linear)?;
        if status == Some(Status::Sat) {
            self.values = values;
        }
        Ok(status)
    }
}
