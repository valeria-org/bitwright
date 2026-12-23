//! DPLL(T) for linear bounds. Reuse an exact tableau through Boolean
//! conflicts. For integer variables, a fractional solution introduces a
//! new complementary pair of bounds. Search and learning continue on the
//! same SAT instance. The work limits bound integer search as well.

use super::{Atom, Context, Error, Expr, HashMap, Number, Unknown, Work, boolean};
use crate::{
    BitVec, SymbolKey,
    expr::OpCode,
    prove::{Limits, sat},
};
#[path = "linear/binary.rs"]
mod binary;
#[path = "linear/channels.rs"]
mod channels;
#[path = "linear/integers.rs"]
mod integers;
#[path = "linear/interval.rs"]
mod interval;
#[path = "linear/lattice.rs"]
mod lattice;
#[path = "linear/layers.rs"]
mod layers;
#[path = "linear/order.rs"]
mod order;
#[path = "linear/projection.rs"]
mod projection;
#[path = "linear/symmetry.rs"]
mod symmetry;
#[path = "linear/tableau.rs"]
mod tableau;
use tableau::{Bound, Tableau};

/// Feasibility of a conjunction without Boolean search. All columns are
/// real and zero-based, and every atom is a mandatory bound. Give each
/// bound its own literal so the tableau can use the normal conflict path.
fn check_conjunction(n: usize, atoms: &[Atom], work: &mut Work<'_>) -> Option<(Tableau, bool)> {
    let mut tab = Tableau::new(n);
    let mut rows = HashMap::new();
    let mut bounds = Vec::with_capacity(2 * atoms.len());
    let mut trail = Vec::with_capacity(atoms.len());
    for a in atoms {
        work.charge(a.row.len() + 1).ok()?;
        let v = *rows
            .entry(a.row.as_ref())
            .or_insert_with(|| tab.add_row(&a.row));
        trail.push(sat::Lit(bounds.len() as u32));
        bounds.push(Some(Bound::new(v, a.lower, a.bound, a.strict)));
        bounds.push(None);
    }
    let conflict = tab.check(&trail, 0, &bounds, work).ok()?.is_some();
    Some((tab, conflict))
}

pub(super) fn inconsistent(n: usize, atoms: &[Atom], work: &mut Work<'_>) -> Option<bool> {
    check_conjunction(n, atoms, work).map(|(_, conflict)| conflict)
}

/// A point satisfying the supplied linear constraints. An infeasible
/// system and an unsupported tableau both yield no candidate.
pub(super) fn real_point(n: usize, atoms: &[Atom], work: &mut Work<'_>) -> Option<Vec<Number>> {
    let (tab, conflict) = check_conjunction(n, atoms, work)?;
    if conflict {
        return None;
    }
    work.charge(n + atoms.len()).ok()?;
    tab.model(n, true).ok()
}

fn flatten(
    cx: &Context,
    mut todo: Vec<(u32, bool)>,
    and: bool,
    budget: &mut usize,
    work: &mut Work<'_>,
) -> Option<Vec<(u32, bool)>> {
    let mut leaves = Vec::new();
    while let Some((id, positive)) = todo.pop() {
        *budget = budget.checked_sub(1)?;
        work.step().ok()?;
        let node = cx.node(id);
        match node.op {
            OpCode::Not => todo.push((node.a, !positive)),
            OpCode::And | OpCode::Or if (node.op == OpCode::And) == (and == positive) => {
                todo.extend([(node.a, positive), (node.b, positive)]);
            }
            _ => leaves.push((id, positive)),
        }
    }
    Some(leaves)
}

#[derive(Debug)]
struct Stop(Unknown);

impl From<Error> for Stop {
    fn from(e: Error) -> Self {
        Self(Unknown::Unsupported(e.to_string()))
    }
}

impl From<Unknown> for Stop {
    fn from(why: Unknown) -> Self {
        Self(why)
    }
}

type Result<T> = std::result::Result<T, Stop>;
type Model = (Vec<Number>, Vec<(SymbolKey, BitVec)>);

#[derive(Clone, Copy)]
pub(super) enum Domain<'a> {
    Integer,
    Real,
    /// One flag per declared or auxiliary variable, excluding the origin.
    Mixed(&'a [bool]),
}

pub(super) enum Input<'a> {
    /// Variable names are available for symmetry detection on pure arithmetic.
    Assertions(Option<&'a [Option<String>]>),
    Relaxation,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn solve(
    cx: &mut Context,
    ps: &[Expr],
    active: &[(&Atom, Expr)],
    n: usize,
    domain: Domain<'_>,
    input: Input<'_>,
    work: &mut Work<'_>,
    cap: usize,
    max_conflicts: u64,
) -> std::result::Result<Option<Model>, Unknown> {
    if matches!(domain, Domain::Integer) {
        for attempt in [binary::attempt, layers::attempt] {
            match attempt(cx, ps, active, n, work, cap, max_conflicts)? {
                integers::Outcome::Infeasible => return Ok(None),
                integers::Outcome::Point(values) => return Ok(Some((values, Vec::new()))),
                integers::Outcome::Open => {}
            }
        }
    }
    let (names, mode) = match input {
        Input::Assertions(names) => (names, boolean::Mode::Check),
        Input::Relaxation => (None, boolean::Mode::Relaxation),
    };
    let mut limits = SearchLimits {
        cap,
        max_conflicts,
        cuts: 16,
        retried: false,
        controls: Vec::new(),
    };
    // Affine tables can eliminate variables. Mixed input needs to
    // retain every integer column throughout branch and bound.
    let plan = if matches!(domain, Domain::Real) {
        channels::Plan::compile(cx, ps, active, n, cap, work)?
    } else {
        None
    };
    if let Some(plan) = &plan
        && let Some(answer) = plan.direct(cx, cap, names.is_some(), work)?
    {
        return Ok(match answer {
            channels::Direct::Conflict => None,
            channels::Direct::Candidate(model) => Some(model),
        });
    }
    loop {
        let plan = plan.as_ref().filter(|_| !limits.retried);
        let roots = plan.map_or(ps, |p| &p.roots);
        let Some(mut encoding) = boolean::encode(cx, roots, active, work, cap, mode)? else {
            return Err(Unknown::Unsupported(
                "unsupported Boolean structure in arithmetic".into(),
            ));
        };
        if plan.is_none()
            && names.is_some()
            && matches!(domain, Domain::Real)
            && order::candidate(cx, ps, active, n, work, max_conflicts)
            && order::attempt(&encoding, active, n, work, cap, max_conflicts)?
        {
            return Ok(None);
        }
        if plan.is_none()
            && names.is_some()
            && matches!(domain, Domain::Real)
            && !limits.retried
            && let Some(point) =
                super::idl::offsets::attempt(&encoding, active, n, work, cap, max_conflicts)?
        {
            return Ok(Some(point));
        }
        if let Some(names) = names
            && matches!(domain, Domain::Integer)
            && !symmetry::reduce(cx, ps, active, names, &mut encoding, cap, work)?
        {
            return Ok(None);
        }
        let expanded: Vec<_>;
        let (atoms, n) = if let Some(plan) = plan {
            limits.controls = plan.bind(&mut encoding, active.len());
            expanded = plan.atoms.iter().map(|(a, e)| (a, *e)).collect();
            (expanded.as_slice(), plan.n)
        } else {
            (active, n)
        };
        let answer = search(encoding, atoms, n, domain, work, &mut limits).and_then(|mut item| {
            if let Some((values, _)) = &mut item
                && let Some(plan) = plan
            {
                plan.restore(values)?;
            }
            Ok(item)
        });
        match answer {
            // Extra rows can make the rational coefficients grow faster.
            // If that happened, retry exactly once on the original rows.
            // Conflict counts, the propagation budget and deadline carry
            // over to the retry.
            Err(Stop(Unknown::Unsupported(_)))
                if (limits.cuts < 16 || plan.is_some()) && !limits.retried =>
            {
                limits.cuts = 0;
                limits.retried = true;
                limits.controls.clear();
            }
            result => return result.map_err(|e| e.0),
        }
    }
}

struct SearchLimits {
    cap: usize,
    max_conflicts: u64,
    cuts: usize,
    retried: bool,
    controls: Vec<(usize, sat::Lit)>,
}

fn search(
    encoding: boolean::Encoding,
    active: &[(&Atom, Expr)],
    n: usize,
    domain: Domain<'_>,
    work: &mut Work<'_>,
    limits: &mut SearchLimits,
) -> Result<Option<Model>> {
    let real = !matches!(domain, Domain::Integer);
    let boolean::Encoding {
        mut sat,
        bounds: atoms,
        symbols,
    } = encoding;
    if !real && !limits.retried && symbols.is_empty() {
        match integers::attempt(&mut sat, &atoms, active, n, work)? {
            integers::Outcome::Point(values) => return Ok(Some((values, Vec::new()))),
            integers::Outcome::Infeasible => return Ok(None),
            integers::Outcome::Open => {}
        }
    }
    let mut domains = if !real && !limits.retried {
        interval::Domains::compile(&atoms, active, n, work)?
    } else {
        None
    };
    let projection = if real {
        projection::Projection::default()
    } else {
        projection::Projection::find(active, &atoms, n, work)?
    };
    let mut tab = Tableau::new(n);
    let mut rows = HashMap::new();
    let mut bounds = Vec::with_capacity(atoms.len());
    for a in atoms {
        let Some((i, neg)) = a else {
            bounds.push(None);
            continue;
        };
        if projection.skip(i) {
            bounds.push(None);
            continue;
        }
        let atom = active[i].0;
        work.charge(atom.row.len())?;
        let v = *rows
            .entry(atom.row.as_ref())
            .or_insert_with(|| projection.add_row(&mut tab, &atom.row));
        let opposite;
        let atom = if neg {
            opposite = atom.opposite(real)?;
            &opposite
        } else {
            atom
        };
        bounds.push(Some(Bound::new(v, atom.lower, atom.bound, atom.strict)));
    }
    // A channel plan can bind a Boolean control to a necessary
    // consequence rather than to an equivalent comparison.
    if limits.controls.is_empty() && !symbols.is_empty() && bounds.len() >= 32 {
        boolean::common_bounds(&mut sat, &bounds, Bound::direction, Bound::weaker, work)?;
    }
    let mut lattice_checks = 0;
    let prior_conflicts = work.conflicts;
    loop {
        let initial = work.conflicts;
        let baseline = sat.propagations;
        let mut previous = 0;
        let budget = Limits {
            conflicts: limits.max_conflicts.saturating_sub(initial),
            propagations: work.limit.saturating_sub(work.propagations),
        };
        let answer = sat.solve_guided(budget, |trail, keep, c, p, hint| {
            work.conflicts = initial + c;
            work.charge((p - previous) as usize)?;
            previous = p;
            if let Some(d) = &mut domains {
                match d.check(trail, keep, work)? {
                    interval::Progress::Stable => {
                        *hint = d.decision(work)?;
                        return Ok(None);
                    }
                    interval::Progress::Lemma(reason) => return Ok(Some(reason)),
                    interval::Progress::Fallback => domains = None,
                }
            }
            let lemma = tab.check(trail, keep, &bounds, work)?;
            if lemma.is_none() && !limits.controls.is_empty() {
                work.charge(limits.controls.len())?;
                *hint = tab.branch(&limits.controls);
            }
            Ok::<_, Stop>(lemma)
        })?;
        work.conflicts = prior_conflicts + sat.conflicts;
        work.charge((sat.propagations - baseline - previous) as usize)?;
        let bits = match answer {
            sat::Answer::Sat(bits) => bits,
            sat::Answer::Unsat => return Ok(None),
            sat::Answer::Unknown => return Err(work.budget().into()),
        };
        work.charge(n)?;
        if let Some(d) = domains.take() {
            if let Some(values) = d.point(work)? {
                return Ok(Some((values, boolean::model(&symbols, &bits))));
            }
            // Keep the learned clauses and restart with full simplex.
            continue;
        }
        // Strict constraints use an infinitesimal internally. Choose
        // a concrete rational witness before testing integrality so
        // even a value of k + epsilon triggers a split if necessary.
        let candidate = match domain {
            Domain::Mixed(_) => Some(tab.model(n, true)?),
            _ => None,
        };
        let fractional = match domain {
            Domain::Integer => tab.fractional(n),
            Domain::Real => None,
            Domain::Mixed(integers) => candidate.as_deref().and_then(|values| {
                values
                    .iter()
                    .copied()
                    .enumerate()
                    .skip(1)
                    .find(|&(i, x)| integers[i - 1] && x.den != 1)
            }),
        };
        if let Some((v, x)) = fractional {
            if sat.num_vars() as usize >= limits.cap {
                return Err(work.budget().into());
            }
            if let Domain::Mixed(integers) = domain
                && lattice_checks < 12
                && n <= 96
                && rows.len() <= 8 * n
            {
                lattice_checks += 1;
                if let Some(clause) = lattice::conflict(&tab, &rows, integers, work)? {
                    if !sat.add_clause(&clause) {
                        return Ok(None);
                    }
                    continue;
                }
            }
            // The new bound is required only when all premises hold.
            // If SAT flips a premise, the cut may become inactive.
            // The integer cuts require every column to be integral.
            if !real
                && limits.cuts > 0
                && let Some((bound, mut causes)) = tab.strengthen(work)?
            {
                work.charge(causes.len())?;
                for lit in &mut causes {
                    *lit = !*lit;
                }
                causes.push(sat::Lit::pos(sat.new_var()));
                sat.add_clause(&causes);
                bounds.push(Some(bound));
                bounds.push(None);
                limits.cuts -= 1;
                continue;
            }
            let floor = x.floor();
            // The initially preferred negative SAT literal rounds toward
            // zero. Always rounding down can follow an unbounded negative
            // ray without encountering a single conflicting assignment.
            sat.new_var();
            let up = Bound::new(v, true, Number::integer(floor + 1), false);
            let down = Bound::new(v, false, Number::integer(floor), false);
            let split = if x.num < 0 { [down, up] } else { [up, down] };
            bounds.extend(split.map(Some));
            continue;
        }
        let mut values = match candidate {
            Some(values) => values,
            None => tab.model(n, real)?,
        };
        projection.restore(&mut values)?;
        return Ok(Some((values, boolean::model(&symbols, &bits))));
    }
}
