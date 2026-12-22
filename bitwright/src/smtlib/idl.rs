//! Specialized graph algorithms when every atom is a difference.
use super::{
    Atom, BinOp, Context, Deadline, DecidedBy, Error, Expr, Number, Solver, Status, Theory,
    Unknown, Work, boolean, large, number::gcd,
};
#[path = "idl/choices.rs"]
mod choices;
#[path = "idl/graph.rs"]
mod graph;
#[path = "idl/rational.rs"]
mod rational;
use rational::Bound;

/// value[to] <= value[from] + bound.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct Edge {
    from: u32,
    to: u32,
    bound: i128,
}

impl Edge {
    fn opposite(self) -> Self {
        Self {
            from: self.to,
            to: self.from,
            bound: -1 - self.bound,
        }
    }
}

impl Atom {
    fn difference(&self) -> Result<Bound, Error> {
        let (mut to, mut from) = match *self.row {
            [(x, Number::ONE)] => (x, 0),
            [(x, Number::ONE), (y, Number::MINUS_ONE)] => (x, y),
            _ => {
                return Err(Error::Unsupported(
                    "expression outside difference logic".into(),
                ));
            }
        };
        let bound = if self.lower {
            std::mem::swap(&mut from, &mut to);
            self.bound.negate()?
        } else {
            self.bound
        };
        Ok(Bound {
            from,
            to,
            bound,
            strict: self.strict,
        })
    }

    pub(super) fn validate_difference(&self, real: bool) -> Result<(), Error> {
        let edge = self.difference()?;
        if !real {
            edge.scaled(1)?;
        }
        Ok(())
    }
}

/// Scale real differences once for all choices of atom polarities.
pub(super) fn edges(
    active: &[(&Atom, Expr)],
    real: bool,
    n: usize,
) -> Result<(i128, Vec<(Edge, Expr)>), Error> {
    let bounds = active
        .iter()
        .map(|&(a, v)| Ok((a.difference()?, v)))
        .collect::<Result<Vec<_>, Error>>()?;
    let scale = if real {
        let denominator = bounds.iter().try_fold(1, |d, (e, _)| e.denominator(d))?;
        denominator.checked_mul(n as i128 + 2).ok_or_else(large)?
    } else {
        1
    };
    let edges = bounds
        .into_iter()
        .map(|(e, v)| Ok((e.scaled(scale)?, v)))
        .collect::<Result<_, Error>>()?;
    Ok((scale, edges))
}

fn overflow() -> Unknown {
    Unknown::Unsupported("integer difference needs a larger distance".into())
}

impl Theory {
    /// Search Boolean assignments and separate inconsistent ones with a
    /// valid clause for each negative cycle. Keep the clauses local to
    /// this check, after the user's assumptions. A core may omit these
    /// extra assumptions because each is valid in integer arithmetic.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_differences(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        ps: &[Expr],
        assumptions: &[Expr],
        active: &[(Edge, Expr)],
        scale: i128,
        deadline: Option<Deadline<'_>>,
    ) -> Result<Status, Error> {
        let cfg = solver.config().prove;
        let mut work = graph::Work {
            conflicts: 0,
            propagations: 0,
            limit: cfg.max_propagations,
            deadline,
        };
        if solver.config().backend.is_none()
            && !cfg.certificate
            && let Some(result) = choices::trial(
                cx,
                ps,
                active,
                self.variables.len() + 1,
                &mut work,
                cfg.max_nodes,
                cfg.max_conflicts,
            )
        {
            let result = if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                Err(Unknown::Deadline)
            } else {
                result
            };
            let mut witness = None;
            let decision = match result {
                Err(why) => {
                    let status = Status::Unknown(why);
                    solver.arithmetic_answer(&status, DecidedBy::Difference);
                    return Ok(status);
                }
                Ok((graph::ResultOfCheck::Model(model), mut assignment)) => {
                    assignment.reserve(active.len());
                    for &(e, symbol) in active {
                        let key = cx
                            .symbol_key(cx.symbol_id(symbol)?.expect("atom"))
                            .expect("active atom");
                        assignment.push((key.clone(), crate::BitVec::from_bool(e.holds(&model))));
                    }
                    witness = Some(model);
                    Ok(assignment)
                }
                Ok((graph::ResultOfCheck::Conflict(core), _)) => Err(core),
            };
            if let Some(status) =
                solver.arithmetic_decision(cx, ps, decision, DecidedBy::Difference)?
            {
                if let Some(model) = witness {
                    self.values = model.into_iter().map(|n| Number::new(n, scale)).collect();
                }
                return Ok(status);
            }
        }
        // A Boolean candidate can replace solver.model before we know
        // whether it admits any numeric interpretation.
        self.values.clear();
        let mut pinned = assumptions.to_vec();
        let mut edges = Vec::with_capacity(active.len());
        let status = loop {
            let status = solver.check_within(cx, &pinned, deadline)?;
            if status != Status::Sat {
                break status;
            }
            edges.clear();
            for &(edge, var) in active {
                let v = solver.value(cx, var)?.expect("Boolean model");
                edges.push(if v.is_zero() { edge.opposite() } else { edge });
            }
            let result = graph::check(self.variables.len() + 1, &edges, &mut work);
            if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                break Status::Unknown(Unknown::Deadline);
            }
            match result {
                Err(why) => break Status::Unknown(why),
                Ok(graph::ResultOfCheck::Model(model)) => {
                    // Verify the exact edges of this Boolean assignment,
                    // including those selected by false comparisons.
                    if !edges.iter().all(|e| e.holds(&model)) {
                        break Status::Unknown(Unknown::Unsupported(
                            "invalid difference model".into(),
                        ));
                    }
                    self.values = model.into_iter().map(|n| Number::new(n, scale)).collect();
                    break Status::Sat;
                }
                Ok(graph::ResultOfCheck::Conflict(cycle)) => {
                    if work.conflicts >= cfg.max_conflicts {
                        break Status::Unknown(work.budget());
                    }
                    work.conflicts += 1;
                    let mut clause = cx.bool(false)?;
                    for i in cycle {
                        let (edge, var) = active[i];
                        let lit = if edges[i] == edge { cx.not(var)? } else { var };
                        clause = cx.bin(BinOp::Or, clause, lit)?;
                    }
                    pinned.push(clause);
                }
            }
        };
        solver.arithmetic_answer(&status, DecidedBy::Difference);
        Ok(status)
    }
}
