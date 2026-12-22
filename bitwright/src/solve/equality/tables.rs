//! Refute closed, finite function tables before bit-blasting them.
//!
//! The domain must be forced by actual disjunctions of equalities to
//! pairwise distinct values. Every argument tuple must have a bounded
//! result. Nested calls then stay in that domain by induction. An
//! uninterpreted sort itself need not have finite cardinality.
//!
//! All deductions below are necessary conditions. An open branch, a
//! partial table or any exhausted limit leaves the ordinary solver in
//! charge. In particular this module never manufactures a SAT model.

mod compile;
mod extract;
mod search;
mod witness;

use super::{Counter, Formula, IdMap, IdSet, Meter, sat};

type Var = usize;
type Mask = u16;
const NONE: usize = usize::MAX;
const MAX_SIZE: usize = 12;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Test {
    x: Var,
    y: Var,
    equal: bool,
}

#[derive(Clone, Copy)]
struct Call {
    table: usize,
    args: [Var; 3],
}

struct Table {
    arity: usize,
    entries: Vec<Var>,
}

struct Input {
    size: usize,
    /// Domain labels first, followed by free symbols and calls in DAG order.
    terms: Vec<Option<Call>>,
    tables: Vec<Table>,
    clauses: Vec<Vec<Test>>,
}

struct Work<'a, 'b> {
    meter: &'a mut Meter<'b>,
    left: usize,
    failures: usize,
    space: usize,
}

// Keep an exhausted search distinct from a refutation, including in
// helper functions that can also encounter unsupported shapes.
#[derive(Debug)]
struct Open;
type Result<T> = core::result::Result<T, Open>;

impl Work<'_, '_> {
    fn charge(&mut self, n: usize) -> Result<()> {
        self.left = self.left.checked_sub(n).ok_or(Open)?;
        self.meter
            .charge(Counter::PassWork, n as u64)
            .map_err(|_| Open)
    }

    fn reserve(&mut self, n: usize) -> Result<()> {
        self.space = self.space.checked_sub(n).ok_or(Open)?;
        self.charge(n)
    }

    fn conflict(&mut self) -> Result<()> {
        self.failures = self.failures.checked_sub(1).ok_or(Open)?;
        Ok(())
    }
}

pub(super) fn refute(
    f: &Formula,
    cap: usize,
    allowance: &mut sat::Limits,
    meter: &mut Meter<'_>,
) -> bool {
    if !f.guards.is_empty()
        || !(32..=24_000).contains(&f.applications.len())
        || !(32..=24_000).contains(&f.equalities.len())
        || f.constants.len() > cap.min(32_768)
        || f.constants[2..].iter().any(|&fixed| fixed)
    {
        return false;
    }
    let limit = (allowance.propagations / 4).min(24_000_000) as usize;
    let failures = (allowance.conflicts / 4).min(6000) as usize;
    if limit == 0 || failures == 0 {
        return false;
    }
    let mut work = Work {
        meter,
        left: limit,
        failures,
        space: cap.min(1_000_000),
    };
    let run = |work: &mut Work<'_, '_>| {
        let Some(input) = extract::read(f, work)? else {
            return Ok(true);
        };
        let plan = compile::build(input, work)?;
        plan.refuted(work)
    };
    let answer = run(&mut work);
    allowance.propagations -= (limit - work.left) as u64;
    allowance.conflicts -= (failures - work.failures) as u64;
    matches!(answer, Ok(true))
}

#[cfg(test)]
mod tests;
