//! Refute mandatory bounds over complete finite domains of powers.
//!
//! If c*x^d is constrained to one of the values a_i, every real solution
//! induces a choice x^d = a_i/c. The Cartesian product of such choices may
//! include infeasible tuples. Refutation requires a violated asserted bound
//! at every tuple, without taking any roots or relying on model proposals.

use super::{Atom, Domains, Factors, Number, Unknown, Work, sparse::Sparse};
use std::collections::BTreeMap;

type Polynomial = Sparse<32, 20>;

struct Power {
    degree: usize,
    stride: usize,
    values: Vec<Number>,
}

// Sparse keys are sorted, so each run is a complete power of one axis.
// A missing axis or leftover exponent makes this bound unusable.
fn violates(
    p: &Polynomial,
    strict: bool,
    powers: &BTreeMap<u8, Power>,
    tuple: usize,
    room: &mut usize,
) -> Option<bool> {
    *room = room.checked_sub(1)?;
    let mut total = Number::ZERO;
    for (term, &c) in &p.0 {
        *room = room.checked_sub(1 + term.len())?;
        let mut v = c;
        for run in term.chunk_by(|x, y| x == y) {
            let Some(power) = powers.get(&run[0]) else {
                return Some(false);
            };
            if !run.len().is_multiple_of(power.degree) {
                return Some(false);
            }
            let factor = power.values[(tuple / power.stride) % power.values.len()];
            for _ in 0..run.len() / power.degree {
                v = v.times(factor).ok()?;
            }
        }
        total = total.plus(v).ok()?;
    }
    // Sparse::asserted normalizes both directions to p >= 0 or p > 0.
    Some(total.num < 0 || (strict && total.num == 0))
}

fn prove(
    bounds: &[Atom],
    domains: &Domains,
    live: &[bool],
    rows: &[(usize, &Factors)],
    room: &mut usize,
    work: &Work<'_>,
    independent: bool,
) -> Option<bool> {
    *room = room.checked_sub(live.len() + rows.len() + bounds.len())?;
    let mut free = live.to_vec();
    for &(i, _) in rows {
        // On a retry, an explicitly enumerated product column can
        // stand for itself. Dropping its defining identity enlarges
        // the search space and keeps every actual solution.
        free[i] = independent && domains.contains_key(&(i as u32));
    }
    let mut columns = vec![None; live.len()];
    for (i, active) in free.into_iter().enumerate().skip(1) {
        if active {
            let mut p = Polynomial::default();
            p.add(vec![u8::try_from(i).ok()?], Number::ONE, room)?;
            columns[i] = Some(p);
        }
    }
    for &(i, pair) in rows {
        if work.expired() {
            return None;
        }
        if columns[i].is_none() {
            columns[i] = Polynomial::multiply(pair, &columns, room);
        }
    }
    let mut powers = BTreeMap::new();
    let mut size = 1usize;
    for (i, column) in columns.iter().enumerate() {
        let (Some(p), Some(options)) = (column, domains.get(&(i as u32))) else {
            continue;
        };
        let Some((term, &c)) = p.0.first_key_value() else {
            continue;
        };
        if p.0.len() != 1
            || term.is_empty()
            || !term.iter().all(|&x| x == term[0])
            || powers.contains_key(&term[0])
        {
            continue;
        }
        let stride = size;
        size = size.checked_mul(options.len())?;
        if !(1..=256).contains(&size) {
            return None;
        }
        *room = room.checked_sub(options.len())?;
        let values = options
            .iter()
            .map(|x| x.divide(c).ok())
            .collect::<Option<_>>()?;
        powers.insert(
            term[0],
            Power {
                degree: term.len(),
                stride,
                values,
            },
        );
    }
    if powers.is_empty() {
        return Some(false);
    }
    let mut tests = Vec::new();
    for a in bounds {
        if work.expired() {
            return None;
        }
        if let Some(p) = Polynomial::asserted(a, &columns, room) {
            tests.push((p, a.strict));
        }
    }
    'next: for tuple in 0..size {
        if work.expired() {
            return None;
        }
        for (p, strict) in &tests {
            if violates(p, *strict, &powers, tuple, room)? {
                continue 'next;
            }
        }
        return Some(false);
    }
    Some(true)
}

pub(super) fn refutes(
    bounds: &[Atom],
    domains: &Domains,
    live: &[bool],
    rows: &[(usize, &Factors)],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if domains.is_empty()
        || domains.len() > 8
        || bounds.is_empty()
        || bounds.len() > 128
        || live.len() > 256
        || rows.len() > 64
        || !rows.iter().any(|&(i, _)| domains.contains_key(&(i as u32)))
    {
        return Ok(false);
    }
    let cap = ((work.limit.saturating_sub(work.propagations) / 16).min(32_768)) as usize;
    if cap < 4096 {
        return Ok(false);
    }
    let mut room = cap;
    let mut result = prove(bounds, domains, live, rows, &mut room, work, false);
    // Keep every identity in the original pass. A shifted or summed
    // factor may yield a finite column without a monomial expansion.
    if result == Some(false)
        && rows.iter().any(|&(i, (x, y))| {
            domains.contains_key(&(i as u32))
                && (x.offset.num != 0 || y.offset.num != 0 || x.row.len() != 1 || y.row.len() != 1)
        })
    {
        result = prove(bounds, domains, live, rows, &mut room, work, true);
    }
    work.charge(cap - room)?;
    if work.expired() {
        return Err(Unknown::Deadline);
    }
    Ok(result == Some(true))
}
