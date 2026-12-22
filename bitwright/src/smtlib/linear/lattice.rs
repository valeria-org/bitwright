//! Equalities can require a fractional difference between two integers
//! even when every input comparison mentions real variables. Eliminate
//! the continuous columns first, then test the resulting Diophantine
//! equations with the same integer column operations as in QF_LIA.

use super::super::number::gcd;
use super::{Atom, HashMap, Number, Result, Tableau, Work, integers, sat::Lit};

/// Index zero is the right hand side. Discarding a row on overflow
/// weakens the test and leaves the original tableau unchanged.
fn eliminate(
    mut row: Vec<Number>,
    basis: &mut [Option<Vec<Number>>],
    integral: &[bool],
) -> Option<Atom> {
    for (j, &integer) in integral.iter().enumerate() {
        let v = j + 1;
        let c = row[v];
        if integer || c == Number::ZERO {
            continue;
        }
        if let Some(pivot) = &basis[v] {
            let k = c.negate().ok()?;
            for (dst, &x) in row.iter_mut().zip(pivot) {
                *dst = dst.add_product(k, x).ok()?;
            }
        } else {
            for x in &mut row {
                *x = x.divide(c).ok()?;
            }
            basis[v] = Some(row);
            return None;
        }
    }
    let scale = row
        .iter()
        .try_fold(1i128, |d, c| (d / gcd(d, c.den)).checked_mul(c.den))?;
    let mut terms = Vec::new();
    for (v, &x) in row.iter().enumerate().skip(1) {
        if x != Number::ZERO {
            debug_assert!(integral[v - 1]);
            terms.push((v as u32, x.times(Number::integer(scale)).ok()?));
        }
    }
    Some(Atom {
        row: terms.into(),
        bound: row[0].times(Number::integer(scale)).ok()?,
        lower: true,
        strict: false,
    })
}

pub(super) fn conflict(
    tab: &Tableau,
    rows: &HashMap<&[(u32, Number)], usize>,
    integral: &[bool],
    work: &mut Work<'_>,
) -> Result<Option<Vec<Lit>>> {
    work.charge(rows.len())?;
    let mut fixed: Vec<_> = rows
        .iter()
        .filter_map(|(&row, &v)| Some((v, row, tab.fixed(v)?)))
        .collect();
    if fixed.is_empty() {
        return Ok(None);
    }
    let n = integral.len() + 1;
    let cost = fixed.len() * n * n;
    if cost as u64 > work.limit.saturating_sub(work.propagations) / 8 {
        return Ok(None);
    }
    fixed.sort_unstable_by_key(|&(v, row, _)| (row.len(), v));
    let mut basis = vec![None; n];
    let mut clauses = Vec::new();
    let mut equations = Vec::new();
    for (_, terms, (rhs, reasons)) in fixed {
        work.charge(n * n)?;
        let mut row = vec![Number::ZERO; n];
        row[0] = rhs;
        for &(v, c) in terms {
            row[v as usize] = c;
        }
        clauses.extend(reasons.map(|l| !l));
        if let Some(eq) = eliminate(row, &mut basis, integral) {
            equations.push(eq);
        }
    }
    if equations.is_empty() || !integers::inconsistent(&equations, n, work)? {
        return Ok(None);
    }
    clauses.sort_unstable_by_key(|l| l.0);
    clauses.dedup();
    Ok(Some(clauses))
}
