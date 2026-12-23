//! Refute a sum of shared bounds before constructing component graphs.
//! Subtracting any multiple of an unconditional equation preserves a
//! bound. This often replaces costs by differences between consecutive
//! states, which cancel when several rows are added.

use super::{Atom, Clause, Work, terms};

#[derive(Default, Clone, Copy)]
struct Column<'a> {
    lower: Option<i128>,
    upper: Option<i128>,
    pivot: Option<(&'a Atom, i128)>,
}

pub(super) fn infeasible(
    rows: &[Atom],
    groups: &[Vec<Clause>],
    n: usize,
    work: &mut Work<'_>,
) -> Option<bool> {
    // Limit this optional pass to a fraction of the remaining budget.
    // The limit check also bounds each scan of the accumulated row.
    if n.checked_mul(rows.len())? as u64 > work.limit.saturating_sub(work.propagations) / 8 {
        return None;
    }
    let mut columns = vec![Column::default(); n];
    for clause in groups.iter().flatten() {
        let [branch] = &clause[..] else { continue };
        for test in branch {
            let a = &test.atom;
            work.charge(a.row.len()).ok()?;
            if let &[(v, c)] = &*a.row {
                let bound = match c.num {
                    1 => a.bound.num,
                    -1 => a.bound.num.checked_neg()?,
                    _ => continue,
                };
                let lower = a.lower != (c.num < 0);
                let col = &mut columns[v as usize];
                if lower || test.equality {
                    col.lower = Some(col.lower.map_or(bound, |v| v.max(bound)));
                }
                if !lower || test.equality {
                    col.upper = Some(col.upper.map_or(bound, |v| v.min(bound)));
                }
            } else if test.equality && a.row.len() <= 16 {
                for (v, c) in terms(a) {
                    if c == 1 || c == -1 {
                        columns[v].pivot.get_or_insert((a, c));
                    }
                }
            }
        }
    }

    let mut sum = vec![0i128; n];
    let mut rhs = 0i128;
    for row in rows.iter().rev() {
        work.charge(n + row.row.len()).ok()?;
        let sign = if row.lower { -1i128 } else { 1 };
        rhs = rhs.checked_add(sign.checked_mul(row.bound.num)?)?;
        for (v, c) in terms(row) {
            sum[v] = sum[v].checked_add(sign.checked_mul(c)?)?;
        }
        // Try each of the current row's columns at most once. A later
        // substitution may reintroduce a column, so always use its
        // actual coefficient in the accumulated inequality.
        for (v, _) in terms(row) {
            if sum[v] != 0
                && let Some((a, c)) = columns[v].pivot
            {
                work.charge(a.row.len()).ok()?;
                let factor = sum[v].checked_mul(c)?;
                rhs = rhs.checked_sub(factor.checked_mul(a.bound.num)?)?;
                for (u, k) in terms(a) {
                    sum[u] = sum[u].checked_sub(factor.checked_mul(k)?)?;
                }
            }
        }
        let floor = sum.iter().zip(&columns).try_fold(0i128, |s, (&c, col)| {
            if c == 0 {
                return Some(s);
            }
            let x = if c > 0 { col.lower? } else { col.upper? };
            s.checked_add(c.checked_mul(x)?)
        });
        if floor.is_some_and(|minimum| minimum > rhs) {
            return Some(true);
        }
    }
    Some(false)
}
