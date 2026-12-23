//! Propagate the length of each side of an equation to its individual
//! words. Count every occurrence independently. Repeated occurrences can
//! weaken the resulting bounds but cannot invalidate them.
use super::*;
mod rotations;

fn sum(side: &[Atom], ranges: &[Length]) -> Length {
    let mut total = Length {
        min: 0,
        max: Some(0),
    };
    for &atom in side {
        let term = match atom {
            V(i) => ranges[i],
            C(_) => Length {
                min: 1,
                max: Some(1),
            },
        };
        total.min = total.min.saturating_add(term.min);
        total.max = total.max.zip(term.max).and_then(|(a, b)| a.checked_add(b));
    }
    total
}

fn narrow(side: &[Atom], other: &[Atom], ranges: &mut [Length], changed: &mut bool) -> bool {
    let total = sum(side, ranges);
    let goal = sum(other, ranges);
    if goal.max.is_some_and(|upper| total.min > upper) {
        return false;
    }
    for &atom in side {
        let V(i) = atom else { continue };
        let r = &mut ranges[i];
        if let Some(upper) = goal.max {
            // The total lower bound can only be smaller than the current
            // sum after earlier updates. A stale bound is conservative.
            let hi = upper - total.min.saturating_sub(r.min);
            if r.max.is_none_or(|m| hi < m) {
                *changed = true;
                r.max = Some(hi);
            }
        }
        if let (Some(upper), Some(local)) = (total.max, r.max) {
            let lo = goal.min.saturating_sub(upper - local);
            if lo > r.min {
                *changed = true;
                r.min = lo;
            }
        }
        if r.max.is_some_and(|m| m < r.min) {
            return false;
        }
    }
    true
}

pub(super) fn consistent(
    eqs: &[Pair],
    ranges: &mut [Length],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if eqs.len() > 1 && !rotations::check(eqs, ranges, work)? {
        return Ok(false);
    }
    for _ in 0..4 {
        let mut changed = false;
        for (a, b) in eqs {
            work.spend(6 * (a.len() + b.len()) + 1)?;
            if !narrow(a, b, ranges, &mut changed) || !narrow(b, a, ranges, &mut changed) {
                return Ok(false);
            }
        }
        if !changed {
            break;
        }
    }
    Ok(true)
}
