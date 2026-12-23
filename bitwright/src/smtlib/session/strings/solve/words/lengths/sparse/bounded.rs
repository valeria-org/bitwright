//! Count a chosen separator independently of the size of the intervening
//! runs. If every count is small, enumerate every allowed layout.
use super::*;

// An equation sum c_i*m_i = b has m_i nonnegative. Given upper
// bounds on all terms of the other sign, every positive term is at
// most b + sum(-c_j*max_j) over j with c_j < 0. Repeat for -c.
// Keep only bounds <= VARS. Input coefficients and constants come
// from counting at most 512 atoms, before any elimination.
fn bounds(
    rows: &[Row],
    vars: &[usize],
    ranges: &[Length],
    forced: runs::Forced,
    work: &mut Work<'_>,
) -> Result<Option<[Length; VARS]>, Unknown> {
    let mut limits = [Length::default(); VARS];
    for &i in vars {
        limits[i].max = if forced[i] {
            Some(0)
        } else {
            ranges[i].max.filter(|&n| n <= VARS as u128)
        };
    }
    for _ in 0..VARS {
        work.spend(rows.len() * VARS * 4 + 1)?;
        let mut changed = false;
        for row in rows {
            for sign in [1, -1] {
                let mut cap = row[VARS] * sign;
                let mut finite = true;
                for &j in vars {
                    let c = row[j] * sign;
                    if c < 0 {
                        let Some(upper) = limits[j].max else {
                            finite = false;
                            break;
                        };
                        cap -= c * upper as i64;
                    }
                }
                if !finite {
                    continue;
                }
                if cap < 0 {
                    return Ok(None);
                }
                for &i in vars {
                    let c = row[i] * sign;
                    if c > 0 {
                        let max = (cap / c) as u128;
                        if max <= VARS as u128 && limits[i].max.is_none_or(|m| max < m) {
                            limits[i].max = Some(max);
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    Ok(Some(limits))
}

pub(super) fn check(
    p: &mut Problem<'_, '_>,
    eqs: &[Pair],
    ranges: &[Length],
    layout: &mut Layout<'_>,
    rows: &[Row],
    forced: runs::Forced,
    size: usize,
) -> Result<Verdict, Unknown> {
    let vars = layout.vars;
    let Some(limits) = bounds(rows, vars, ranges, forced, p.work)? else {
        return Ok(Verdict::Conflict);
    };
    if vars.iter().any(|&i| limits[i].max.is_none()) {
        return Ok(Verdict::Open);
    }
    // propagate rejects counts larger than MAX_SLOTS, safe here only
    // because every count is already known to be at most VARS.
    let mut initial = [Some(0); VARS];
    for &i in vars {
        if limits[i].max != Some(0) {
            initial[i] = None;
        }
    }
    let mut todo = vec![initial];
    let mut outcome = Verdict::Conflict;
    for _ in 0..256 {
        let Some(mut counts) = todo.pop() else {
            return Ok(outcome);
        };
        p.work.spend(VARS * (rows.len() + 2))?;
        if !propagate(rows, &limits, &mut counts) {
            continue;
        }
        if let Some(&j) = vars
            .iter()
            .filter(|&&i| counts[i].is_none())
            .min_by_key(|&&i| limits[i].max)
        {
            let end = limits[j].max.unwrap() as usize;
            p.work.spend((end + 1) * VARS)?;
            for k in (0..=end).rev() {
                counts[j] = Some(k);
                todo.push(counts);
            }
            continue;
        }
        layout.markers = counts.map(Option::unwrap);
        let count = layout.markers.iter().sum::<usize>();
        if count + vars.len() > VARS {
            outcome = Verdict::Open;
            continue;
        }
        p.work.spend(size * (1 + 2 * count) * 3)?;
        match layout.fit(p, eqs, ranges)? {
            Verdict::Witness => return Ok(Verdict::Witness),
            Verdict::Open => outcome = Verdict::Open,
            Verdict::Conflict => {}
        }
    }
    Ok(Verdict::Open)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_bounds_keep_all_small_solutions() -> Result<(), Unknown> {
        let mut work = Work::new(u64::MAX, None);
        let mut ranges = [Length::default(); VARS];
        ranges[1].max = Some(3);
        let mut forced = [false; VARS];
        forced[2] = true;
        for a in -3..=3 {
            for b in -3..=3 {
                for rhs in -6..=6 {
                    let mut row = [0; VARS + 1];
                    row[0] = a;
                    row[1] = b;
                    row[2] = 4;
                    row[VARS] = rhs;
                    let limits = bounds(&[row], &[0, 1, 2], &ranges, forced, &mut work)?;
                    for x in 0..=18 {
                        for y in 0..=3 {
                            if a * x + b * y == rhs {
                                let accepted = limits.as_ref().is_some_and(|r| {
                                    r[0].contains(x as usize)
                                        && r[1].contains(y as usize)
                                        && r[2].max == Some(0)
                                });
                                assert!(accepted, "{a} * {x} + {b} * {y} = {rhs}");
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
