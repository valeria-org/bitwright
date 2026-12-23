//! Match the first and last non-fill characters of two equal words.
//! Their positions are fixed relative to any exterior unary context.
use super::*;

fn middle<'a>(
    side: &'a [Atom],
    fill: u32,
    forced: &runs::Forced,
) -> Option<(u32, &'a [Atom], u32)> {
    let exterior = |x: &Atom| match *x {
        V(i) => forced[i],
        C(c) => c == fill,
    };
    let lo = side.iter().position(|x| !exterior(x))?;
    let hi = side.iter().rposition(|x| !exterior(x))?;
    let side = &side[lo..=hi];
    let (&C(a), rest) = side.split_first()? else {
        return None;
    };
    let (&C(b), words) = rest.split_last()? else {
        return None;
    };
    Some((a, words, b))
}

pub(super) fn check(
    p: &mut Problem<'_, '_>,
    eqs: &[Pair],
    ranges: &[Length],
    fill: u32,
    forced: &runs::Forced,
    size: usize,
) -> Result<Verdict, Unknown> {
    if !forced.contains(&true) {
        return Ok(Verdict::Open);
    }
    p.work.spend(size * 3)?;
    let mut parts = Vec::new();
    let mut uses = [0; VARS];
    for (lhs, rhs) in eqs {
        if let Some((a, x, b)) = middle(lhs, fill, forced)
            && let Some((c, y, d)) = middle(rhs, fill, forced)
        {
            if a != c || b != d {
                return Ok(Verdict::Conflict);
            }
            if x == y {
                continue;
            }
            for &atom in x.iter().chain(y) {
                if let V(i) = atom {
                    uses[i] += 1;
                }
            }
            parts.push((x.to_vec(), y.to_vec()));
        }
    }
    if parts.is_empty() {
        return Ok(Verdict::Open);
    }
    let mut narrowed = ranges.to_vec();
    if !interval::consistent(&parts, &mut narrowed, p.work)? {
        return Ok(Verdict::Conflict);
    }
    if !covered(&narrowed, &uses, 24) {
        return Ok(Verdict::Open);
    }
    let budget = p.work.limit;
    p.work.limit = budget.min(p.work.used.saturating_add(250_000));
    let answer = attempt(p, &parts, &narrowed, &uses, None);
    p.work.limit = budget;
    match answer {
        Err(Unknown::Budget { .. }) => Ok(Verdict::Open),
        other => other,
    }
}
