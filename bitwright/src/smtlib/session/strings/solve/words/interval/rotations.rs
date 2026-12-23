//! If x.y is a fixed word, y.x is a rotation by the length of x.
//! Intersect both length intervals with the feasible cut positions.
use super::*;

fn restrict(word: &[u32], rotated: &[u32], x: usize, y: usize, ranges: &mut [Length]) -> bool {
    let n = word.len();
    if n != rotated.len() {
        return false;
    }
    let mut first = None;
    let mut last = 0;
    let mut cut = |k| {
        if ranges[x].contains(k) && ranges[y].contains(n - k) {
            first.get_or_insert(k);
            last = k;
        }
        true
    };
    if n == 0 {
        cut(0);
    } else {
        // Keep overlapping occurrences, including the final cut at n.
        // On a periodic word there can be many legal orientations.
        value::matches(&word.repeat(2), rotated, true, cut);
    }
    let Some(first) = first else { return false };
    ranges[x] = Length {
        min: first as u128,
        max: Some(last as u128),
    };
    ranges[y] = Length {
        min: (n - last) as u128,
        max: Some((n - first) as u128),
    };
    true
}

pub(super) fn check(
    eqs: &[Pair],
    ranges: &mut [Length],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    let mut words = HashMap::<(usize, usize), Vec<u32>>::new();
    for (a, b) in eqs {
        for (lhs, rhs) in [(a, b), (b, a)] {
            let &[V(x), V(y)] = lhs.as_slice() else {
                continue;
            };
            if x == y {
                continue;
            }
            work.spend(rhs.len() + 1)?;
            let Some(word) = rhs
                .iter()
                .map(|atom| match atom {
                    C(c) => Some(*c),
                    V(_) => None,
                })
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            if let Some(other) = words.get(&(x, y)) {
                if *other != word {
                    return Ok(false);
                }
                continue;
            }
            if let Some(rotated) = words.get(&(y, x)) {
                work.spend(6 * word.len() + 1)?;
                if !restrict(&word, rotated, x, y, ranges) {
                    return Ok(false);
                }
            }
            words.insert((x, y), word);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interval_endpoints_match_all_feasible_splits() {
        for n in 0..=5 {
            let letters =
                |bits: usize| (0..n).map(|k| ((bits >> k) & 1) as u32).collect::<Vec<_>>();
            for a in 0..1 << n {
                let text = letters(a);
                for b in 0..1 << n {
                    let rotation = letters(b);
                    for lo in 0..=n {
                        for hi in lo..=n {
                            let mut ranges = [
                                Length {
                                    min: lo as u128,
                                    max: Some(hi as u128),
                                },
                                Length::default(),
                            ];
                            let cuts: Vec<_> = (lo..=hi)
                                .filter(|&k| text[k..].iter().chain(&text[..k]).eq(&rotation))
                                .collect();
                            assert_eq!(
                                restrict(&text, &rotation, 0, 1, &mut ranges),
                                !cuts.is_empty()
                            );
                            if let Some((&first, &last)) = cuts.first().zip(cuts.last()) {
                                assert_eq!(ranges[0].min, first as u128);
                                assert_eq!(ranges[0].max, Some(last as u128));
                                assert_eq!(ranges[1].min, (n - last) as u128);
                                assert_eq!(ranges[1].max, Some((n - first) as u128));
                            }
                        }
                    }
                }
            }
        }
    }
}
