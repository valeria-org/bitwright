//! Prove that some variables contain only one letter. Unlike a trial
//! assignment, this permits refutation by counting runs of that letter.
use super::*;
mod overlap;

pub(super) type Forced = [bool; VARS];

// Prefixes with identical numbers of literals and of each variable
// always have equal length. Each such pair must be equal independently.
fn parts(eqs: &[Pair]) -> Vec<(&[Atom], &[Atom])> {
    let mut out = Vec::new();
    for (a, b) in eqs {
        let mut delta = [0; VARS];
        let mut start = 0;
        for (i, (x, y)) in a.iter().zip(b).enumerate() {
            if let V(j) = *x {
                delta[j] += 1;
            }
            if let V(j) = *y {
                delta[j] -= 1;
            }
            if delta == [0; VARS] {
                if start < i || x != y {
                    out.push((&a[start..=i], &b[start..=i]));
                }
                start = i + 1;
            }
        }
        if start < a.len() || start < b.len() {
            out.push((&a[start..], &b[start..]));
        }
    }
    out
}

// X D X and T X E X start equal, with T a nonempty literal. Thus X
// is a prefix of T repeated. After cancelling X the two known prefixes
// are D X and rotate(T, |X|) E X. A mismatch persists when |X| grows
// by a multiple of |T|. Test one representative per residue, starting
// with the first length whose prefix could contain a different letter.
fn periodic(a: &[Atom], b: &[Atom], c: u32, forced: &mut Forced) {
    let Some((&x @ V(i), tail)) = a.split_first() else {
        return;
    };
    let Some((t, w)) = before(b, x) else {
        return;
    };
    if t.is_empty() || t.len() > 16 {
        return;
    }
    let Some((d, _)) = before(tail, x) else {
        return;
    };
    let Some((e, _)) = before(w, x) else {
        return;
    };
    let skip = t.iter().take_while(|&&y| y == C(c)).count();
    let stream = t.iter().cycle();
    for n in skip + 1..=skip + t.len() {
        let v = stream.clone().take(n);
        let lhs = d.iter().chain(v.clone());
        let rhs = stream.clone().skip(n).take(t.len()).chain(e).chain(v);
        if lhs.zip(rhs).all(|(p, q)| p == q) {
            return;
        }
    }
    forced[i] = true;
}

fn before(xs: &[Atom], x: Atom) -> Option<(&[Atom], &[Atom])> {
    let n = xs.iter().position(|a| matches!(a, V(_)))?;
    (xs[n] == x).then(|| (&xs[..n], &xs[n + 1..]))
}

fn infer(a: &[Atom], b: &[Atom], c: u32, forced: &mut Forced) {
    // X matching the prefix of c^k X for k>0 belongs to c*.
    // At least one literal is needed. A word in c* can be empty.
    for (left, right) in [(a, b), (b, a)] {
        let Some(&V(i)) = left.first() else {
            continue;
        };
        let mut nonempty = false;
        for &x in right {
            match x {
                C(k) if k == c => nonempty = true,
                V(j) if j == i => {
                    forced[i] |= nonempty;
                    break;
                }
                V(j) if forced[j] => {}
                _ => break,
            }
        }
    }
    // Count all characters different from c. If the literal counts
    // cancel and all remaining coefficients have the same sign, each
    // participating variable must have zero such characters.
    let mut coeff = [0i32; VARS];
    let mut other = 0;
    for (side, s) in [(a, 1), (b, -1)] {
        for &x in side {
            match x {
                V(i) if !forced[i] => coeff[i] += s,
                C(k) if k != c => other += s,
                _ => {}
            }
        }
    }
    if other == 0 && (coeff.iter().all(|&x| x <= 0) || coeff.iter().all(|&x| x >= 0)) {
        for (known, n) in forced.iter_mut().zip(coeff) {
            *known |= n != 0;
        }
    }
}

fn prefix<'a>(
    iter: &mut impl Iterator<Item = &'a Atom>,
    row: &mut Row,
    s: i64,
    c: u32,
    forced: &Forced,
) -> Option<Atom> {
    for &x in iter {
        match x {
            V(i) if forced[i] => row[i] += s,
            C(k) if k == c => row[VARS] -= s,
            _ => return Some(x),
        }
    }
    None
}

pub(super) fn impossible(row: &Row) -> bool {
    let rhs = row[VARS];
    if rhs == 0 {
        return false;
    }
    let mut divisor = 0;
    let mut sign = false;
    for &x in &row[..VARS] {
        sign |= x.signum() == rhs.signum();
        let mut n = x.unsigned_abs();
        while n != 0 {
            (divisor, n) = (n, divisor % n);
        }
    }
    !sign || !rhs.unsigned_abs().is_multiple_of(divisor)
}

/// If a mandatory substring contains a different character then the
/// containing variable cannot be a power of c, even the empty power.
pub(super) fn forbids(
    p: &mut Problem<'_, '_>,
    c: u32,
    uses: &[usize; VARS],
) -> Result<Forced, Unknown> {
    let mut forbidden = [false; VARS];
    // Multiple variables can share a very long literal. Scan it once
    // per character and ignore variables outside the equations.
    let mut scanned = HashMap::new();
    for &(id, positive) in &p.facts.units {
        p.work.spend(1)?;
        if !positive {
            continue;
        }
        let n = &p.terms[id];
        let (word, part) = match n.op {
            Op::Contains => (n.args[0], n.args[1]),
            Op::Prefix | Op::Suffix => (n.args[1], n.args[0]),
            _ => continue,
        };
        if let Op::Var(i) = p.terms[word].op
            && uses[i] != 0
            && !forbidden[i]
            && let Some(Value::Str(literal)) = p.terms.known(part)
        {
            forbidden[i] = if let Some(&answer) = scanned.get(&part) {
                answer
            } else {
                p.work.spend(literal.len())?;
                let answer = literal.iter().any(|&code| code != c);
                scanned.insert(part, answer);
                answer
            };
        }
    }
    Ok(forbidden)
}

pub(super) fn classify(
    eqs: &[Pair],
    size: usize,
    c: u32,
    forbidden: Forced,
    work: &mut Work<'_>,
) -> Result<Option<Forced>, Unknown> {
    if size > 2048 {
        return Ok(Some([false; VARS]));
    }
    work.spend(size * 128)?;
    let reverse: Vec<Pair> = eqs
        .iter()
        .map(|(a, b)| {
            (
                a.iter().copied().rev().collect(),
                b.iter().copied().rev().collect(),
            )
        })
        .collect();
    let mut pieces = parts(eqs);
    pieces.extend(parts(&reverse));
    let mut forced = [false; VARS];
    for &(a, b) in &pieces {
        periodic(a, b, c, &mut forced);
        periodic(b, a, c, &mut forced);
    }
    loop {
        work.spend(6 * size + pieces.len() * VARS)?;
        let old = forced;
        for &(a, b) in &pieces {
            infer(a, b, c, &mut forced);
        }
        if forced == old {
            break;
        }
    }
    if forced
        .iter()
        .zip(forbidden)
        .any(|(&unary, blocked)| unary && blocked)
        || inconsistent(eqs, c, &pieces, &forced, work)?
    {
        return Ok(None);
    }
    Ok(Some(forced))
}

fn inconsistent(
    eqs: &[Pair],
    c: u32,
    pieces: &[(&[Atom], &[Atom])],
    forced: &Forced,
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if !forced.contains(&true) {
        return overlap::inconsistent(eqs, c, forced, &[], work);
    }
    let Some(mut rows) = rows(eqs, None) else {
        return Ok(false);
    };
    for (a, b) in pieces {
        let (mut l, mut r) = (a.iter(), b.iter());
        loop {
            let mut row = [0; VARS + 1];
            let x = prefix(&mut l, &mut row, 1, c, forced);
            let y = prefix(&mut r, &mut row, -1, c, forced);
            if matches!(x, Some(V(_))) || matches!(y, Some(V(_))) {
                break;
            }
            if x != y {
                return Ok(true);
            }
            if row != [0; VARS + 1] {
                if rows.len() == MAX_ROWS {
                    return Ok(false);
                }
                rows.push(row);
            }
            if x.is_none() {
                break;
            }
        }
    }
    work.spend(rows.len() * (VARS + 1) * VARS * 2)?;
    if rows.iter().any(impossible)
        || match eliminate(&mut rows) {
            Ok(_) => rows.iter().any(impossible),
            Err(v) => return Ok(matches!(v, Verdict::Conflict)),
        }
    {
        return Ok(true);
    }
    overlap::inconsistent(eqs, c, forced, &rows, work)
}

#[cfg(test)]
mod tests {
    use super::*;
    const A: Atom = C(97);
    const B: Atom = C(98);

    fn words(n: usize) -> Vec<Side> {
        (1..1usize << (n + 1))
            .map(|k| {
                (0..k.ilog2())
                    .map(|i| if k & (1 << i) == 0 { A } else { B })
                    .collect()
            })
            .collect()
    }

    #[test]
    fn one_compatible_residue_keeps_a_mixed_word_possible() {
        let rhs = [A, B, V(0), V(0)];
        let mut forced = [false; VARS];
        // X="ab" works as a prefix for XX, but XbX requires X="a".
        periodic(&[V(0), V(0)], &rhs, 97, &mut forced);
        assert!(!forced[0]);
        periodic(&[V(0), B, V(0)], &rhs, 97, &mut forced);
        assert!(forced[0]);
    }

    #[test]
    fn shifted_prefix_mismatches_persist_by_residue() {
        let literals = words(2);
        for t in words(4).into_iter().skip(1) {
            for d in &literals {
                for e in &literals {
                    let a = [&[V(0)][..], d, &[V(0)]].concat();
                    let b = [&t[..], &[V(0)], e, &[V(0)]].concat();
                    let mut forced = [false; VARS];
                    periodic(&a, &b, 97, &mut forced);
                    if !forced[0] {
                        continue;
                    }
                    for n in 0..=4 * t.len() {
                        let x: Side = t.iter().copied().cycle().take(n).collect();
                        if !x.contains(&B) {
                            continue;
                        }
                        let l = [&x[..], d, &x].concat();
                        let r = [&t[..], &x, e, &x].concat();
                        assert!(l.iter().zip(&r).any(|(x, y)| x != y));
                    }
                }
            }
        }
    }

    #[test]
    fn a_shift_by_a_possibly_empty_variable_is_inconclusive() {
        // Y is unary. Y="" and X="b" still satisfy YX=XY.
        let eqs = vec![
            (vec![V(1), A], vec![A, V(1)]),
            (vec![V(0), V(1)], vec![V(1), V(0)]),
            (vec![V(0)], vec![B]),
        ];
        let mut work = Work::new(u64::MAX, None);
        assert!(matches!(
            classify(&eqs, 10, 97, [false; VARS], &mut work),
            Ok(Some(_))
        ));
    }
}
