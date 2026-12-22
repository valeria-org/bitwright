//! Search a conjunction of word equations by cancellation and Nielsen
//! transformations. A solution must put comparable prefixes at the heads
//! of an equality. Each replacement is global, including the expressions
//! used to reconstruct original variables. Residuals reuse the old number.
//! A cap or a failed replay at a free leaf keeps that branch open.
use super::*;
use Atom::*;
mod finite;
mod interval;
mod lengths;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
enum Atom {
    V(usize),
    C(u32),
}

type Side = Vec<Atom>;
type Pair = (Side, Side);

#[derive(Clone)]
struct System {
    equations: Vec<Pair>,
    originals: Vec<Side>,
}

#[derive(Clone, Copy, Default)]
struct Length {
    min: u128,
    max: Option<u128>,
}

impl Length {
    fn contains(self, n: usize) -> bool {
        self.min <= n as u128 && self.max.is_none_or(|m| n as u128 <= m)
    }
    fn restrict(&mut self, op: &Op, k: i128, c: i128) -> bool {
        // Nonnegative length l, positive k, compare k*l with c. Avoid
        // negating an i128 minimum or adding near the signed limit.
        if c < 0 {
            return matches!(op, Op::Gt | Op::Ge);
        }
        let (c, k) = (c as u128, k as u128);
        let mut upper = None;
        match op {
            Op::Eq => {
                if !c.is_multiple_of(k) {
                    return false;
                }
                self.min = self.min.max(c / k);
                upper = Some(c / k);
            }
            Op::Le => upper = Some(c / k),
            Op::Lt => {
                if c == 0 {
                    return false;
                }
                upper = Some((c - 1) / k);
            }
            Op::Ge => self.min = self.min.max(c.div_ceil(k)),
            Op::Gt => self.min = self.min.max(c / k + 1),
            _ => unreachable!(),
        }
        if let Some(h) = upper {
            self.max = Some(self.max.map_or(h, |old| old.min(h)));
        }
        self.max.is_none_or(|m| self.min <= m)
    }
}

fn length(t: &Terms, id: Id) -> Option<(usize, i128)> {
    let n = &t[id];
    let (expr, k) = if n.op == Op::Times && n.args.len() == 2 {
        match (t.known(n.args[0]), t.known(n.args[1])) {
            (Some(Value::Int(k)), _) if *k > 0 => (n.args[1], *k),
            (_, Some(Value::Int(k))) if *k > 0 => (n.args[0], *k),
            _ => return None,
        }
    } else {
        (id, 1)
    };
    if t[expr].op != Op::Len {
        return None;
    }
    if let Op::Var(i) = t[t[expr].args[0]].op {
        Some((i, k))
    } else {
        None
    }
}

fn bounds(t: &Terms, facts: &Facts, ranges: &mut [Length]) -> bool {
    for &(id, pos) in &facts.units {
        let n = &t[id];
        if n.args.len() != 2 {
            continue;
        }
        let op = match (&n.op, pos) {
            (Op::Eq, true) => Op::Eq,
            (Op::Le, true) | (Op::Gt, false) => Op::Le,
            (Op::Lt, true) | (Op::Ge, false) => Op::Lt,
            (Op::Ge, true) | (Op::Lt, false) => Op::Ge,
            (Op::Gt, true) | (Op::Le, false) => Op::Gt,
            _ => continue,
        };
        let (x, y) = (n.args[0], n.args[1]);
        if let (Some((i, k)), Some(Value::Int(c))) = (length(t, x), t.known(y))
            && !ranges[i].restrict(&op, k, *c)
        {
            return false;
        }
        if let (Some((i, k)), Some(Value::Int(c))) = (length(t, y), t.known(x)) {
            let rev = match op {
                Op::Le => Op::Ge,
                Op::Lt => Op::Gt,
                Op::Gt => Op::Lt,
                Op::Ge => Op::Le,
                _ => Op::Eq,
            };
            if !ranges[i].restrict(&rev, k, *c) {
                return false;
            }
        }
    }
    true
}

fn side(t: &Terms, facts: &Facts, id: Id, work: &mut Work<'_>) -> Result<Option<Side>, Unknown> {
    let mut v = vec![id];
    let mut atoms = Vec::new();
    let mut visits = 0;
    while let Some(x) = v.pop() {
        visits += 1;
        if visits > 65_536 || atoms.len() > 65_536 {
            return Err(limit());
        }
        work.spend(1)?;
        let word = match &t[x].op {
            Op::Const(Value::Str(s)) => s,
            Op::Var(i) => {
                if let Some(Value::Str(s)) = &facts.fixed[*i] {
                    s
                } else {
                    atoms.push(V(*i));
                    continue;
                }
            }
            Op::Concat => {
                work.spend(t[x].args.len())?;
                v.extend(t[x].args.iter().rev());
                continue;
            }
            _ => return Ok(None),
        };
        if word.len() > 65_536 {
            return Err(limit());
        }
        work.spend(word.len())?;
        atoms.extend(word.iter().copied().map(C));
    }
    Ok(Some(atoms))
}

enum Step {
    Done,
    Reject,
    Apply(usize, Side),
    Split(Vec<(usize, Side)>),
}

fn cancel(a: &mut Side, b: &mut Side) {
    let prefix = a.iter().zip(b.iter()).take_while(|(x, y)| x == y).count();
    a.drain(..prefix);
    b.drain(..prefix);
    while !a.is_empty() && a.last() == b.last() {
        a.pop();
        b.pop();
    }
}

// The lengths and the number of occurrences of each literal character
// satisfy the same linear equation in the corresponding variable counts.
fn balanced(a: &[Atom], b: &[Atom]) -> bool {
    let mut counts = HashMap::<Atom, i32>::new();
    for (&x, d) in a.iter().map(|x| (x, 1)).chain(b.iter().map(|x| (x, -1))) {
        *counts.entry(x).or_default() += d;
    }
    let (mut pos, mut neg, mut g) = (false, false, 0);
    for (&x, &n) in &counts {
        if matches!(x, V(_)) {
            pos |= n > 0;
            neg |= n < 0;
            let mut k = n.abs();
            while k != 0 {
                (g, k) = (k, g % k);
            }
        }
    }
    counts.iter().all(|(x, &n)| {
        matches!(x, V(_)) || n == 0 || (g != 0 && n % g == 0 && if n > 0 { neg } else { pos })
    })
}

impl System {
    fn size(&self) -> usize {
        self.equations
            .iter()
            .map(|(a, b)| a.len() + b.len() + 1)
            .sum::<usize>()
            + self.originals.iter().map(|w| w.len() + 1).sum::<usize>()
    }

    fn replace(&self, v: usize, by: &[Atom], work: &mut Work<'_>) -> Result<Self, Unknown> {
        let mut size = 0;
        let mut subst = |w: &Side| -> Result<Side, Unknown> {
            let mut result = Vec::with_capacity(w.len());
            work.spend(w.len() + 1)?;
            for &x in w {
                if x == V(v) {
                    size += by.len();
                    if size > 128_000 {
                        return Err(limit());
                    }
                    result.extend_from_slice(by);
                } else {
                    result.push(x);
                    size += 1;
                }
            }
            Ok(result)
        };
        let equations = self
            .equations
            .iter()
            .map(|(a, b)| Ok((subst(a)?, subst(b)?)))
            .collect::<Result<_, Unknown>>()?;
        let originals = self.originals.iter().map(subst).collect::<Result<_, _>>()?;
        Ok(Self {
            equations,
            originals,
        })
    }

    fn step(&mut self, ranges: &[Length]) -> Step {
        for (r, expr) in ranges.iter().zip(&self.originals) {
            if r.max.is_none() && r.min == 0 {
                continue;
            }
            let n = expr.iter().filter(|x| matches!(x, C(_))).count();
            if r.max.is_some_and(|m| n as u128 > m) || (n == expr.len() && !r.contains(n)) {
                return Step::Reject;
            }
            if r.max == Some(n as u128)
                && let Some(&V(v)) = expr.iter().find(|x| matches!(x, V(_)))
            {
                return Step::Apply(v, Vec::new());
            }
        }
        let mut best = None;
        for (a, b) in &mut self.equations {
            cancel(a, b);
            if a.is_empty() && b.is_empty() {
                continue;
            }
            if a.is_empty() || b.is_empty() {
                let side = if a.is_empty() { b } else { a };
                if side.iter().any(|x| matches!(x, C(_))) {
                    return Step::Reject;
                }
                let V(v) = side[0] else { unreachable!() };
                return Step::Apply(v, Vec::new());
            }
            if matches!((a[0], b[0]), (C(_), C(_)))
                || matches!((a.last(), b.last()), (Some(C(_)), Some(C(_))))
            {
                return Step::Reject;
            }
            for (s, w) in [(&*a, &*b), (&*b, &*a)] {
                if let [V(v)] = s.as_slice() {
                    if !w.contains(&V(*v)) {
                        return Step::Apply(*v, w.clone());
                    }
                    if w.iter().any(|x| matches!(x, C(_))) {
                        return Step::Reject;
                    }
                    // The single occurrence on one side pays for a single
                    // occurrence on the other. All other factors are empty.
                    if let Some(&V(j)) = w.iter().find(|&&x| x != V(*v)) {
                        return Step::Apply(j, Vec::new());
                    }
                    return Step::Apply(*v, Vec::new());
                }
            }
            if !balanced(a, b) {
                return Step::Reject;
            }
            {
                let (x, y) = (a[0], b[0]);
                let score = (
                    matches!((x, y), (V(_), V(_))),
                    a.len() + b.len(),
                    a.len().min(b.len()),
                );
                if best.is_none_or(|(s, _, _)| score < s) {
                    best = Some((score, x, y));
                }
            }
        }
        self.equations.retain(|(a, _)| !a.is_empty());
        match best {
            None => Step::Done,
            Some((_, C(c), V(i)) | (_, V(i), C(c))) => {
                Step::Split(vec![(i, vec![]), (i, vec![C(c), V(i)])])
            }
            Some((_, V(i), V(j))) => Step::Split(vec![
                (i, vec![V(j)]),
                (i, vec![]),
                (j, vec![]),
                (i, vec![V(j), V(i)]),
                (j, vec![V(i), V(j)]),
            ]),
            _ => unreachable!(),
        }
    }

    fn fill(&self, p: &mut Problem<'_, '_>, seeds: &Model) -> Result<(), Unknown> {
        for (i, w) in self.originals.iter().enumerate() {
            if !matches!(seeds[i], Value::Str(_)) || p.facts.fixed[i].is_some() {
                continue;
            }
            let mut s = Vec::new();
            for atom in w {
                match *atom {
                    C(c) => s.push(c),
                    V(j) => {
                        let part = seeds[j].word();
                        if part.len() + s.len() > 128_000 {
                            return Err(limit());
                        }
                        p.work.spend(part.len())?;
                        s.extend_from_slice(part);
                    }
                }
            }
            p.model[i] = Value::Str(s.into());
        }
        Ok(())
    }
}

pub(super) fn search(p: &mut Problem<'_, '_>) -> Result<Verdict, Unknown> {
    let t = p.terms;
    let mut equations = Vec::new();
    let mut ranges = vec![Length::default(); p.model.len()];
    for (r, ps) in ranges.iter_mut().zip(&p.facts.predicates) {
        r.max = ps.iter().filter_map(Language::max_length).min();
    }
    if !bounds(t, p.facts, &mut ranges) {
        return Ok(Verdict::Conflict);
    }
    let mut size = 0;
    for &(id, pos) in &p.facts.units {
        let args = &t[id].args;
        if !pos || t[id].op != Op::Eq || t[args[0]].sort != Sort::Str {
            continue;
        }
        for pair in args.windows(2) {
            if let Some(a) = side(t, p.facts, pair[0], p.work)?
                && let Some(b) = side(t, p.facts, pair[1], p.work)?
            {
                size += a.len() + b.len() + 1;
                if size > 128_000 {
                    return Ok(Verdict::Open);
                }
                equations.push((a, b));
            }
        }
    }
    if !interval::consistent(&equations, &mut ranges, p.work)? {
        return Ok(Verdict::Conflict);
    }
    let mut seeds = p.model.clone();
    for (i, r) in ranges.iter().enumerate() {
        if let Value::Str(w) = &seeds[i]
            && !r.contains(w.len())
        {
            if p.facts.fixed[i].is_some() {
                return Ok(Verdict::Conflict);
            }
            if r.min <= 65_536 {
                p.work.spend(r.min as usize)?;
                seeds[i] = Value::Str(vec![97; r.min as usize].into());
            }
        }
    }
    let outcome = lengths::search(p, &equations, &ranges, &seeds)?;
    if !matches!(outcome, Verdict::Open) {
        return Ok(outcome);
    }
    let outcome = finite::check(p, &ranges)?;
    if !matches!(outcome, Verdict::Open) {
        return Ok(outcome);
    }
    let originals = (0..seeds.len()).map(|i| vec![V(i)]).collect();
    let initial = System {
        equations,
        originals,
    };
    let mut open = false;
    let mut pending = initial.size();
    let mut todo = vec![(initial, 0)];
    let mut steps = 0;
    while let Some((mut state, depth)) = todo.pop() {
        let size = state.size();
        pending -= size;
        steps += 1;
        if steps > 4096 || pending > 1_000_000 {
            return Ok(Verdict::Open);
        }
        if depth >= 256 {
            open = true;
            continue;
        }
        p.work.spend(size)?;
        let cases = match state.step(&ranges) {
            Step::Done => {
                state.fill(p, &seeds)?;
                if p.check()? {
                    return Ok(Verdict::Witness);
                }
                open = true;
                continue;
            }
            Step::Reject => continue,
            Step::Apply(i, w) => vec![(i, w)],
            Step::Split(cases) => cases,
        };
        for (i, w) in cases.into_iter().rev() {
            let next = state.replace(i, &w, p.work)?;
            pending += next.size();
            todo.push((next, depth + 1));
        }
    }
    Ok(if open {
        Verdict::Open
    } else {
        Verdict::Conflict
    })
}
