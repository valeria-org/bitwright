//! Extract domains from positive clauses, checking every required pair
//! against an explicit unit disequality. Rebuild packed arguments only
//! when the same table always uses the same packing tree.

use super::{
    Call, Formula, IdMap, IdSet, Input, MAX_SIZE, NONE, Open, Result, Table, Test, Var, Work,
};
use std::collections::BTreeMap;

fn pair(x: Var, y: Var) -> [Var; 2] {
    [x.min(y), x.max(y)]
}

/// All alternatives must constrain one common term.
fn membership(clause: &[Test]) -> Option<(Var, Vec<Var>)> {
    if !(3..=MAX_SIZE).contains(&clause.len()) || clause.iter().any(|a| !a.equal) {
        return None;
    }
    for v in [clause[0].x, clause[0].y] {
        let mut labels = Vec::new();
        for a in clause {
            if a.x == v {
                labels.push(a.y);
            } else if a.y == v {
                labels.push(a.x);
            } else {
                break;
            }
        }
        if labels.len() == clause.len() {
            labels.sort_unstable();
            labels.dedup();
            if labels.len() == clause.len() {
                return Some((v, labels));
            }
        }
    }
    None
}

fn domain(clauses: &[Vec<Test>], work: &mut Work<'_, '_>) -> Result<(Vec<Var>, IdSet<Var>)> {
    let mut different = IdSet::default();
    let mut candidates = BTreeMap::<_, Vec<_>>::new();
    for c in clauses {
        work.charge(c.len() + 1)?;
        if let [Test { x, y, equal: false }] = c[..] {
            different.insert(pair(x, y));
        } else if let Some((v, labels)) = membership(c) {
            candidates.entry(labels).or_default().push(v);
        }
    }
    let (labels, entries) = candidates
        .into_iter()
        .max_by_key(|(_, rows)| rows.len())
        .ok_or(Open)?;
    if entries.len() < labels.len() {
        return Err(Open);
    }
    for (i, &x) in labels.iter().enumerate() {
        if !labels[..i].iter().all(|&y| different.contains(&pair(x, y))) {
            return Err(Open);
        }
    }
    Ok((labels, entries.into_iter().collect()))
}

#[derive(Clone, Copy)]
struct Key {
    args: [Var; 3],
    count: usize,
    split: usize,
}
impl Key {
    fn single(v: Var) -> Self {
        Self {
            args: [v, NONE, NONE],
            count: 1,
            split: 0,
        }
    }
    fn join(mut self, other: Self) -> Result<Self> {
        let end = self.count + other.count;
        if end > 3 {
            return Err(Open);
        }
        self.args[self.count..end].copy_from_slice(&other.args[..other.count]);
        self.split = self.count;
        self.count = end;
        Ok(self)
    }
}

/// A term constrained to k labels can induce at most k different
/// tuples of outputs under the same observations. For example, if
/// (f(x,t), g(t)) differs on five such terms, they cannot all belong
/// to a four-element set. This only uses unit equalities to distinct
/// labels. Neither complete function tables nor symmetry are needed.
fn exceeds_capacity(
    f: &Formula,
    clauses: &[Vec<Test>],
    labels: &[Var],
    bounded: &IdSet<Var>,
    work: &mut Work<'_, '_>,
) -> Result<bool> {
    let k = labels.len();
    if bounded.len() <= k {
        return Ok(false);
    }
    let n = f.constants.len();
    work.reserve(2 * n + 3 * f.applications.len())?;
    work.charge(n + clauses.len() + 3 * f.applications.len())?;
    let mut fixed = vec![None; n];
    for &v in labels {
        fixed[v] = Some(v);
    }
    for clause in clauses {
        if let [Test { x, y, equal: true }] = clause[..] {
            for (v, w) in [(x, y), (y, x)] {
                if let Some(value) = fixed[w] {
                    if fixed[v].is_some_and(|old| old != value) {
                        return Ok(true);
                    }
                    fixed[v] = Some(value);
                }
            }
        }
    }

    let mut packed = vec![None; n];
    // Key an observation by the function, varying argument position,
    // and fixed sibling. A direct, unpacked argument has no sibling.
    let mut observed = IdMap::<Var, Vec<_>>::default();
    for a in &f.applications {
        if a.op == u32::MAX {
            packed[a.result] = Some(a.args);
        } else if let Some(value) = fixed[a.result] {
            let [arg, other] = a.args;
            if arg != other {
                continue;
            }
            if bounded.contains(&arg) {
                observed.entry(arg).or_default().push(((a.op, None), value));
            }
            if let Some([l, r]) = packed[arg] {
                for (pos, v, sibling) in [(0, l, r), (1, r, l)] {
                    if bounded.contains(&v) {
                        observed
                            .entry(v)
                            .or_default()
                            .push(((a.op, Some((pos, sibling))), value));
                    }
                }
            }
        }
    }
    let mut tuples = IdMap::<Vec<_>, IdSet<Vec<_>>>::default();
    for mut row in observed.into_values() {
        work.charge(row.len() * (row.len().ilog2() as usize + 2))?;
        row.sort_unstable();
        row.dedup();
        let (contexts, values) = row.into_iter().unzip();
        let set = tuples.entry(contexts).or_default();
        set.insert(values);
        if set.len() > k {
            return Ok(true);
        }
    }
    Ok(false)
}

/// None denotes a direct contradiction in the observed domains.
pub(super) fn read(f: &Formula, work: &mut Work<'_, '_>) -> Result<Option<Input>> {
    let n = f.constants.len();
    work.reserve(n + f.equalities.len())?;
    let raw = f.clauses(work.meter).ok_or(Open)?;
    let eqs: IdMap<_, _> = f.equalities.iter().map(|(&terms, &l)| (l, terms)).collect();
    let mut clauses = Vec::new();
    for c in &raw {
        work.reserve(c.len() + 1)?;
        let mut clause = Vec::new();
        for &l in c {
            let &[x, y] = eqs.get(&(l & !1)).ok_or(Open)?;
            clause.push(Test {
                x,
                y,
                equal: l & 1 == 0,
            });
        }
        clause.sort_unstable();
        clauses.push(clause);
    }
    clauses.sort_unstable();
    let (labels, bounded) = domain(&clauses, work)?;
    if exceeds_capacity(f, &clauses, &labels, &bounded, work)? {
        return Ok(None);
    }
    // Every later branch that renames unused labels relies on this check.
    f.interchangeable(&labels, raw, work.meter).ok_or(Open)?;
    let k = labels.len();
    let mut keys = vec![None; n];
    let mut terms = vec![None; k];
    for (i, &v) in labels.iter().enumerate() {
        keys[v] = Some(Key::single(i));
    }
    let mut derived = vec![false; n];
    for a in &f.applications {
        derived[a.result] = true;
    }
    for v in 2..n {
        if !derived[v] && keys[v].is_none() {
            if !bounded.contains(&v) {
                return Err(Open);
            }
            keys[v] = Some(Key::single(terms.len()));
            terms.push(None);
        }
    }

    let mut ids = IdMap::default();
    let mut tables = Vec::<Table>::new();
    for a in &f.applications {
        let key = keys[a.args[0]].ok_or(Open)?;
        if a.op == u32::MAX {
            keys[a.result] = Some(key.join(keys[a.args[1]].ok_or(Open)?)?);
            continue;
        }
        let shape = (a.op, key.count, key.split);
        let table = if let Some(&j) = ids.get(&shape) {
            j
        } else {
            let len = k.pow(key.count as u32);
            work.reserve(len)?;
            let j = tables.len();
            ids.insert(shape, j);
            tables.push(Table {
                arity: key.count,
                entries: vec![NONE; len],
            });
            j
        };
        let args = &key.args[..key.count];
        if args.iter().all(|&v| v < k) {
            if !bounded.contains(&a.result) {
                return Err(Open);
            }
            let index = args.iter().fold(0, |p, &v| p * k + v);
            tables[table].entries[index] = terms.len();
        }
        keys[a.result] = Some(Key::single(terms.len()));
        terms.push(Some(Call {
            table,
            args: key.args,
        }));
    }
    if tables.iter().any(|t| t.entries.contains(&NONE)) {
        return Err(Open);
    }
    let rename = |v: Var| match keys[v] {
        Some(Key {
            args: [i, _, _],
            count: 1,
            ..
        }) => Ok(i),
        _ => Err(Open),
    };
    for c in &mut clauses {
        for t in c {
            t.x = rename(t.x)?;
            t.y = rename(t.y)?;
        }
    }
    // A proven domain disjunction has already been encoded by the mask.
    // Other disjunctions, including exclusions, remain explicit.
    clauses.retain(|c| {
        !membership(c).is_some_and(|(_, vs)| vs.len() == k && vs.iter().all(|&v| v < k))
    });
    Ok(Some(Input {
        size: k,
        terms,
        tables,
        clauses,
    }))
}
