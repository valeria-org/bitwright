//! Exact images of short chains of guarded record assignments.
//!
//! Every field of the output must be determined under every choice of
//! a finite input. Ignoring any additional assertions enlarges the image.
//! Empty images therefore prove inconsistency. A path through a nonempty
//! image is only a candidate, checked against every original assertion.

use super::*;
use std::collections::{BTreeMap, VecDeque};

const DEPTH: usize = 32;

struct Action {
    source: Id,
    target: Id,
    choice: Id,
    ctor: usize,
    // One asserted conditional and its output projection per field.
    rows: Vec<(Id, Id)>,
}

fn actions(t: &Theory, roots: &[Id], timer: &Timer<'_>) -> Option<Vec<Action>> {
    let mut groups = Vec::<Action>::new();
    for &r in roots {
        if t.nodes[r].op != Op::Ite {
            continue;
        }
        if timer.expired() {
            return None;
        }
        let mut i = r;
        while t.nodes[i].op == Op::Ite {
            i = t.nodes[i].args[1];
        }
        let n = &t.nodes[i];
        if n.op != Op::Equal || n.args.len() != 2 {
            continue;
        }
        let lhs = n.args[0];
        let Op::Select(ctor, k) = t.nodes[lhs].op else {
            continue;
        };
        let target = t.nodes[lhs].args[0];
        let sort = t.nodes[target].sort;
        let fields = t.constructors[ctor].fields.len();
        if !matches!(t.nodes[target].op, Op::Variable(_))
            || t.sorts[sort].constructors.len() != 1
            || fields > 8
        {
            continue;
        }
        let mut record = None;
        let mut control = None;
        for (j, used) in t.live(&[r], timer).ok()?.into_iter().enumerate() {
            if used && j != target && matches!(t.nodes[j].op, Op::Variable(_)) {
                let v = if t.nodes[j].sort == sort {
                    &mut record
                } else {
                    &mut control
                };
                if v.replace(j).is_some() {
                    return None;
                }
            }
        }
        let (source, choice) = (record?, control?);
        if groups.last().is_none_or(|a| a.target != target) {
            groups.push(Action {
                source,
                target,
                choice,
                ctor,
                rows: vec![(usize::MAX, 0); fields],
            });
        }
        let a = groups.last_mut()?;
        if a.source != source || a.choice != choice || a.ctor != ctor {
            return None;
        }
        a.rows[k] = (r, lhs);
    }
    if groups.is_empty()
        || groups.len() > DEPTH
        || groups
            .iter()
            .any(|a| a.rows.iter().any(|&(r, _)| r == usize::MAX))
    {
        return None;
    }
    Some(groups)
}

struct Eval<'a> {
    t: &'a Theory,
    timer: &'a Timer<'a>,
    m: Model,
    remaining: usize,
    vars: [(Id, Id); 2],
}

impl Eval<'_> {
    // Refuse to choose a default for any off-constructor application.
    // Only the active arm of an ite is needed to determine its result.
    fn term(&mut self, i: Id, depth: usize) -> Option<Id> {
        if depth > 64 {
            return None;
        }
        self.remaining = self.remaining.checked_sub(1)?;
        self.timer.tick().ok()?;
        let n = &self.t.nodes[i];
        let a = &n.args;
        let d = depth + 1;
        Some(match n.op {
            Op::Constant(b) => Id::from(b),
            Op::Variable(_) => self.vars.iter().find(|&&(j, _)| i == j)?.1,
            Op::Construct(c) => {
                let fields = a.iter().map(|&j| self.term(j, d)).collect::<Option<_>>()?;
                self.m.make(c, fields).ok()?
            }
            Op::Test(c) => {
                let x = self.term(a[0], d)?;
                Id::from(self.m.arena[x - 2].fields(c).is_some())
            }
            Op::Select(c, k) => {
                let x = self.term(a[0], d)?;
                let v = &self.m.arena[x - 2];
                v.fields(c)?[k]
            }
            Op::Equal if a.len() == 2 => Id::from(self.term(a[0], d)? == self.term(a[1], d)?),
            Op::Not => 1 - self.term(a[0], d)?,
            Op::And | Op::Or => {
                let pass = Id::from(n.op == Op::And);
                for &j in a {
                    if self.term(j, d)? != pass {
                        return Some(1 - pass);
                    }
                }
                pass
            }
            Op::Ite => {
                let arm = 2 - self.term(a[0], d)?;
                self.term(a[arm], d)?
            }
            _ => return None,
        })
    }

    fn output(&mut self, mut i: Id, lhs: Id) -> Option<Id> {
        while self.t.nodes[i].op == Op::Ite {
            let a = &self.t.nodes[i].args;
            i = a[2 - self.term(a[0], 0)?];
        }
        let n = &self.t.nodes[i];
        if n.op != Op::Equal || n.args.len() != 2 || n.args[0] != lhs {
            return None;
        }
        self.term(n.args[1], 0)
    }

    // Drop all terms built for the other candidate states. Retain only
    // assigned values and their proper subterms, then replay on a fresh
    // structural model with the usual public off-constructor semantics.
    fn finish(self, roots: &[Id]) -> Option<Model> {
        let mut keep = vec![false; self.m.arena.len() + 2];
        for &v in &self.m.vars {
            keep[v] = true;
        }
        for (i, v) in self.m.arena.iter().enumerate().rev() {
            self.timer.tick().ok()?;
            if keep[i + 2]
                && let Ground::Term { fields, .. } = v
            {
                for &j in fields {
                    keep[j] = true;
                }
            }
        }
        let mut out = Model::initial(self.t, self.timer).ok()?;
        let mut map = vec![0; keep.len()];
        map[1] = 1;
        for (i, v) in self.m.arena.iter().enumerate() {
            self.timer.tick().ok()?;
            if keep[i + 2] {
                map[i + 2] = match *v {
                    Ground::Term { ctor, ref fields } => {
                        let args = fields.iter().map(|&j| map[j]).collect();
                        out.make(ctor, args).ok()?
                    }
                    Ground::Atom { ty, ordinal } => out.atom(ty, ordinal).ok()?,
                };
            }
        }
        out.vars = self.m.vars.iter().map(|&v| map[v]).collect();
        let checked = out.eval(self.t, roots, self.timer).ok()?;
        checked.iter().all(|&b| b == 1).then_some(out)
    }

    fn choices(&mut self, x: Id) -> Option<Vec<Id>> {
        let ty = self.t.nodes[x].sort;
        if ty == BOOL {
            return Some(vec![0, 1]);
        }
        let sort = &self.t.sorts[ty];
        if !sort.enumeration() || !(1..=16).contains(&sort.constructors.len()) {
            return None;
        }
        sort.constructors
            .clone()
            .map(|c| self.m.make(c, vec![]).ok())
            .collect()
    }
}

// Propagate entailed upper bounds from one fixed endpoint.
fn radii(links: &[Vec<Id>], i: Id) -> Vec<usize> {
    let mut d = vec![usize::MAX; links.len()];
    let mut q = VecDeque::from([i]);
    d[i] = 0;
    while let Some(x) = q.pop_front() {
        for &y in &links[x] {
            if d[y] == usize::MAX {
                d[y] = d[x] + 1;
                q.push_back(y);
            }
        }
    }
    d
}

fn next(m: &Model, field: &[Option<usize>], x: Id) -> Option<Id> {
    let Ground::Term { ctor, fields } = &m.arena[x.checked_sub(2)?] else {
        return None;
    };
    Some(fields[field[*ctor]?])
}

fn possible(m: &Model, field: &[Option<usize>], mut x: Id, goal: &[Id], limit: usize) -> bool {
    if limit > DEPTH {
        return true;
    }
    for d in 0..=limit {
        if goal[..goal.len().min(limit + 1 - d)].contains(&x) {
            return true;
        }
        let Some(p) = next(m, field, x) else {
            break;
        };
        x = p;
    }
    false
}

pub(in super::super) fn search(
    t: &Theory,
    roots: &[Id],
    classes: &[Id],
    links: &[Vec<Id>],
    ground: &[bool],
    field: &[Option<usize>],
    timer: &Timer<'_>,
) -> Option<Option<Model>> {
    if roots.len() > 256
        || t.nodes.iter().map(|n| n.args.len()).sum::<usize>() > 65536
        || timer.expired()
    {
        return None;
    }
    let chain = actions(t, roots, timer)?;
    if chain
        .windows(2)
        .any(|w| classes[w[0].target] != classes[w[1].source])
    {
        return None;
    }
    let mut e = Eval {
        t,
        timer,
        m: Model::initial(t, timer).ok()?,
        remaining: 8_000_000,
        vars: [(0, 0); 2],
    };
    let mut fixed = vec![None; t.nodes.len()];
    let mut slots = HashMap::new();
    for (i, n) in t.nodes.iter().enumerate() {
        if ground[i] {
            let v = match n.op {
                Op::Constant(b) => Id::from(b),
                Op::Construct(c) => {
                    let args = n
                        .args
                        .iter()
                        .map(|&j| fixed[classes[j]])
                        .collect::<Option<_>>()?;
                    e.m.make(c, args).ok()?
                }
                _ => return None,
            };
            if fixed[classes[i]].replace(v).is_some_and(|x| x != v) {
                return Some(None);
            }
        }
        if let Op::Select(c, k) = n.op {
            slots.insert((classes[n.args[0]], c, k), classes[i]);
        }
    }
    // Every selected field is total on this single-constructor sort.
    // The start and end records must be fixed in all models of the roots.
    let first = chain.first()?;
    let last = chain.last()?;
    let parts = |i: Id| {
        (0..first.rows.len())
            .map(|k| slots.get(&(classes[i], first.ctor, k)).copied())
            .collect::<Option<Vec<_>>>()
    };
    let record = |v: Id, fixed: &[Option<Id>]| {
        parts(v)?
            .into_iter()
            .map(|k| fixed[k])
            .collect::<Option<Vec<_>>>()
    };
    let start = e.m.make(first.ctor, record(first.source, &fixed)?).ok()?;
    let mut goals = Vec::new();
    for j in parts(last.target)? {
        let path = std::iter::successors(Some(fixed[j]?), |&v| next(&e.m, field, v))
            .take(DEPTH + 1)
            .collect::<Vec<_>>();
        goals.push((radii(links, j), path));
    }
    let mut states = vec![start];
    let mut history = Vec::new();
    for a in &chain {
        // Store one predecessor per distinct record. Future updates depend
        // only on that record and a fresh exhaustive choice, even if the
        // original formula also ties different choices to one another.
        let control = e.choices(a.choice)?;
        let mut layer = BTreeMap::new();
        for (i, &v) in states.iter().enumerate() {
            if i % 64 == 0 && timer.expired() {
                return None;
            }
            'choice: for &c in &control {
                e.vars = [(a.source, v), (a.choice, c)];
                let mut fields = Vec::with_capacity(a.rows.len());
                for (&(r, lhs), (radius, goal)) in a.rows.iter().zip(&goals) {
                    let f = e.output(r, lhs)?;
                    if !possible(&e.m, field, f, goal, radius[classes[lhs]]) {
                        continue 'choice;
                    }
                    fields.push(f);
                }
                let y = e.m.make(a.ctor, fields).ok()?;
                layer.entry(y).or_insert((v, c));
                if layer.len() > 8192 {
                    return None;
                }
            }
        }
        if layer.is_empty() {
            return Some(None);
        }
        states = layer.keys().copied().collect();
        history.push(layer);
    }
    // A witness still needs every omitted assertion and all equalities
    // between repeated controls or states. Verify the actual model.
    let mut v = *states.first()?;
    for (a, layer) in chain.iter().zip(history).rev() {
        let &(prev, c) = layer.get(&v)?;
        fixed[classes[a.target]] = Some(v);
        fixed[classes[a.source]] = Some(prev);
        fixed[classes[a.choice]] = Some(c);
        v = prev;
    }
    for (i, n) in t.nodes.iter().enumerate() {
        if let Op::Variable(k) = n.op {
            if let Some(v) = fixed[classes[i]] {
                e.m.vars[k] = v;
            } else if n.sort == t.nodes[first.source].sort {
                // Some records may constrain only a subset of fields. Fill
                // the unobserved slots for this candidate witness alone.
                let data = t.constructors[first.ctor]
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(j, &ty)| {
                        slots
                            .get(&(classes[i], first.ctor, j))
                            .and_then(|&id| fixed[id])
                            .unwrap_or(e.m.defaults[ty])
                    })
                    .collect();
                e.m.vars[k] = e.m.make(first.ctor, data).ok()?;
            }
        }
    }
    e.finish(roots).map(Some)
}
