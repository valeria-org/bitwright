//! Close forced equalities before introducing codes for observed values.
//! Selectors are total, so a selector has one result per input class even
//! when its input belongs to a different constructor.

use super::{distance::root, *};

type Fields = HashMap<(usize, usize), Id>;

fn forced(t: &Theory, roots: &[Id], timer: &Timer<'_>) -> Result<Vec<(Id, Id)>, Error> {
    let mut equal = Vec::new();
    let mut seen = vec![[false; 2]; t.nodes.len()];
    let mut pending = roots.iter().map(|&i| (i, true)).collect::<Vec<_>>();
    while let Some((i, yes)) = pending.pop() {
        timer.tick()?;
        if std::mem::replace(&mut seen[i][yes as usize], true) {
            continue;
        }
        let n = &t.nodes[i];
        let a = &n.args;
        match n.op {
            Op::Not => pending.push((a[0], !yes)),
            Op::And | Op::Or if (n.op == Op::And) == yes => {
                for &j in a {
                    timer.tick()?;
                    pending.push((j, yes));
                }
            }
            Op::Equal if yes => {
                for &j in &a[1..] {
                    timer.tick()?;
                    equal.push((a[0], j));
                }
            }
            Op::Distinct if !yes && a.len() == 2 => equal.push((a[0], a[1])),
            _ => {}
        }
    }
    Ok(equal)
}

// Track small ground applications under the classes of their arguments.
// On a union, only applications using the smaller class change signature.
// The full table check in the solver still covers calls outside this index.
struct Calls {
    users: HashMap<Id, Vec<Id>>,
    terms: HashMap<Node, Id>,
}

impl Calls {
    fn new(t: &Theory, live: &[bool], timer: &Timer<'_>) -> Result<Self, Error> {
        let mut users = HashMap::<Id, Vec<Id>>::new();
        let mut terms = HashMap::new();
        let mut remaining = 65_536;
        if t.uf {
            for (i, n) in t.nodes.iter().enumerate() {
                timer.tick()?;
                if !live[i] || !matches!(n.op, Op::Apply(_)) || !(1..=8).contains(&n.args.len()) {
                    continue;
                }
                if remaining < n.args.len() {
                    break;
                }
                remaining -= n.args.len();
                for &j in &n.args {
                    users.entry(j).or_default().push(i);
                }
                terms.insert(n.clone(), i);
            }
        }
        Ok(Self { users, terms })
    }

    fn merge(
        &mut self,
        t: &Theory,
        parent: &mut [Id],
        [x, y]: [Id; 2],
        equal: &mut Vec<(Id, Id)>,
        timer: &Timer<'_>,
    ) -> Result<(), Error> {
        let Some(mut changed) = self.users.remove(&y) else {
            parent[y] = x;
            return Ok(());
        };
        let term = |i: Id, classes: &mut [Id]| {
            let mut n = t.nodes[i].clone();
            for a in &mut n.args {
                *a = root(classes, *a);
            }
            n
        };
        // A signature that contains y cannot be used after the union.
        // Remove all the old keys first, including any repeated argument.
        for &i in &changed {
            timer.tick()?;
            self.terms.remove(&term(i, parent));
        }
        parent[y] = x;
        for &i in &changed {
            timer.tick()?;
            if let Some(j) = self.terms.insert(term(i, parent), i)
                && root(parent, i) != root(parent, j)
            {
                equal.push((i, j));
            }
        }
        self.users.entry(x).or_default().append(&mut changed);
        Ok(())
    }
}

pub(super) fn classes(
    t: &Theory,
    live: &[bool],
    roots: &[Id],
    timer: &Timer<'_>,
) -> Result<Vec<Id>, Error> {
    let mut parent = (0..t.nodes.len()).collect::<Vec<_>>();
    if !t
        .nodes
        .iter()
        .zip(live)
        .any(|(n, &used)| used && matches!(n.op, Op::Select(..) | Op::Apply(_)))
    {
        return Ok(parent);
    }
    let mut equal = forced(t, roots, timer)?;
    let mut by_term: HashMap<Id, Fields> = HashMap::new();
    for (i, n) in t.nodes.iter().enumerate() {
        if !live[i] {
            continue;
        }
        timer.tick()?;
        // Each constructor application supplies exactly its own selectors.
        // Leave every other selector free until we see an application.
        match n.op {
            Op::Construct(c) if !n.args.is_empty() => {
                let fields = by_term.entry(i).or_default();
                for (k, &a) in n.args.iter().enumerate() {
                    timer.tick()?;
                    fields.insert((c, k), a);
                }
            }
            Op::Select(c, k) => {
                let fields = by_term.entry(n.args[0]).or_default();
                if let Some(j) = fields.insert((c, k), i) {
                    equal.push((i, j));
                }
            }
            _ => {}
        }
    }
    // Move the smaller class into the larger one. Matching fields generate
    // further equalities without rescanning the DAG after each union.
    if equal.is_empty() {
        return Ok(parent);
    }
    let mut calls = Calls::new(t, live, timer)?;
    let mut size = vec![1; t.nodes.len()];
    while let Some((i, j)) = equal.pop() {
        timer.tick()?;
        let mut x = root(&mut parent, i);
        let mut y = root(&mut parent, j);
        if x == y {
            continue;
        }
        debug_assert_eq!(t.nodes[x].sort, t.nodes[y].sort);
        if size[x] < size[y] {
            std::mem::swap(&mut x, &mut y);
        }
        size[x] += size[y];
        calls.merge(t, &mut parent, [x, y], &mut equal, timer)?;
        if let Some(src) = by_term.remove(&y) {
            let dst = by_term.entry(x).or_default();
            for (key, a) in src {
                timer.tick()?;
                if let Some(b) = dst.insert(key, a) {
                    equal.push((a, b));
                }
            }
        }
    }
    // Encode in topological order, independently of union order.
    size.fill(usize::MAX);
    for i in 0..parent.len() {
        timer.tick()?;
        let r = root(&mut parent, i);
        parent[i] = r;
        size[r] = size[r].min(i);
    }
    for p in &mut parent {
        *p = size[*p];
    }
    Ok(parent)
}
