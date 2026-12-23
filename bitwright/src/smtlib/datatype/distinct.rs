//! Large positive all-different constraints. Try an exact assignment
//! directly instead of first generating every pair of inequalities.

use super::*;
use std::borrow::Cow;

// If a recursive constructor carries a finite label, use its digits
// to distinguish many short values. For example, n Boolean lists
// then need logarithmic height instead of one new level per list.
// A second recursive field can also carry one bit by distinguishing
// the default inhabitant from a single application of the constructor.
struct Words {
    ctor: usize,
    tail: usize,
    label: usize,
    radix: usize,
    values: Vec<Id>,
}

impl Words {
    fn new(t: &Theory, ty: Sort) -> Option<Self> {
        let (ctor, tail) = t.sorts[ty].growth?;
        let fields = &t.constructors[ctor].fields;
        if fields[tail] != ty {
            return None;
        }
        let (label, radix) = fields
            .iter()
            .enumerate()
            .filter_map(|(j, &s)| {
                let n = if s == BOOL || (s == ty && j != tail) {
                    2
                } else if t.sorts[s].enumeration() {
                    t.sorts[s].constructors.len()
                } else {
                    0
                };
                (n >= 2).then_some((j, n))
            })
            .max_by_key(|&(j, n)| (n, fields[j] != ty))?;
        Some(Self {
            ctor,
            tail,
            label,
            radix,
            values: vec![],
        })
    }

    fn next(&mut self, model: &mut Model, t: &Theory, timer: &Timer<'_>) -> Option<Id> {
        let ctor = &t.constructors[self.ctor];
        let value = if self.values.is_empty() {
            model.defaults[ctor.sort]
        } else {
            let k = self.values.len() - 1;
            let digit = k % self.radix;
            let mut args = Vec::with_capacity(ctor.fields.len());
            for &s in &ctor.fields {
                timer.tick().ok()?;
                args.push(model.defaults[s]);
            }
            let ty = ctor.fields[self.label];
            args[self.label] = if ty == ctor.sort {
                if digit == 0 {
                    model.defaults[ty]
                } else {
                    model.make(self.ctor, args.clone()).ok()?
                }
            } else if ty == BOOL {
                digit
            } else {
                model
                    .make(t.sorts[ty].constructors.start + digit, vec![])
                    .ok()?
            };
            args[self.tail] = self.values[k / self.radix];
            model.make(self.ctor, args).ok()?
        };
        self.values.push(value);
        Some(value)
    }
}

// If every application of the same symbol agrees on all but one
// argument, distinct results require distinct values at that position.
// Equality here is restricted to classes of required equalities. In
// particular, equalities in a disjunction do not license a projection.
fn project(
    t: &Theory,
    row: &[Id],
    classes: &[Id],
    budget: &mut usize,
    timer: &Timer<'_>,
) -> Result<Option<Vec<Id>>, Error> {
    let head = &t.nodes[row[0]];
    if !matches!(head.op, Op::Apply(_)) || head.args.is_empty() {
        return Ok(None);
    }
    let Some(left) = budget.checked_sub(head.args.len().saturating_mul(row.len())) else {
        return Ok(None);
    };
    *budget = left;
    let mut slot = None;
    for &i in &row[1..] {
        let call = &t.nodes[i];
        if head.op != call.op {
            return Ok(None);
        }
        for (k, (&x, &y)) in head.args.iter().zip(&call.args).enumerate() {
            timer.tick()?;
            if classes[x] != classes[y] && slot.replace(k).is_some_and(|j| j != k) {
                return Ok(None);
            }
        }
    }
    // With no varying argument every input column already repeats.
    let k = slot.unwrap_or(0);
    let mut inputs = Vec::with_capacity(row.len());
    for &i in row {
        timer.tick()?;
        inputs.push(t.nodes[i].args[k]);
    }
    Ok(Some(inputs))
}

impl Model {
    pub(in super::super) fn separate(
        t: &Theory,
        live: &[bool],
        roots: &[Id],
        timer: &Timer<'_>,
    ) -> Option<Option<Model>> {
        let size = t.nodes.len();
        if !t
            .nodes
            .iter()
            .zip(live)
            .any(|(n, &on)| on && n.op == Op::Distinct && n.args.len() >= 8)
        {
            return None;
        }
        // Only positive conjuncts are premises. An alternative, a guard
        // or a negated equality never merges classes.
        let mut active = vec![false; size];
        for &r in roots {
            active[r] = true;
        }
        let mut classes = (0..size).collect::<Vec<_>>();
        let mut rows: Vec<Cow<'_, [Id]>> = Vec::new();
        for (i, n) in t.nodes.iter().enumerate().rev() {
            if !active[i] {
                continue;
            }
            match n.op {
                Op::And => {
                    for &j in &n.args {
                        timer.tick().ok()?;
                        active[j] = true;
                    }
                }
                Op::Equal => {
                    for pair in n.args.windows(2) {
                        timer.tick().ok()?;
                        distance::union(&mut classes, pair[0], pair[1]);
                    }
                }
                Op::Distinct => {
                    let ty = t.nodes[n.args[0]].sort;
                    if t.sorts[ty]
                        .count
                        .is_some_and(|k| k < MANY && k < n.args.len() as u64)
                    {
                        return Some(None);
                    }
                    rows.push(Cow::Borrowed(&n.args));
                }
                _ => {}
            }
        }
        if !rows.iter().any(|a| a.len() >= 8) {
            return None;
        }
        let mut m = Self::initial(t, timer).ok()?;
        let mut values = vec![None; size];
        let mut assignable = vec![false; size];
        for (i, n) in t.nodes.iter().enumerate() {
            if !live[i] {
                continue;
            }
            timer.tick().ok()?;
            let at = distance::root(&mut classes, i);
            classes[i] = at;
            let v = match n.op {
                Op::Variable(_) | Op::Apply(_) => {
                    assignable[at] = true;
                    continue;
                }
                Op::Constant(b) => Id::from(b),
                Op::Construct(c) => {
                    let Some(fields) = n
                        .args
                        .iter()
                        .map(|&j| timer.tick().map(|()| values[classes[j]]))
                        .collect::<Result<Option<_>, _>>()
                        .ok()?
                    else {
                        continue;
                    };
                    m.make(c, fields).ok()?
                }
                _ => continue,
            };
            if values[at].replace(v).is_some_and(|old| old != v) {
                return Some(None);
            }
        }
        let mut budget = MAX_UF_NODES;
        let mut cursor = 0;
        while cursor < rows.len() && budget > 0 && !t.functions.is_empty() {
            timer.tick().ok()?;
            if let Some(inputs) = project(t, &rows[cursor], &classes, &mut budget, timer).ok()? {
                let ty = t.nodes[inputs[0]].sort;
                if t.sorts[ty].count.is_some_and(|k| k < inputs.len() as u64) {
                    return Some(None);
                }
                rows.push(Cow::Owned(inputs));
            }
            cursor += 1;
        }
        let mut used = HashSet::new();
        let mut seen = HashSet::new();
        for row in &rows {
            used.clear();
            seen.clear();
            for &j in row.iter() {
                timer.tick().ok()?;
                let x = classes[j];
                if !seen.insert(x) || values[x].is_some_and(|v| !used.insert(v)) {
                    return Some(None);
                }
            }
        }

        // Every value above is mandatory. From here on assignments are
        // guesses. Even a collision or exhaustion in a later row merely
        // sends the original input to the ordinary solver.
        let mut finite = Values::new();
        let mut depths = HashMap::new();
        for row in &rows {
            let args = row.as_ref();
            let ty = t.nodes[args[0]].sort;
            let mut k = 0;
            let mut words = Words::new(t, ty);
            used.clear();
            for &j in args {
                timer.tick().ok()?;
                if values[classes[j]].is_some_and(|v| !used.insert(v)) {
                    return None;
                }
            }
            for &j in args {
                let x = classes[j];
                if values[x].is_some() {
                    continue;
                }
                if !assignable[x] {
                    return None;
                }
                loop {
                    timer.tick().ok()?;
                    let v = if let Some(n) = t.sorts[ty].count {
                        if k as u64 >= n {
                            return None;
                        }
                        m.finite(t, ty, k as u64, &mut finite, timer).ok()?
                    } else if let Some(words) = &mut words {
                        words.next(&mut m, t, timer)?
                    } else {
                        m.marker(t, ty, k, &mut depths, timer).ok()?
                    };
                    k += 1;
                    if used.insert(v) {
                        values[x] = Some(v);
                        break;
                    }
                }
            }
        }
        if !t.functions.is_empty() {
            // Each class representative maps to itself. Spread the proposed
            // values to calls and variables before replaying the assertions.
            for (i, &class) in classes.iter().enumerate() {
                timer.tick().ok()?;
                values[i] = values[class];
            }
            return m.trial(t, roots, live, timer, &values).map(Some);
        }
        for (i, n) in t.nodes.iter().enumerate() {
            if let Op::Variable(k) = n.op
                && let Some(v) = values[classes[i]]
            {
                m.vars[k] = v;
            }
        }
        m.eval_live(t, roots, live, timer)
            .ok()?
            .iter()
            .all(|&b| b == 1)
            .then_some(Some(m))
    }
}
