//! Construct finite ground terms, then check every input assertion by
//! structural evaluation. No bit-vector codes survive into a model.

#[path = "coloring.rs"]
mod coloring;
#[path = "distinct.rs"]
mod distinct;
#[path = "functions.rs"]
mod functions;
#[path = "image.rs"]
pub(super) mod image;

use super::{encode::Row, *};
use std::collections::{BTreeMap, BTreeSet};

const MAX_PRINT: usize = 4 * 1024 * 1024;
type Key = (Sort, u64);
type Values = HashMap<Key, Id>;

#[derive(Clone, Hash, PartialEq, Eq)]
enum Ground {
    Term { ctor: usize, fields: Box<[Id]> },
    Atom { ty: Sort, ordinal: u64 },
}

impl Ground {
    fn fields(&self, c: usize) -> Option<&[Id]> {
        match self {
            Self::Term { ctor, fields } if c == *ctor => Some(fields),
            _ => None,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Model {
    // IDs 0 and 1 are reserved for false and true.
    arena: Vec<Ground>,
    index: HashMap<Ground, Id>,
    defaults: Vec<Id>,
    vars: Vec<Id>,
    // Ground tuple keys survive temporary assumptions being discarded.
    tables: Vec<BTreeMap<Vec<Id>, Id>>,
    off: HashMap<(usize, usize, Id), Id>,
    room: usize,
}

fn incomplete() -> Error {
    Error::Unsupported("incomplete datatype witness".into())
}

impl Model {
    fn make(&mut self, ctor: usize, args: Vec<Id>) -> Result<Id, Error> {
        self.intern(Ground::Term {
            ctor,
            fields: args.into_boxed_slice(),
        })
    }

    fn intern(&mut self, term: Ground) -> Result<Id, Error> {
        if let Some(&v) = self.index.get(&term) {
            return Ok(v);
        }
        self.room = self
            .room
            .checked_sub(match &term {
                Ground::Term { fields, .. } => 1 + fields.len(),
                Ground::Atom { .. } => 1,
            })
            .ok_or_else(incomplete)?;
        let v = self.arena.len() + 2;
        self.index.insert(term.clone(), v);
        self.arena.push(term);
        Ok(v)
    }

    fn initial(t: &Theory, timer: &Timer<'_>) -> Result<Self, Error> {
        let mut m = Self {
            defaults: vec![usize::MAX; t.sorts.len()],
            tables: vec![BTreeMap::new(); t.functions.len()],
            room: 4 * MAX_NODES,
            ..Self::default()
        };
        m.defaults[BOOL] = 0;
        for (s, d) in t.sorts.iter().enumerate() {
            if d.uninterpreted() {
                m.defaults[s] = m.atom(s, 0)?;
            }
        }
        for _ in 1..t.sorts.len() {
            let mut changed = false;
            for (s, d) in t.sorts.iter().enumerate().skip(1) {
                if m.defaults[s] != usize::MAX {
                    continue;
                }
                let c = d.inhabitant.ok_or_else(incomplete)?;
                let fields = &t.constructors[c].fields;
                if fields.iter().all(|&k| m.defaults[k] != usize::MAX) {
                    let mut args = Vec::with_capacity(fields.len());
                    for &k in fields {
                        timer.tick()?;
                        args.push(m.defaults[k]);
                    }
                    m.defaults[s] = m.make(c, args)?;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        m.vars = t.variables.iter().map(|&(_, ty)| m.defaults[ty]).collect();
        Ok(m)
    }

    // Mixed-radix indexing generates only the finite values we need.
    // The dependency graph here is acyclic and bounded by MAX_SORTS.
    fn finite(
        &mut self,
        t: &Theory,
        ty: Sort,
        mut k: u64,
        cache: &mut Values,
        timer: &Timer<'_>,
    ) -> Result<Id, Error> {
        if ty == BOOL {
            return Ok(k as Id);
        }
        if t.sorts[ty].uninterpreted() {
            return self.atom(ty, k);
        }
        if let Some(&v) = cache.get(&(ty, k)) {
            return Ok(v);
        }
        let key = (ty, k);
        let d = &t.sorts[ty];
        if d.enumeration() {
            return self.make(d.constructors.start + k as usize, vec![]);
        }
        for c in d.constructors.clone() {
            timer.tick()?;
            let ctor = &t.constructors[c];
            let mut size = 1u64;
            for &s in &ctor.fields {
                // All remaining factors are positive. As soon as this
                // constructor contains k, no further size is needed.
                if size > k {
                    break;
                }
                timer.tick()?;
                size = size.saturating_mul(t.sorts[s].count.ok_or_else(incomplete)?);
            }
            if k >= size {
                k -= size;
                continue;
            }
            let mut args = vec![];
            for &s in &ctor.fields {
                timer.tick()?;
                let base = t.sorts[s].count.ok_or_else(incomplete)?;
                args.push(self.finite(t, s, k % base, cache, timer)?);
                k /= base;
            }
            let v = self.make(c, args)?;
            cache.insert(key, v);
            return Ok(v);
        }
        Err(incomplete())
    }

    fn record(
        &mut self,
        t: &Theory,
        r: &Row<u64>,
        values: &mut Values,
        timer: &Timer<'_>,
    ) -> Result<(), Error> {
        let c = t.sorts[r.ty].constructors.start + r.tag as usize;
        let ctor = &t.constructors[c];
        let mut args = vec![];
        for (k, &s) in ctor.fields.iter().enumerate() {
            timer.tick()?;
            args.push(
                *values
                    .get(&(s, r.slots[ctor.offset + k]))
                    .ok_or_else(incomplete)?,
            );
        }
        let v = self.make(c, args)?;
        values.insert((r.ty, r.value), v);
        Ok(())
    }

    // Each infinite sort has a constructor with an infinite field. Follow
    // such a field to grow a term, filling other fields with inhabitants.
    fn marker(
        &mut self,
        t: &Theory,
        mut ty: Sort,
        depth: usize,
        cache: &mut HashMap<(Sort, usize), Id>,
        timer: &Timer<'_>,
    ) -> Result<Id, Error> {
        if depth > 4 * MAX_NODES {
            return Err(incomplete());
        }
        let mut path = vec![];
        let mut left = depth;
        while left > 0 && !cache.contains_key(&(ty, left)) {
            timer.tick()?;
            let (c, k) = t.sorts[ty].growth.ok_or_else(incomplete)?;
            path.push((c, k));
            left -= 1;
            ty = t.constructors[c].fields[k];
        }
        let mut v = if left == 0 {
            self.defaults[ty]
        } else {
            cache[&(ty, left)]
        };
        for (c, k) in path.into_iter().rev() {
            timer.tick()?;
            let mut args: Vec<_> = t.constructors[c]
                .fields
                .iter()
                .map(|&s| self.defaults[s])
                .collect();
            args[k] = v;
            v = self.make(c, args)?;
            left += 1;
            cache.insert((t.constructors[c].sort, left), v);
        }
        Ok(v)
    }

    fn assign(
        &mut self,
        t: &Theory,
        needed: &[BTreeSet<u64>],
        records: &HashMap<Key, &Row<u64>>,
        gap: usize,
        timer: &Timer<'_>,
    ) -> Result<Values, Error> {
        let mut values = HashMap::from([((BOOL, 0), 0), ((BOOL, 1), 1)]);
        let mut done = vec![false; t.sorts.len()];
        done[BOOL] = true;
        let mut cache = HashMap::new();
        for _ in 1..t.sorts.len() {
            let mut progress = false;
            for (ty, d) in t.sorts.iter().enumerate().skip(1) {
                if done[ty]
                    || d.count.is_none()
                    || !d
                        .constructors
                        .clone()
                        .all(|c| t.constructors[c].fields.iter().all(|&s| done[s]))
                {
                    continue;
                }
                done[ty] = true;
                progress = true;
                let mut used = HashSet::new();
                for &k in &needed[ty] {
                    timer.tick()?;
                    let key = (ty, k);
                    if d.enumeration() {
                        if k >= d.constructors.len() as u64 {
                            return Err(incomplete());
                        }
                        values.insert(key, self.make(d.constructors.start + k as usize, vec![])?);
                    } else if let Some(r) = records.get(&key) {
                        self.record(t, r, &mut values, timer)?;
                        used.insert(values[&key]);
                    }
                }
                let mut next = 0;
                for &k in &needed[ty] {
                    timer.tick()?;
                    if values.contains_key(&(ty, k)) {
                        continue;
                    }
                    loop {
                        let v = self.finite(t, ty, next, &mut cache, timer)?;
                        next += 1;
                        if used.insert(v) {
                            values.insert((ty, k), v);
                            break;
                        }
                    }
                }
            }
            if !progress {
                break;
            }
        }
        let mut depth = if gap == 1 { 0 } else { gap };
        let mut markers = HashMap::new();
        let mut ordered = vec![];
        for (ty, d) in t.sorts.iter().enumerate().skip(1) {
            if d.count.is_some() {
                continue;
            }
            for &k in &needed[ty] {
                timer.tick()?;
                if let Some(r) = records.get(&(ty, k)) {
                    ordered.push(*r);
                } else {
                    values.insert((ty, k), self.marker(t, ty, depth, &mut markers, timer)?);
                    depth = depth.saturating_add(gap);
                }
            }
        }
        // All infinite codes share one rank field in their high bits.
        ordered.sort_unstable_by_key(|r| r.value);
        for r in ordered {
            self.record(t, r, &mut values, timer)?;
        }
        Ok(values)
    }

    pub(super) fn checked(
        t: &Theory,
        live: &[bool],
        words: &[u64],
        rows: &[Row<u64>],
        roots: &[Id],
        timer: &Timer<'_>,
    ) -> Result<Self, Error> {
        let mut records = HashMap::new();
        let mut needed = vec![BTreeSet::new(); t.sorts.len()];
        for (n, &word) in words.iter().enumerate() {
            timer.tick()?;
            if live[n] {
                needed[t.nodes[n].sort].insert(word);
            }
        }
        for r in rows {
            records.insert((r.ty, r.value), r);
            let cid = t.sorts[r.ty].constructors.start + r.tag as usize;
            let c = &t.constructors[cid];
            for (k, &s) in c.fields.iter().enumerate() {
                timer.tick()?;
                needed[s].insert(r.slots[c.offset + k]);
            }
        }
        // Try short terms first. On collision separate marker heights by
        // more than any chain of observed rows plus the default heights.
        for gap in [1, records.len() + t.sorts.len() + 1] {
            let mut m = Self::initial(t, timer)?;
            let values = m.assign(t, &needed, &records, gap, timer)?;
            let ground = |i: Id| {
                values
                    .get(&(t.nodes[i].sort, words[i]))
                    .copied()
                    .ok_or_else(incomplete)
            };
            let mut conflict = false;
            for (i, n) in t.nodes.iter().enumerate() {
                timer.tick()?;
                if !live[i] {
                    continue;
                }
                match n.op {
                    Op::Variable(k) => m.vars[k] = ground(i)?,
                    Op::Apply(f) => {
                        let mut args = Vec::with_capacity(n.args.len());
                        for &j in &n.args {
                            timer.tick()?;
                            args.push(ground(j)?);
                        }
                        let out = ground(i)?;
                        if let Some(old) = m.tables[f].insert(args, out)
                            && old != out
                        {
                            conflict = true;
                            break;
                        }
                    }
                    Op::Select(c, k) => {
                        let arg = ground(n.args[0])?;
                        if m.arena[arg - 2].fields(c).is_none() {
                            let out = ground(i)?;
                            if let Some(old) = m.off.insert((c, k, arg), out)
                                && old != out
                            {
                                conflict = true;
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !conflict && m.eval_live(t, roots, live, timer)?.iter().all(|&v| v == 1) {
                return Ok(m);
            }
        }
        Err(incomplete())
    }

    pub(super) fn eval(
        &mut self,
        t: &Theory,
        roots: &[Id],
        timer: &Timer<'_>,
    ) -> Result<Vec<Id>, Error> {
        let live = t.live(roots, timer)?;
        self.eval_live(t, roots, &live, timer)
    }

    fn eval_live(
        &mut self,
        t: &Theory,
        roots: &[Id],
        live: &[bool],
        timer: &Timer<'_>,
    ) -> Result<Vec<Id>, Error> {
        self.evaluate(t, roots, live, timer, &[])
    }

    // Build a candidate function table from proposals for individual
    // applications. A tuple may be observed before a later call fills it.
    // Always replay all roots with the completed, fixed interpretation.
    fn trial(
        mut self,
        t: &Theory,
        roots: &[Id],
        live: &[bool],
        timer: &Timer<'_>,
        choices: &[Option<Id>],
    ) -> Option<Model> {
        self.evaluate(t, roots, live, timer, choices).ok()?;
        self.eval_live(t, roots, live, timer)
            .ok()?
            .iter()
            .all(|&b| b == 1)
            .then_some(self)
    }

    fn evaluate(
        &mut self,
        t: &Theory,
        roots: &[Id],
        live: &[bool],
        timer: &Timer<'_>,
        choices: &[Option<Id>],
    ) -> Result<Vec<Id>, Error> {
        let mut values = vec![0; t.nodes.len()];
        for (i, n) in t.nodes.iter().enumerate() {
            timer.tick()?;
            if !live[i] {
                continue;
            }
            let arg = |k: usize| values[n.args[k]];
            let mut args = n.args.iter().map(|&j| timer.tick().map(|()| values[j]));
            values[i] = match n.op {
                Op::Constant(b) => Id::from(b),
                Op::ModelValue(v) => v,
                Op::Parameter(_) => {
                    return Err(Error::Unsupported(
                        "uninstantiated datatype parameter".into(),
                    ));
                }
                Op::Variable(k) => {
                    if let Some(&Some(v)) = choices.get(i) {
                        self.vars[k] = v;
                    }
                    self.vars[k]
                }
                Op::Apply(f) => {
                    let tuple = args.collect::<Result<Vec<_>, _>>()?;
                    if let Some(&Some(v)) = choices.get(i) {
                        if let Some(old) = self.tables[f].insert(tuple, v)
                            && old != v
                        {
                            return Err(incomplete());
                        }
                        v
                    } else {
                        self.tables[f]
                            .get(&tuple)
                            .copied()
                            .unwrap_or(self.defaults[t.functions[f].result])
                    }
                }
                Op::Construct(c) => self.make(c, args.collect::<Result<_, _>>()?)?,
                Op::Test(c) => Id::from(self.arena[arg(0) - 2].fields(c).is_some()),
                Op::Select(c, k) => {
                    let v = arg(0);
                    let x = &self.arena[v - 2];
                    if let Some(fields) = x.fields(c) {
                        fields[k]
                    } else {
                        self.off
                            .get(&(c, k, v))
                            .copied()
                            .unwrap_or(self.defaults[t.constructors[c].fields[k]])
                    }
                }
                Op::Not => 1 - arg(0),
                Op::And => args.try_fold(1, |a, b| b.map(|x| a & x))?,
                Op::Or => args.try_fold(0, |a, b| b.map(|x| a | x))?,
                Op::Xor => args.try_fold(0, |a, b| b.map(|x| a ^ x))?,
                Op::Implies => {
                    let mut rev = args.rev();
                    let last = rev.next().expect("nonempty implication")?;
                    rev.try_fold(last, |a, b| b.map(|x| a | (1 - x)))?
                }
                Op::Ite => {
                    if arg(0) == 1 {
                        arg(1)
                    } else {
                        arg(2)
                    }
                }
                Op::Equal | Op::Distinct if n.args.len() == 2 => {
                    Id::from((arg(0) == arg(1)) == (n.op == Op::Equal))
                }
                Op::Equal | Op::Distinct => {
                    let mut seen = HashSet::new();
                    let mut ok = true;
                    for v in args {
                        let v = v?;
                        if n.op == Op::Equal {
                            ok = v == arg(0);
                        } else {
                            ok = seen.insert(v);
                        }
                        if !ok {
                            break;
                        }
                    }
                    Id::from(ok)
                }
            };
        }
        Ok(roots.iter().map(|&i| values[i]).collect())
    }

    pub(super) fn print(&self, t: &Theory, v: Id, out: &mut String) -> Result<(), Error> {
        let mut stack = vec![(v, false)];
        while let Some((v, space)) = stack.pop() {
            if out.len() > MAX_PRINT {
                return Err(Error::Unsupported(
                    "datatype value too large to print".into(),
                ));
            }
            if space {
                out.push(' ');
            }
            if v == usize::MAX {
                out.push(')');
            } else if v < 2 {
                out.push_str(if v == 0 { "false" } else { "true" });
            } else {
                match &self.arena[v - 2] {
                    Ground::Atom { ty, ordinal } => {
                        let _ = write!(
                            out,
                            "(as @bw!{ty}!{ordinal} {})",
                            Symbol(&t.sorts[*ty].name)
                        );
                    }
                    Ground::Term { ctor, fields } => {
                        if !fields.is_empty() {
                            out.push('(');
                        }
                        let _ = write!(out, "{}", Symbol(&t.constructors[*ctor].name));
                        if !fields.is_empty() {
                            stack.push((usize::MAX, false));
                            stack.extend(fields.iter().rev().map(|&j| (j, true)));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn text(&self, t: &Theory) -> Result<String, Error> {
        let mut out = String::from("(");
        for ((name, ty), &v) in t.variables.iter().zip(&self.vars) {
            let _ = write!(
                out,
                "\n  (define-fun {} () {} ",
                Symbol(name),
                Symbol(&t.sorts[*ty].name)
            );
            self.print(t, v, &mut out)?;
            out.push(')');
        }
        self.print_functions(t, &mut out)?;
        out.push_str("\n)");
        Ok(out)
    }
}
