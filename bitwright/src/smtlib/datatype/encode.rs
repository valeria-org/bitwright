//! Finite reduction for ground terms. Each value has a local name.
//! Only observed constructors, selectors and testers need structural rows.

use super::{model::Model, *};
use crate::{Expr, Width};

const MAX_SLOTS: usize = 250_000;
const MAX_REFINEMENTS: usize = 48;

pub(super) struct Row<V> {
    pub ty: Sort,
    pub value: V,
    pub tag: V,
    pub slots: Vec<V>,
}

fn width(count: u64) -> Result<Width, Error> {
    Ok(Width::new(
        (64 - count.saturating_sub(1).leading_zeros()).max(1) as u16,
    )?)
}

fn constant(cx: &mut Context, d: &Data, c: usize) -> Result<Expr, Error> {
    cx.constant_u64(
        width(d.constructors.len() as u64)?,
        (c - d.constructors.start) as u64,
    )
}

fn imply(cx: &mut Context, guard: Expr, conclusion: Expr) -> Result<Expr, Error> {
    let neg = cx.not(guard)?;
    cx.or(neg, conclusion)
}

struct Sample {
    terms: Vec<u64>,
    rows: Vec<Row<u64>>,
}

// The backend sees only temporary assumptions. A session can reuse
// its private symbol names by width across checks, while all datatype
// rows and interpretations remain local to the individual query.
pub(super) type Pool = HashMap<u16, Vec<Expr>>;

struct Reduction<'a> {
    timer: &'a Timer<'a>,
    pool: &'a mut Pool,
    used: [usize; 65],
    t: &'a Theory,
    cx: &'a mut Context,
    terms: Vec<Expr>,
    rows: Vec<Row<Expr>>,
    lookup: HashMap<(Sort, Expr), usize>,
    calls: HashMap<(usize, Vec<Expr>), Expr>,
    side: Vec<Expr>,
    names: u64,
    rank: Width,
    rank_offset: u16,
    remaining: usize,
}

impl Reduction<'_> {
    fn word(&mut self, w: Width) -> Result<Expr, Error> {
        let n = &mut self.used[w.bits() as usize];
        let by_width = self.pool.entry(w.bits()).or_default();
        if *n == by_width.len() {
            by_width.push(self.cx.fresh_symbol(w)?);
        }
        let v = by_width[*n];
        *n += 1;
        Ok(v)
    }

    fn bounded(&mut self, n: u64) -> Result<Expr, Error> {
        let w = width(n)?;
        if n == 1 {
            return self.cx.constant_u64(w, 0);
        }
        let v = self.word(w)?;
        if !n.is_power_of_two() {
            let end = self.cx.constant_u64(w, n)?;
            self.side.push(self.cx.ult(v, end)?);
        }
        Ok(v)
    }

    fn fresh(&mut self, ty: Sort) -> Result<Expr, Error> {
        let d = &self.t.sorts[ty];
        if let Some(n) = d.count {
            // Equal codes mean equal values. Restrict to at most the true
            // finite domain size, giving enums their actual ordinal codes.
            self.bounded(if d.enumeration() {
                n
            } else {
                n.min(self.names)
            })
        } else {
            // High bits order the observed subterm graph, not the height
            // of a ground witness. Every such DAG has a bounded ranking.
            self.word(Width::new(self.rank_offset + self.rank.bits())?)
        }
    }

    fn observe(
        &mut self,
        ty: Sort,
        value: Expr,
        known: Option<(usize, &[Id])>,
    ) -> Result<usize, Error> {
        if let Some(&j) = self.lookup.get(&(ty, value)) {
            return Ok(j);
        }
        let d = &self.t.sorts[ty];
        let count = d.constructors.len() as u64;
        // Put a constructor tag directly in an infinite term's low bits:
        // equality now propagates tests without a round of congruence.
        let tag = if d.count.is_none() && count > 1 {
            let w = width(count)?;
            let raw = self.cx.extract(value, 0, w)?;
            if let Some((c, _)) = known {
                let tag = constant(self.cx, d, c)?;
                self.side.push(self.cx.eq(raw, tag)?);
                tag
            } else {
                if !count.is_power_of_two() {
                    let end = self.cx.constant_u64(w, count)?;
                    self.side.push(self.cx.ult(raw, end)?);
                }
                raw
            }
        } else if let Some((c, _)) = known {
            constant(self.cx, d, c)?
        } else {
            self.bounded(count)?
        };
        let mut slots = Vec::with_capacity(d.fields);
        for c in d.constructors.clone() {
            self.timer.tick()?;
            let ctor = &self.t.constructors[c];
            let infinite = ctor
                .fields
                .iter()
                .filter(|&&s| self.t.sorts[s].count.is_none())
                .count();
            if d.count.is_none() && ctor.fields.is_empty() {
                // A nullary value is unique. It can always use name
                // and rank zero with its own tag.
                let k = constant(self.cx, d, c)?;
                let active = self.cx.eq(tag, k)?;
                let canonical = self.cx.constant_u64(
                    Width::new(self.rank_offset + self.rank.bits())?,
                    (c - d.constructors.start) as u64,
                )?;
                let same = self.cx.eq(value, canonical)?;
                self.side.push(imply(self.cx, active, same)?);
            } else if d.count.is_none() && infinite == 0 {
                let k = constant(self.cx, d, c)?;
                let active = self.cx.eq(tag, k)?;
                let height = self.cx.extract(value, self.rank_offset, self.rank)?;
                let zero = self.cx.constant_u64(self.rank, 0)?;
                let leaf = self.cx.eq(height, zero)?;
                self.side.push(imply(self.cx, active, leaf)?);
            }
            let args = known.filter(|&(k, _)| c == k).map(|p| p.1);
            for (j, &sort) in ctor.fields.iter().enumerate() {
                self.timer.tick()?;
                let v = if let Some(a) = args {
                    self.terms[a[j]]
                } else {
                    self.fresh(sort)?
                };
                if self.t.sorts[sort].count.is_none() {
                    let lo = self.rank_offset;
                    let parent = self.cx.extract(value, lo, self.rank)?;
                    let child = self.cx.extract(v, lo, self.rank)?;
                    // A longest path in the observed subterm graph is
                    // bounded by its row count. With a single outgoing
                    // edge this path has exactly the child rank plus one.
                    let before = if infinite == 1 {
                        let one = self.cx.constant_u64(self.rank, 1)?;
                        let zero = self.cx.constant_u64(self.rank, 0)?;
                        let successor = self.cx.add(child, one)?;
                        let next = self.cx.eq(parent, successor)?;
                        let wrap = self.cx.eq(parent, zero)?;
                        let positive = self.cx.not(wrap)?;
                        self.cx.and(next, positive)?
                    } else {
                        self.cx.ult(child, parent)?
                    };
                    let k = constant(self.cx, d, c)?;
                    let active = self.cx.eq(tag, k)?;
                    // A selector of another constructor is unconstrained.
                    self.side.push(imply(self.cx, active, before)?);
                }
                slots.push(v);
            }
        }
        let j = self.rows.len();
        self.lookup.insert((ty, value), j);
        self.rows.push(Row {
            ty,
            value,
            tag,
            slots,
        });
        Ok(j)
    }

    fn term(&mut self, n: &Node) -> Result<Expr, Error> {
        let a = &n.args;
        let d = &self.t.sorts[n.sort];
        match n.op {
            Op::Constant(b) => self.cx.bool(b),
            Op::ModelValue(_) => Err(Error::Unsupported(
                "abstract value outside a model request".into(),
            )),
            Op::Parameter(_) => Err(Error::Unsupported(
                "uninstantiated datatype parameter".into(),
            )),
            Op::Variable(_) => self.fresh(n.sort),
            Op::Apply(f) => {
                // Already merged arguments share a result immediately.
                // Other calls may coincide only in a proposed model.
                let mut args = Vec::with_capacity(a.len());
                for &j in a {
                    self.timer.tick()?;
                    args.push(self.terms[j]);
                }
                let key = (f, args);
                if let Some(&v) = self.calls.get(&key) {
                    return Ok(v);
                }
                let value = self.fresh(n.sort)?;
                self.calls.insert(key, value);
                Ok(value)
            }
            Op::Construct(c) if d.enumeration() => constant(self.cx, d, c),
            Op::Construct(c) => {
                let v = self.fresh(n.sort)?;
                self.observe(n.sort, v, Some((c, a)))?;
                Ok(v)
            }
            Op::Select(c, k) => {
                let ctor = &self.t.constructors[c];
                let j = self.observe(ctor.sort, self.terms[a[0]], None)?;
                Ok(self.rows[j].slots[ctor.offset + k])
            }
            Op::Test(c) => {
                let ty = self.t.constructors[c].sort;
                let d = &self.t.sorts[ty];
                let arg = self.terms[a[0]];
                let tag = if d.enumeration() {
                    arg
                } else {
                    let j = self.observe(ty, arg, None)?;
                    self.rows[j].tag
                };
                let k = constant(self.cx, d, c)?;
                self.cx.eq(tag, k)
            }
            Op::Not => self.cx.not(self.terms[a[0]]),
            Op::Ite => self
                .cx
                .select(self.terms[a[0]], self.terms[a[1]], self.terms[a[2]]),
            Op::And | Op::Or | Op::Xor | Op::Implies => {
                let mut v = self.terms[a[a.len() - 1]];
                for &j in a[..a.len() - 1].iter().rev() {
                    self.timer.tick()?;
                    let x = self.terms[j];
                    v = match n.op {
                        Op::And => self.cx.and(x, v)?,
                        Op::Or => self.cx.or(x, v)?,
                        Op::Xor => self.cx.xor(x, v)?,
                        _ => imply(self.cx, x, v)?,
                    };
                }
                Ok(v)
            }
            Op::Equal => {
                let mut all = self.cx.bool(true)?;
                for &i in &a[1..] {
                    self.timer.tick()?;
                    let same = self.cx.eq(self.terms[a[0]], self.terms[i])?;
                    all = self.cx.and(all, same)?;
                }
                Ok(all)
            }
            Op::Distinct => {
                let domain = &self.t.sorts[self.t.nodes[a[0]].sort];
                if domain.count.is_some_and(|k| k < a.len() as u64) {
                    return self.cx.bool(false);
                }
                self.charge(a.len().saturating_mul(a.len() - 1) / 2)?;
                let mut all = self.cx.bool(true)?;
                for (j, &i) in a.iter().enumerate() {
                    for &k in &a[..j] {
                        self.timer.tick()?;
                        let same = self.cx.eq(self.terms[i], self.terms[k])?;
                        let ne = self.cx.not(same)?;
                        all = self.cx.and(all, ne)?;
                    }
                }
                Ok(all)
            }
        }
    }

    fn charge(&mut self, n: usize) -> Result<(), Error> {
        self.remaining = self
            .remaining
            .checked_sub(n)
            .ok_or_else(|| Error::Unsupported("datatype relation limit".into()))?;
        Ok(())
    }

    fn relate(&mut self, i: usize, j: usize) -> Result<(), Error> {
        let d = &self.t.sorts[self.rows[i].ty];
        self.charge(1 + d.fields + d.constructors.len())?;
        let (x, y) = (&self.rows[i], &self.rows[j]);
        let same = self.cx.eq(x.value, y.value)?;
        let tag = self.cx.eq(x.tag, y.tag)?;
        let mut all = tag;
        let mut shape = tag;
        for c in d.constructors.clone() {
            self.timer.tick()?;
            let ctor = &self.t.constructors[c];
            if ctor.fields.is_empty() {
                continue;
            }
            let mut fields = self.cx.bool(true)?;
            for k in ctor.offset..ctor.offset + ctor.fields.len() {
                self.timer.tick()?;
                let eq = self.cx.eq(x.slots[k], y.slots[k])?;
                fields = self.cx.and(fields, eq)?;
            }
            all = self.cx.and(all, fields)?;
            let index = constant(self.cx, d, c)?;
            let active = self.cx.eq(x.tag, index)?;
            let selected = imply(self.cx, active, fields)?;
            shape = self.cx.and(shape, selected)?;
        }
        // Congruence includes wrong-constructor applications. The reverse
        // direction uses only the fields of the actual constructor.
        self.side.push(imply(self.cx, same, all)?);
        self.side.push(imply(self.cx, shape, same)?);
        Ok(())
    }

    fn sample(
        &mut self,
        solver: &Solver,
        deadline: Option<Deadline<'_>>,
    ) -> Result<Option<Sample>, Error> {
        let mut expr = self.terms.clone();
        for r in &self.rows {
            self.timer.tick()?;
            expr.extend([r.value, r.tag]);
            expr.extend_from_slice(&r.slots);
        }
        let Some(vals) = solver.model_values_until(self.cx, &expr, deadline)? else {
            return Ok(None);
        };
        let mut words = vals
            .iter()
            .map(|x| x.to_u64().expect("bounded datatype code"));
        let terms = words.by_ref().take(self.terms.len()).collect();
        let mut rows = Vec::new();
        for r in &self.rows {
            self.timer.tick()?;
            let value = words.next().expect("row value");
            let tag = words.next().expect("row tag");
            let slots = words.by_ref().take(r.slots.len()).collect();
            rows.push(Row {
                ty: r.ty,
                value,
                tag,
                slots,
            });
        }
        Ok(Some(Sample { terms, rows }))
    }

    // A long comparison f(g(...x...)) = f(g(...y...)) can expose just
    // one violated pair per round. Descend through the common context
    // and add one implication from equality of its holes. This needs
    // only congruence, never injectivity of an uninterpreted function.
    fn aligned(&mut self, live: &[bool]) -> Result<(), Error> {
        let t = self.t;
        let mut budget = 4096;
        let mut pending = Vec::new();
        let mut seen = HashSet::new();
        for (n, &on) in t.nodes.iter().zip(live) {
            self.timer.tick()?;
            if !on || !matches!(n.op, Op::Equal | Op::Distinct) {
                continue;
            }
            let &[left, right] = n.args.as_ref() else {
                continue;
            };
            let op = t.nodes[left].op;
            if !matches!(op, Op::Apply(_))
                || op != t.nodes[right].op
                || self.terms[left] == self.terms[right]
            {
                continue;
            }
            seen.clear();
            pending.push((left, right));
            let mut guard = self.cx.bool(true)?;
            while let Some((i, j)) = pending.pop() {
                self.timer.tick()?;
                if self.terms[i] == self.terms[j] || !seen.insert((i, j)) {
                    continue;
                }
                let (x, y) = (&t.nodes[i], &t.nodes[j]);
                if x.op == y.op
                    && matches!(
                        x.op,
                        Op::Apply(_) | Op::Construct(_) | Op::Select(..) | Op::Test(_)
                    )
                {
                    if x.args.len() > budget {
                        return Ok(());
                    }
                    budget -= x.args.len();
                    pending.extend(x.args.iter().copied().zip(y.args.iter().copied()));
                } else {
                    let same = self.cx.eq(self.terms[i], self.terms[j])?;
                    guard = self.cx.and(guard, same)?;
                }
            }
            let result = self.cx.eq(self.terms[left], self.terms[right])?;
            self.side.push(imply(self.cx, guard, result)?);
        }
        Ok(())
    }

    // An interpretation must be single valued on each tuple of argument
    // values. Each violated pair adds a universally valid ground instance
    // of congruence. Keep those lemmas local to the current check.
    fn functions(&mut self, applications: &[Id], words: &[u64]) -> Result<bool, Error> {
        let mut seen = HashMap::new();
        let mut changed = false;
        for &i in applications {
            self.timer.tick()?;
            let n = &self.t.nodes[i];
            let mut tuple = Vec::with_capacity(n.args.len());
            for &j in &n.args {
                self.timer.tick()?;
                tuple.push(words[j]);
            }
            let j = *seen.entry((n.op, tuple)).or_insert(i);
            if words[i] == words[j] {
                continue;
            }
            self.charge(1 + n.args.len())?;
            let mut guard = self.cx.bool(true)?;
            for (&x, &y) in n.args.iter().zip(&self.t.nodes[j].args) {
                self.timer.tick()?;
                let same = self.cx.eq(self.terms[x], self.terms[y])?;
                guard = self.cx.and(guard, same)?;
            }
            let result = self.cx.eq(self.terms[i], self.terms[j])?;
            self.side.push(imply(self.cx, guard, result)?);
            changed = true;
        }
        Ok(changed)
    }

    fn refine(&mut self, rows: &[Row<u64>]) -> Result<bool, Error> {
        let mut codes = HashMap::new();
        let mut shapes = HashMap::new();
        let mut changed = false;
        for (i, r) in rows.iter().enumerate() {
            self.timer.tick()?;
            if let Some(j) = codes.insert((r.ty, r.value), i)
                && (rows[j].tag != r.tag || rows[j].slots != r.slots)
            {
                self.relate(i, j)?;
                changed = true;
            }
            let d = &self.t.sorts[r.ty];
            if r.tag >= d.constructors.len() as u64 {
                return Err(Error::Unsupported("invalid datatype model tag".into()));
            }
            let c = d.constructors.start + r.tag as usize;
            let ctor = &self.t.constructors[c];
            let selected = &r.slots[ctor.offset..ctor.offset + ctor.fields.len()];
            if let Some(j) = shapes.insert((c, selected), i)
                && rows[j].value != r.value
            {
                self.relate(i, j)?;
                changed = true;
            }
        }
        Ok(changed)
    }
}

pub(super) fn solve(
    t: &Theory,
    cx: &mut Context,
    solver: &mut Solver,
    roots: &[Id],
    deadline: Option<Deadline<'_>>,
    pool: &mut Pool,
) -> Result<Option<Model>, Unknown> {
    let timer = Timer {
        deadline,
        ..Timer::default()
    };
    let unsupported = |e: Error| {
        if timer.expired() {
            Unknown::Deadline
        } else {
            Unknown::Unsupported(e.to_string())
        }
    };
    if timer.expired() {
        return Err(Unknown::Deadline);
    }
    let live = t.live(roots, &timer).map_err(unsupported)?;
    let mut analysis = distance::analyze(t, &live, roots, &timer);
    if !analysis.conflict
        && analysis.model.is_none()
        && !timer.expired()
        && let Some(m) = Model::color(t, &live, roots, &timer)
            .or_else(|| Model::separate(t, &live, roots, &timer))
    {
        analysis.conflict = m.is_none();
        analysis.model = m;
    }
    if timer.expired() {
        return Err(Unknown::Deadline);
    }
    if analysis.conflict || analysis.model.is_some() {
        // This theory check has no underlying Boolean premises. The
        // session retains all original assertion and assumption labels.
        let decision = if analysis.conflict {
            Err(vec![])
        } else {
            Ok(vec![])
        };
        if solver
            .arithmetic_decision(cx, &[], decision, crate::solve::DecidedBy::Congruence)
            .map_err(unsupported)?
            .is_some()
        {
            return Ok(analysis.model);
        }
    }
    let count = live.iter().filter(|&&b| b).count();
    // Bound the available names by the number of terms plus all possible
    // selector results on observed rows. Each observed edge starts at a
    // term; ranking the rows requires at most count + 1 distinct levels.
    let mut names = count + 1;
    for (n, &used) in t.nodes.iter().zip(&live) {
        if !used {
            continue;
        }
        let ty = match n.op {
            Op::Construct(c) | Op::Select(c, _) | Op::Test(c) => t.constructors[c].sort,
            _ => continue,
        };
        names = names.saturating_add(t.sorts[ty].fields);
    }
    if names > MAX_SLOTS {
        return Err(Unknown::Unsupported("datatype slot limit".into()));
    }
    // Keep an independent name for every potentially distinct value
    // even if all of them share one tag and rank. The rank starts at the
    // same bit in every infinite sort, including mutually recursive sorts.
    let max_tags = t
        .sorts
        .iter()
        .filter(|d| d.count.is_none())
        .map(|d| d.constructors.len())
        .max()
        .unwrap_or(1);
    let tag_bits = if max_tags > 1 {
        width(max_tags as u64).map_err(unsupported)?.bits()
    } else {
        0
    };
    let rank_offset = width(names as u64).map_err(unsupported)?.bits() + tag_bits;
    let rank = width(count as u64 + 1).map_err(unsupported)?;
    if rank_offset + rank.bits() > 64 {
        return Err(Unknown::Unsupported("datatype code limit".into()));
    }
    let zero = cx.bool(false).map_err(unsupported)?;
    let mut r = Reduction {
        timer: &timer,
        pool,
        used: [0; 65],
        t,
        cx,
        terms: vec![zero; t.nodes.len()],
        rows: vec![],
        lookup: HashMap::new(),
        calls: HashMap::new(),
        side: vec![],
        names: names as u64,
        rank,
        rank_offset,
        remaining: MAX_SLOTS,
    };
    let mut applications = Vec::new();
    let aliases = aliases::classes(t, &live, roots, &timer).map_err(unsupported)?;
    for (i, n) in t.nodes.iter().enumerate() {
        if i % 256 == 0 && timer.expired() {
            return Err(Unknown::Deadline);
        }
        if live[i] {
            if matches!(n.op, Op::Apply(_)) {
                applications.push(i);
            }
            let j = aliases[i];
            if i == j {
                r.terms[i] = r.term(n).map_err(unsupported)?;
            } else {
                // Variables can share a name directly. Keep each nonvariable
                // definition as a constraint, including conflicting tags.
                r.terms[i] = r.terms[j];
                if !matches!(n.op, Op::Variable(_)) {
                    let v = r.term(n).map_err(unsupported)?;
                    if v != r.terms[j] {
                        r.side.push(r.cx.eq(v, r.terms[j]).map_err(unsupported)?);
                    }
                }
            }
        }
    }
    if applications.len() >= 2 {
        r.aligned(&live).map_err(unsupported)?;
    }
    for (x, y) in analysis.fixed {
        r.side
            .push(r.cx.eq(r.terms[x], r.terms[y]).map_err(unsupported)?);
    }
    r.side.extend(roots.iter().map(|&i| r.terms[i]));
    for _ in 0..MAX_REFINEMENTS {
        if timer.expired() {
            return Err(Unknown::Deadline);
        }
        match solver
            .check_within(r.cx, &r.side, deadline)
            .map_err(unsupported)?
        {
            Status::Unsat => return Ok(None),
            Status::Unknown(why) => return Err(why),
            Status::Sat => {}
        }
        let Sample { terms, rows } = r
            .sample(solver, deadline)
            .map_err(unsupported)?
            .ok_or(Unknown::Deadline)?;
        let rows_changed = r.refine(&rows).map_err(unsupported)?;
        let calls_changed = r.functions(&applications, &terms).map_err(unsupported)?;
        if !rows_changed && !calls_changed {
            let m = Model::checked(t, &live, &terms, &rows, roots, &timer).map_err(unsupported)?;
            return if timer.expired() {
                Err(Unknown::Deadline)
            } else {
                Ok(Some(m))
            };
        }
    }
    Err(Unknown::Unsupported("datatype refinement limit".into()))
}
