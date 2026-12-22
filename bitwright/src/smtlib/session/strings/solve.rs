//! Only replayed assignments yield SAT. A bounded search that does not
//! find a witness returns unknown unless all branches were eliminated.
use super::*;
use regular::Language;
mod cases;
mod congruence;
mod fresh;
mod propagate;
mod rewrite;
mod words;

#[derive(Default)]
struct Facts {
    units: Vec<(Id, bool)>,
    fixed: Vec<Option<Value>>,
    predicates: Vec<Vec<Language>>,
    powers: HashMap<Id, Word>,
}

impl Theory {
    pub(super) fn solve(
        &mut self,
        roots: &[Id],
        work: &mut Work<'_>,
    ) -> Result<Option<Model>, Unknown> {
        let mut model: Model = self
            .variables
            .iter()
            .map(|&v| match self.terms[v].sort {
                Sort::Str => Value::Str(Word::from([])),
                Sort::Bool => Value::Bool(false),
                Sort::Int => Value::Int(0),
                Sort::Reg => unreachable!(),
            })
            .collect();
        let short = self.terms.simplify(roots.to_vec(), work)?;
        let terms = &self.terms;
        let mut facts = Facts::new(model.len());
        if !facts.collect(terms, &short, work)?
            || !facts.propagate(terms, work)?
            || !facts.seed(terms, &mut model, work)?
        {
            return Ok(None);
        }
        if terms.satisfies(roots, &model, work)? {
            return Ok(Some(model));
        }
        if !facts.consistent(terms, &short, work)? {
            return Ok(None);
        }
        let mut free = Vec::new();
        for v in terms.order(&short, work)? {
            if let Op::Var(i) = terms[v].op
                && facts.fixed[i].is_none()
            {
                free.push(i);
            }
        }
        if free.is_empty() {
            return Ok(None);
        }
        let mut problem = Problem {
            terms,
            roots,
            facts: &facts,
            model,
            work,
        };
        match words::search(&mut problem)? {
            Verdict::Witness => return Ok(Some(problem.model)),
            Verdict::Conflict => return Ok(None),
            Verdict::Open => {}
        }
        if problem.fresh(&free)? || problem.samples(&free)? {
            return Ok(Some(problem.model));
        }
        if self.terms.case_conflict(&short, work)? {
            return Ok(None);
        }
        Err(Unknown::Unsupported("incomplete string reasoning".into()))
    }
}

struct Problem<'a, 'b> {
    terms: &'a Terms,
    roots: &'a [Id],
    facts: &'a Facts,
    model: Model,
    work: &'a mut Work<'b>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Verdict {
    Witness,
    Conflict,
    Open,
}

impl Terms {
    fn satisfies(&self, roots: &[Id], model: &Model, work: &mut Work<'_>) -> Result<bool, Unknown> {
        Ok(self.evaluate(roots, model, work)?.iter().all(Value::bool))
    }
}

impl Problem<'_, '_> {
    fn check(&mut self) -> Result<bool, Unknown> {
        self.terms.satisfies(self.roots, &self.model, self.work)
    }

    fn samples(&mut self, free: &[usize]) -> Result<bool, Unknown> {
        let mut strings: Vec<Word> = vec![Word::from([])];
        let mut integers = vec![0, 1, -1, 2, 3, 4, 10];
        for v in self.terms.order(self.roots, self.work)? {
            match self.terms.known(v) {
                Some(Value::Str(s)) if s.len() <= 1024 && strings.len() < 24 => {
                    strings.push(s.clone())
                }
                Some(Value::Int(n)) if integers.len() < 24 => integers.push(*n),
                _ => {}
            }
        }
        // A short counterexample may require a repeated symbol or an
        // overlap of two different characters. Prefer symbols occurring
        // in the actual constraints. Always replay the original DAG.
        let mut alphabet = Vec::new();
        for c in strings
            .iter()
            .flat_map(|w| w.iter().copied())
            .chain([97, 98])
        {
            if !alphabet.contains(&c) {
                alphabet.push(c);
            }
            if alphabet.len() == 2 {
                break;
            }
        }
        let mut samples = vec![Word::from([])];
        for len in 1..=4 {
            for mask in 0..1 << len {
                let word = (0..len).map(|pos| alphabet[mask >> pos & 1]).collect();
                samples.push(word);
            }
        }
        samples.extend(strings);
        for word in ["0", "1", "00", "10", "XYZ"] {
            samples.push(word.bytes().map(u32::from).collect());
        }
        samples.sort_by_key(|s| s.len());
        // Try borders of increasing length before enumerating all
        // words of a given length. A single different symbol exposes
        // prefix/suffix differences and a repeated pair tests overlaps.
        let (a, b) = (alphabet[0], alphabet[1]);
        let mut strings = vec![
            Word::from([]),
            Word::from([a]),
            Word::from([b]),
            Word::from([a, a]),
            Word::from([a, b]),
            Word::from([b, a]),
            Word::from([a, a, a]),
            Word::from([a, a, b]),
            Word::from([b, a, a]),
            Word::from([a, b, a]),
            Word::from([a, b, a, b]),
            Word::from([a, a, b, a]),
        ];
        for s in samples {
            if !strings.contains(&s) {
                strings.push(s);
            }
        }
        let seed = self.model.clone();
        let mut seen = Vec::new();
        integers.retain(|n| {
            if seen.contains(n) {
                false
            } else {
                seen.push(*n);
                true
            }
        });
        let mut choices = Vec::new();
        for &i in free {
            let mut candidates = vec![seed[i].clone()];
            match &seed[i] {
                Value::Str(_) => candidates.extend(strings.iter().cloned().map(Value::Str)),
                Value::Int(_) => candidates.extend(integers.iter().copied().map(Value::Int)),
                Value::Bool(_) => candidates.push(Value::Bool(true)),
                Value::Reg(_) => unreachable!(),
            }
            let first = &candidates[0];
            let duplicates = candidates.iter().skip(1).position(|v| v == first);
            if let Some(i) = duplicates {
                candidates.remove(i + 1);
            }
            choices.push(candidates);
        }
        let limit = (176_000 / (self.terms.nodes.len() + 1)).min(2048);
        // Grow the small Cartesian product one axis at a time. Enumerate
        // only the new slice. A short overlapping pair can then be tried
        // at several integer offsets before long strings consume the cap.
        let mut widths = vec![1usize; free.len()];
        let mut count = 1usize;
        while count < limit {
            let before = count;
            for (j, domain) in choices.iter().enumerate() {
                if widths[j] == domain.len() {
                    continue;
                }
                let slice = count / widths[j];
                self.model[free[j]] = domain[widths[j]].clone();
                for mut k in 0..slice.min(limit - count) {
                    for (axis, &width) in widths.iter().enumerate() {
                        if j == axis {
                            continue;
                        }
                        self.model[free[axis]] = choices[axis][k % width].clone();
                        k /= width;
                    }
                    if self.check()? {
                        return Ok(true);
                    }
                }
                count += slice;
                if count >= limit {
                    return Ok(false);
                }
                widths[j] += 1;
            }
            if count == before {
                break;
            }
        }
        Ok(false)
    }
}

impl Facts {
    fn new(n: usize) -> Self {
        Self {
            fixed: vec![None; n],
            predicates: vec![Vec::new(); n],
            ..Self::default()
        }
    }

    fn set(&mut self, index: usize, value: &Value) -> bool {
        if let Some(old) = &self.fixed[index] {
            return old == value;
        }
        self.fixed[index] = Some(value.clone());
        true
    }

    fn collect(&mut self, t: &Terms, roots: &[Id], work: &mut Work<'_>) -> Result<bool, Unknown> {
        let mut active = HashMap::new();
        let mut stack: Vec<_> = roots.iter().map(|&v| (v, true)).collect();
        while let Some((id, positive)) = stack.pop() {
            work.spend(1)?;
            if let Some(old) = active.insert(id, positive) {
                if old != positive {
                    return Ok(false);
                }
                continue;
            }
            let node = &t[id];
            let a = &node.args;
            if node.op == Op::Not {
                stack.push((a[0], !positive));
                continue;
            }
            if matches!((&node.op, positive), (Op::And, true) | (Op::Or, false)) {
                stack.extend(a.iter().map(|&v| (v, positive)));
                continue;
            }
            if let Some(value) = t.known(id) {
                if value.bool() != positive {
                    return Ok(false);
                }
                continue;
            }
            self.units.push((id, positive));
            match &node.op {
                Op::Var(i) => {
                    if !self.set(*i, &Value::Bool(positive)) {
                        return Ok(false);
                    }
                }
                Op::Eq if positive => {
                    if let Some(value) = a.iter().find_map(|&v| t.known(v)) {
                        for &v in a.iter() {
                            if let Some(other) = t.known(v)
                                && !value.equivalent(other, work)?
                            {
                                return Ok(false);
                            }
                            if let Op::Var(i) = t[v].op
                                && !self.set(i, value)
                            {
                                return Ok(false);
                            }
                        }
                    }
                }
                Op::In
                    if let Op::Var(i) = t[a[0]].op
                        && let Some(Value::Reg(r)) = t.known(a[1]) =>
                {
                    let language = if positive {
                        if let Language::Group(g) = r
                            && g.op == Op::Star
                            && let Language::Exact(w) = &g.parts[0]
                        {
                            self.powers.insert(a[0], w.clone());
                        }
                        r.clone()
                    } else {
                        Language::group(Op::Complement, vec![r.clone()], work)?
                    };
                    self.predicates[i].push(language);
                }
                _ => {}
            }
        }
        Ok(true)
    }

    fn seed(&self, t: &Terms, model: &mut Model, work: &mut Work<'_>) -> Result<bool, Unknown> {
        for (i, predicates) in self.predicates.iter().enumerate() {
            if let Some(value) = &self.fixed[i] {
                for r in predicates {
                    if !r.accepts(value.word(), work)? {
                        return Ok(false);
                    }
                }
                model[i] = value.clone();
            } else if !predicates.is_empty() {
                let r = if predicates.len() == 1 {
                    predicates[0].clone()
                } else {
                    Language::group(Op::Inter, predicates.clone(), work)?
                };
                let Some(w) = r.witness(work)? else {
                    return Ok(false);
                };
                model[i] = Value::Str(w);
            }
        }
        for &(id, pos) in &self.units {
            if pos {
                continue;
            }
            let n = &t[id];
            if n.args.len() != 2 || !matches!(n.op, Op::Eq | Op::Contains | Op::Prefix | Op::Suffix)
            {
                continue;
            }
            let (a, b) = (n.args[0], n.args[1]);
            if t[a].sort != Sort::Str {
                continue;
            }
            if self.follows_from_powers(t, &n.op, a, b, work)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // All factors are repetitions of a common word. They commute, so
    // occurrence counts suffice to prove an equality or an inclusion.
    fn follows_from_powers(
        &self,
        t: &Terms,
        op: &Op,
        x: Id,
        y: Id,
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        let mut counts = HashMap::<Id, i32>::new();
        let mut unit: Option<&Word> = None;
        let mut todo = vec![(x, 1), (y, -1)];
        let mut visits = 0;
        while let Some((v, d)) = todo.pop() {
            visits += 1;
            if visits > 100_000 {
                return Ok(false);
            }
            work.spend(1)?;
            if t[v].op == Op::Concat {
                todo.extend(t[v].args.iter().map(|&i| (i, d)));
            } else {
                let Some(w) = self.powers.get(&v) else {
                    return Ok(false);
                };
                if let Some(u) = unit {
                    work.spend(w.len())?;
                    if w != u {
                        return Ok(false);
                    }
                } else {
                    unit = Some(w);
                }
                *counts.entry(v).or_default() += d;
            }
        }
        Ok(counts.values().all(|&d| match op {
            Op::Eq => d == 0,
            Op::Contains => d >= 0,
            _ => d <= 0,
        }))
    }
}
