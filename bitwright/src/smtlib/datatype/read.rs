//! Typecheck the monomorphic fragment before building any solver constraints.

use super::*;

fn list<'a>(sx: &'a Sx<'_>, i: u32) -> Result<&'a [u32], Error> {
    sx.list(i).ok_or_else(|| sx.err(i, "expected a list"))
}

fn name<'s>(sx: &Sx<'s>, i: u32) -> Result<&'s str, Error> {
    let n = sx.name(i)?;
    if n.starts_with([':', '@', '.'])
        || matches!(
            n,
            "!" | "_" | "as" | "let" | "match" | "par" | "forall" | "exists"
        )
    {
        return Err(sx.err(i, "invalid datatype identifier"));
    }
    Ok(n)
}

fn binding_name<'s>(sx: &Sx<'s>, i: u32) -> Result<&'s str, Error> {
    let n = name(sx, i)?;
    if matches!(
        n,
        "true" | "false" | "and" | "or" | "xor" | "not" | "=>" | "ite" | "=" | "distinct"
    ) {
        return Err(sx.err(i, "cannot shadow a theory symbol"));
    }
    Ok(n)
}

impl Theory {
    fn sort(&self, sx: &Sx<'_>, i: u32) -> Result<Sort, Error> {
        self.types
            .get(sx.name(i)?)
            .copied()
            .ok_or_else(|| sx.err(i, "unknown datatype sort"))
    }

    fn register(&mut self, sx: &Sx<'_>, i: u32, sort: Sort) -> Result<String, Error> {
        let n = name(sx, i)?;
        if self.types.contains_key(n) {
            return Err(sx.err(i, "duplicate sort"));
        }
        self.types.insert(n.into(), sort);
        self.journal.push((true, n.into()));
        Ok(n.into())
    }

    fn bind(&mut self, sx: &Sx<'_>, i: u32, b: Binding) -> Result<(), Error> {
        let n = binding_name(sx, i)?;
        if self.symbols.contains_key(n) {
            return Err(sx.err(i, "duplicate symbol"));
        }
        self.symbols.insert(n.into(), b);
        self.journal.push((false, n.into()));
        Ok(())
    }

    fn group(&mut self, sx: &Sx<'_>, id: u32, pairs: &[(u32, u32)]) -> Result<(), Error> {
        let start = self.sorts.len();
        if pairs.is_empty() || start + pairs.len() > MAX_SORTS {
            return Err(sx.err(id, "empty or oversized datatype group"));
        }
        // All the sorts in a group are in scope in all its constructors.
        for &(i, _) in pairs {
            let name = self.register(sx, i, self.sorts.len())?;
            self.sorts.push(Data {
                name,
                constructors: 0..0,
                fields: 0,
                inhabitant: None,
                growth: None,
                count: None,
            });
        }
        for (sort, &(_, body)) in (start..).zip(pairs) {
            let first = self.constructors.len();
            for &i in list(sx, body)? {
                let Some((&c, fields)) = list(sx, i)?.split_first() else {
                    return Err(sx.err(i, "empty constructor"));
                };
                let cid = self.constructors.len();
                self.bind(sx, c, Binding::Constructor(cid))?;
                let mut args = Vec::new();
                for (k, &j) in fields.iter().enumerate() {
                    let &[s, ty] = list(sx, j)? else {
                        return Err(sx.err(j, "expected selector and sort"));
                    };
                    self.bind(sx, s, Binding::Selector(cid, k))?;
                    args.push(self.sort(sx, ty)?);
                }
                let offset = self.sorts[sort].fields;
                self.sorts[sort].fields += args.len();
                self.constructors.push(Constructor {
                    sort,
                    name: sx.name(c)?.into(),
                    offset,
                    fields: args,
                });
            }
            self.sorts[sort].constructors = first..self.constructors.len();
        }
        self.classify(start);
        if self.sorts[start..].iter().any(|d| d.inhabitant.is_none()) {
            return Err(sx.err(id, "datatype group has no finite inhabitant for a sort"));
        }
        Ok(())
    }

    fn classify(&mut self, start: usize) {
        // Existence requires just one terminating constructor. Finiteness
        // requires all its alternatives to have finite arguments.
        for _ in start..self.sorts.len() {
            let mut changed = false;
            for ty in start..self.sorts.len() {
                let d = &self.sorts[ty];
                if d.inhabitant.is_none()
                    && let Some(cid) = d.constructors.clone().find(|&c| {
                        self.constructors[c].fields.iter().all(|&s| {
                            s == BOOL
                                || self.sorts[s].uninterpreted()
                                || self.sorts[s].inhabitant.is_some()
                        })
                    })
                {
                    self.sorts[ty].inhabitant = Some(cid);
                    changed = true;
                }
                let d = &self.sorts[ty];
                if d.count.is_none()
                    && let Some(count) = d.constructors.clone().try_fold(0u64, |sum, c| {
                        let n = self.constructors[c].fields.iter().try_fold(1u64, |p, &s| {
                            Some(p.saturating_mul(self.sorts[s].count?).min(MANY))
                        })?;
                        Some((sum + n).min(MANY))
                    })
                {
                    self.sorts[ty].count = Some(count);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // Find this once per sort instead of scanning all constructors
        // for every additional level of each anonymous witness.
        for ty in start..self.sorts.len() {
            if self.sorts[ty].count.is_none() {
                self.sorts[ty].growth = self.sorts[ty].constructors.clone().find_map(|c| {
                    let k = self.constructors[c]
                        .fields
                        .iter()
                        .position(|&s| self.sorts[s].count.is_none())?;
                    Some((c, k))
                });
            }
        }
    }

    pub(super) fn declare(
        &mut self,
        sx: &Sx<'_>,
        id: u32,
        op: &str,
        args: &[u32],
    ) -> Result<(), Error> {
        match (op, args) {
            ("declare-sort", [name, arity]) if self.uf => {
                if sx.numeral(*arity)? != 0 || self.sorts.len() >= MAX_SORTS {
                    return Err(sx.err(id, "expected a nullary sort within the sort limit"));
                }
                let name = self.register(sx, *name, self.sorts.len())?;
                // Only finitely many distinct values can be observed in
                // ground terms and their fields. MANY exceeds that bound.
                self.sorts.push(Data {
                    name,
                    constructors: 0..0,
                    fields: 0,
                    inhabitant: None,
                    growth: None,
                    count: Some(MANY),
                });
            }
            ("declare-datatype", [name, body]) => self.group(sx, id, &[(*name, *body)])?,
            ("declare-datatypes", [names, bodies]) => {
                let names = list(sx, *names)?;
                let bodies = list(sx, *bodies)?;
                if names.len() != bodies.len() {
                    return Err(sx.err(id, "datatype group length mismatch"));
                }
                let mut pairs = Vec::new();
                for (&n, &body) in names.iter().zip(bodies) {
                    let &[name, arity] = list(sx, n)? else {
                        return Err(sx.err(n, "expected sort and arity"));
                    };
                    if sx.numeral(arity)? != 0 {
                        return Err(sx.err(arity, "parametric datatypes are unsupported"));
                    }
                    pairs.push((name, body));
                }
                self.group(sx, id, &pairs)?;
            }
            ("define-sort", [name, params, ty]) if list(sx, *params)?.is_empty() => {
                self.register(sx, *name, self.sort(sx, *ty)?)?;
            }
            ("declare-fun", [name, params, ty]) if self.uf && !list(sx, *params)?.is_empty() => {
                let params = list(sx, *params)?
                    .iter()
                    .map(|&i| self.sort(sx, i))
                    .collect::<Result<Vec<_>, _>>()?;
                let result = self.sort(sx, *ty)?;
                self.bind(sx, *name, Binding::Function(self.functions.len()))?;
                self.functions.push(Function {
                    name: sx.name(*name)?.into(),
                    params,
                    result,
                });
            }
            ("declare-const", [name, ty]) | ("declare-fun", [name, _, ty]) => {
                if op == "declare-fun" && !list(sx, args[1])?.is_empty() {
                    return Err(sx.err(id, "nonconstant functions are unsupported in QF_DT"));
                }
                let ty = self.sort(sx, *ty)?;
                let v = self.node(ty, Op::Variable(self.variables.len()), vec![])?;
                self.bind(sx, *name, Binding::Value(v))?;
                self.variables.push((sx.name(*name)?.into(), ty));
            }
            ("define-fun", [f, params, ty, body]) => {
                let ty = self.sort(sx, *ty)?;
                let first = self.nodes.len();
                let mut locals = Scope::default();
                let mut names = HashSet::new();
                for &j in list(sx, *params)? {
                    let &[key, sort] = list(sx, j)? else {
                        return Err(sx.err(j, "expected parameter and sort"));
                    };
                    let key = binding_name(sx, key)?;
                    if !names.insert(key) {
                        return Err(sx.err(j, "duplicate parameter"));
                    }
                    let sort = self.sort(sx, sort)?;
                    let v = self.node(sort, Op::Parameter(self.nodes.len()), vec![])?;
                    locals.push(key, Some(v));
                }
                let arity = locals.len();
                let timer = Timer::default();
                let mut reader = Reader::new(self, sx, &timer);
                reader.locals = locals;
                let v = reader.term(*body)?;
                if self.nodes[v].sort != ty {
                    return Err(sx.err(*body, "definition sort mismatch"));
                }
                let binding = if arity == 0 {
                    Binding::Value(v)
                } else {
                    Binding::Definition {
                        first,
                        arity,
                        end: self.nodes.len(),
                        body: v,
                    }
                };
                self.bind(sx, *f, binding)?;
            }
            _ => return Err(sx.err(id, "unsupported or malformed datatype command")),
        }
        Ok(())
    }

    pub(super) fn read(&mut self, sx: &Sx<'_>, id: u32) -> Result<Id, Error> {
        Reader::new(self, sx, &Timer::default()).term(id)
    }

    pub(super) fn read_terms(
        &mut self,
        sx: &Sx<'_>,
        terms: &[u32],
        timer: &Timer<'_>,
        assumptions: bool,
        roots: &mut Vec<Id>,
    ) -> Result<(), Error> {
        let mut reader = Reader::new(self, sx, timer);
        reader.model_values = !assumptions;
        for &arg in terms {
            let at = reader.term(arg)?;
            if assumptions && reader.t.nodes[at].sort != BOOL {
                return Err(sx.err(arg, "an assumption must be Boolean"));
            }
            roots.push(at);
        }
        Ok(())
    }
}

/// A step still to do in reading a term.
enum Task<'s> {
    Read(u32),
    /// Names an annotated term, and what holds outside it: where a closed term begins, and
    /// whether values of the model can be written.
    Annotated(u32, Option<usize>, bool),
    Typed(u32, Sort),
    Let(Box<Group<'s>>),
    /// Drops the bindings after the first so many.
    Leave(usize),
    /// The alternatives of a `match` whose scrutinee is read.
    Match(u32),
    Cases(Box<Cases>),
    Apply(u32, u32, usize),
}

/// A `let` whose bindings are being read, each in the outer scope.
struct Group<'s> {
    bindings: u32,
    body: u32,
    names: Vec<&'s str>,
    seen: HashSet<&'s str>,
}

/// A `match` whose alternatives are being read: the test of each so far.
struct Cases {
    at: u32,
    scrutinee: Id,
    outer: usize,
    covered: HashSet<usize>,
    default: bool,
    tests: Vec<Id>,
}

struct Reader<'a, 's> {
    t: &'a mut Theory,
    sx: &'a Sx<'s>,
    timer: &'a Timer<'a>,
    // First formal ID and actual DAG arguments identify the same pure call.
    // A reader is local to one command, so no entry can survive scope rollback.
    calls: HashMap<(Id, Vec<Id>), Id>,
    model_values: bool,
    locals: Scope<'s, Id>,
}

impl<'a, 's> Reader<'a, 's> {
    fn new(t: &'a mut Theory, sx: &'a Sx<'s>, timer: &'a Timer<'a>) -> Self {
        Self {
            t,
            sx,
            timer,
            calls: HashMap::new(),
            model_values: false,
            locals: Scope::default(),
        }
    }

    /// Reads a term on a list of tasks and one of values, so it can nest as deeply as the limit
    /// on nodes allows.
    fn term(&mut self, i: u32) -> Result<Id, Error> {
        let sx = self.sx;
        let mut todo = vec![Task::Read(i)];
        let mut vals: Vec<Id> = vec![];
        while let Some(task) = todo.pop() {
            match task {
                Task::Read(i) => {
                    self.timer.tick()?;
                    if let Some(v) = self.start(i, &mut todo)? {
                        vals.push(v);
                    }
                }
                Task::Annotated(i, closed, model_values) => {
                    (self.locals.closed, self.model_values) = (closed, model_values);
                    self.annotated(i, *vals.last().expect("annotated term"))?;
                }
                Task::Typed(i, sort) => {
                    self.typed(i, *vals.last().expect("ascribed term"), sort)?;
                }
                Task::Let(mut group) => {
                    let bindings = list(sx, group.bindings)?;
                    if let Some(&j) = bindings.get(group.names.len()) {
                        let &[n, v] = list(sx, j)? else {
                            return Err(sx.err(j, "expected let binding"));
                        };
                        let key = binding_name(sx, n)?;
                        if !group.seen.insert(key) {
                            return Err(sx.err(j, "duplicate binding"));
                        }
                        group.names.push(key);
                        todo.extend([Task::Let(group), Task::Read(v)]);
                        continue;
                    }
                    if bindings.is_empty() {
                        return Err(sx.err(group.bindings, "empty let"));
                    }
                    // The last body of a chain leaves all its scopes at once.
                    if !matches!(todo.last(), Some(Task::Leave(_))) {
                        todo.push(Task::Leave(self.locals.len()));
                    }
                    let first = vals.len() - group.names.len();
                    for (key, v) in group.names.into_iter().zip(vals.drain(first..)) {
                        self.locals.push(key, Some(v));
                    }
                    todo.push(Task::Read(group.body));
                }
                Task::Leave(n) => self.locals.truncate(n),
                Task::Match(i) => {
                    let v = vals.pop().expect("scrutinee");
                    let ty = self.t.nodes[v].sort;
                    if ty == BOOL || self.t.sorts[ty].uninterpreted() {
                        return Err(sx.err(i, "expected datatype scrutinee"));
                    }
                    todo.push(Task::Cases(Box::new(Cases {
                        at: i,
                        scrutinee: v,
                        outer: self.locals.len(),
                        covered: HashSet::new(),
                        default: false,
                        tests: vec![],
                    })));
                }
                Task::Cases(mut cases) => {
                    self.locals.truncate(cases.outer);
                    if let Some(&case) = list(sx, cases.at)?.get(cases.tests.len()) {
                        let body = self.case(&mut cases, case)?;
                        todo.extend([Task::Cases(cases), Task::Read(body)]);
                    } else {
                        let first = vals.len() - cases.tests.len();
                        let v = self.choose(&cases, &vals[first..])?;
                        vals.truncate(first);
                        vals.push(v);
                    }
                }
                Task::Apply(i, head, n) => {
                    let args = vals.split_off(vals.len() - n);
                    vals.push(self.apply(i, head, args)?);
                }
            }
        }
        Ok(vals[0])
    }

    /// Starts reading a term: its value if that needs no other term, or the tasks that give it.
    fn start(&mut self, i: u32, todo: &mut Vec<Task<'s>>) -> Result<Option<Id>, Error> {
        let sx = self.sx;
        let Some(form) = sx.list(i) else {
            let n = sx.name(i)?;
            if self.locals.hides(n) {
                return Err(sx.err(i, "a named term must be closed"));
            }
            if let Some(v) = self.locals.get(n) {
                return Ok(Some(v));
            }
            if n == "true" || n == "false" {
                let v = self.t.node(BOOL, Op::Constant(n == "true"), vec![])?;
                return Ok(Some(v));
            }
            return self.apply(i, i, vec![]).map(Some);
        };
        let Some((&head, args)) = form.split_first() else {
            return Err(sx.err(i, "empty datatype term"));
        };
        match (sx.sym(head), args) {
            (Some("!"), [body, attrs @ ..]) if !attrs.is_empty() => {
                todo.push(Task::Annotated(i, self.locals.closed, self.model_values));
                todo.push(Task::Read(*body));
                if attrs.iter().any(|&a| sx.sym(a) == Some(":named")) {
                    self.locals.closed = Some(self.locals.len());
                    // An abstract value belongs only to the current model.
                    self.model_values = false;
                }
            }
            (Some("as"), [f, ty]) if sx.sym(*f).is_some() => {
                let sort = self.t.sort(sx, *ty)?;
                if self.model_values
                    && self.t.sorts[sort].uninterpreted()
                    && let Some(Last::Sat(m)) = &self.t.last
                    && let Some(v) = m.named_atom(sort, sx.name(*f)?)
                {
                    return self.t.node(sort, Op::ModelValue(v), vec![]).map(Some);
                }
                todo.extend([Task::Typed(i, sort), Task::Read(*f)]);
            }
            (Some("let"), &[bindings, body]) => todo.push(Task::Let(Box::new(Group {
                bindings,
                body,
                names: vec![],
                seen: HashSet::new(),
            }))),
            (Some("match"), &[scrutinee, cases]) => {
                todo.extend([Task::Match(cases), Task::Read(scrutinee)]);
            }
            (_, []) => return Err(sx.err(i, "expected function arguments")),
            _ => {
                todo.push(Task::Apply(i, head, args.len()));
                todo.extend(args.iter().rev().map(|&j| Task::Read(j)));
            }
        }
        Ok(None)
    }

    /// Names the value of the term annotated at `i`.
    fn annotated(&mut self, i: u32, v: Id) -> Result<(), Error> {
        let sx = self.sx;
        let attrs = sx.list(i).and_then(|k| k.get(2..)).unwrap_or_default();
        let mut next = 0;
        let mut named = false;
        while next < attrs.len() {
            let key = attrs[next];
            if !sx.name(key)?.starts_with(':') {
                return Err(sx.err(key, "expected annotation keyword"));
            }
            next += 1;
            if sx.sym(key) == Some(":named") {
                if named {
                    return Err(sx.err(key, "expected one name for a closed term"));
                }
                let n = *attrs
                    .get(next)
                    .ok_or_else(|| sx.err(key, "expected a name"))?;
                self.t.bind(sx, n, Binding::Value(v))?;
                named = true;
                next += 1;
            } else if attrs
                .get(next)
                .is_some_and(|&n| !sx.sym(n).is_some_and(|k| k.starts_with(':')))
            {
                next += 1;
            }
        }
        Ok(())
    }

    fn typed(&self, i: u32, v: Id, ty: Sort) -> Result<Id, Error> {
        if self.t.nodes[v].sort == ty {
            Ok(v)
        } else {
            Err(self.sx.err(i, "datatype term sort mismatch"))
        }
    }

    fn construct(&self, i: u32) -> Result<usize, Error> {
        match self.t.symbols.get(self.sx.name(i)?) {
            Some(Binding::Constructor(c)) => Ok(*c),
            _ => Err(self.sx.err(i, "expected a constructor")),
        }
    }

    fn apply(&mut self, i: u32, head: u32, args: Vec<Id>) -> Result<Id, Error> {
        let sx = self.sx;
        if let Some(ids) = sx.list(head) {
            return match ids {
                [mark, op, c]
                    if sx.sym(*mark) == Some("_")
                        && sx.sym(*op) == Some("is")
                        && args.len() == 1 =>
                {
                    let cid = self.construct(*c)?;
                    self.typed(i, args[0], self.t.constructors[cid].sort)?;
                    self.t.node(BOOL, Op::Test(cid), args)
                }
                [as_, f, ty] if sx.sym(*as_) == Some("as") && sx.sym(*f).is_some() => {
                    let v = self.apply(i, *f, args)?;
                    self.typed(i, v, self.t.sort(sx, *ty)?)
                }
                _ => Err(sx.err(head, "unknown indexed datatype operator")),
            };
        }
        let name = sx.name(head)?;
        if self.locals.get(name).is_some() {
            return Err(sx.err(head, "a bound variable cannot be applied"));
        }
        let (sort, op) = match self.t.symbols.get(name).copied() {
            Some(Binding::Function(f)) => {
                let signature = &self.t.functions[f];
                if args.len() != signature.params.len() {
                    return Err(sx.err(i, "wrong number of function arguments"));
                }
                for (&v, &s) in args.iter().zip(&signature.params) {
                    self.typed(i, v, s)?;
                }
                (signature.result, Op::Apply(f))
            }
            Some(Binding::Definition {
                first,
                arity,
                end,
                body,
            }) => {
                if args.len() != arity {
                    return Err(sx.err(i, "wrong number of definition arguments"));
                }
                for (j, &v) in args.iter().enumerate() {
                    self.typed(i, v, self.t.nodes[first + j].sort)?;
                }
                // Formal nodes have fresh identities. A node referring to a
                // formal therefore lies in this contiguous range. Substitute
                // by DAG ID, without capturing call-site variable names.
                let mapped = |j: Id, values: &[Id]| if j < first { j } else { values[j - first] };
                if end == first + arity {
                    return Ok(mapped(body, &args));
                }
                let key = (first, args);
                if let Some(&v) = self.calls.get(&key) {
                    return Ok(v);
                }
                let mut values = Vec::with_capacity(end - first);
                values.extend_from_slice(&key.1);
                for j in first + arity..end {
                    let n = &self.t.nodes[j];
                    self.timer.tick()?;
                    let mut children = Vec::with_capacity(n.args.len());
                    for &k in &n.args {
                        self.timer.tick()?;
                        children.push(mapped(k, &values));
                    }
                    let v = self.t.node(n.sort, n.op, children)?;
                    values.push(v);
                }
                let v = mapped(body, &values);
                if self.calls.len() < 256 && arity <= 16 {
                    self.calls.insert(key, v);
                }
                return Ok(v);
            }
            Some(Binding::Value(v)) if args.is_empty() => return Ok(v),
            Some(Binding::Constructor(cid)) => {
                let c = &self.t.constructors[cid];
                if args.len() != c.fields.len() {
                    return Err(sx.err(i, "wrong number of constructor fields"));
                }
                for (&v, &s) in args.iter().zip(&c.fields) {
                    self.typed(i, v, s)?;
                }
                (c.sort, Op::Construct(cid))
            }
            Some(Binding::Selector(cid, k)) if args.len() == 1 => {
                let c = &self.t.constructors[cid];
                self.typed(i, args[0], c.sort)?;
                (c.fields[k], Op::Select(cid, k))
            }
            _ => match (name, args.as_slice()) {
                ("ite", [a, b, c]) => {
                    self.typed(i, *a, BOOL)?;
                    let ty = self.t.nodes[*b].sort;
                    self.typed(i, *c, ty)?;
                    (ty, Op::Ite)
                }
                ("=" | "distinct", [a, rest @ ..]) if !rest.is_empty() => {
                    for &b in rest {
                        self.typed(i, b, self.t.nodes[*a].sort)?;
                    }
                    (BOOL, if name == "=" { Op::Equal } else { Op::Distinct })
                }
                _ => {
                    let op = match name {
                        "not" if args.len() == 1 => Op::Not,
                        "and" if args.len() >= 2 => Op::And,
                        "or" if args.len() >= 2 => Op::Or,
                        "xor" if args.len() >= 2 => Op::Xor,
                        "=>" if args.len() >= 2 => Op::Implies,
                        _ => return Err(sx.err(head, "unknown datatype symbol or wrong arity")),
                    };
                    for &v in &args {
                        self.typed(i, v, BOOL)?;
                    }
                    (BOOL, op)
                }
            },
        };
        self.t.node(sort, op, args)
    }

    /// Binds the pattern of one alternative and gives its body. Even an unreachable one is
    /// validated.
    fn case(&mut self, cases: &mut Cases, case: u32) -> Result<u32, Error> {
        let sx = self.sx;
        let v = cases.scrutinee;
        let &[pat, body] = list(sx, case)? else {
            return Err(sx.err(case, "expected match pattern and body"));
        };
        let cid = if let Some(form) = sx.list(pat) {
            let Some((&tag, fields)) = form.split_first() else {
                return Err(sx.err(pat, "empty pattern"));
            };
            let c = self.construct(tag)?;
            if fields.is_empty() || self.t.constructors[c].fields.len() != fields.len() {
                return Err(sx.err(pat, "wrong pattern arity"));
            }
            let mut names = HashSet::new();
            for (k, &p) in fields.iter().enumerate() {
                if sx.sym(p) == Some("_") {
                    continue;
                }
                let n = binding_name(sx, p)?;
                if !names.insert(n) {
                    return Err(sx.err(p, "duplicate pattern variable"));
                }
                let field = self.t.constructors[c].fields[k];
                let sel = self.t.node(field, Op::Select(c, k), vec![v])?;
                self.locals.push(n, Some(sel));
            }
            Some(c)
        } else if let Some(Binding::Constructor(c)) = self.t.symbols.get(sx.name(pat)?) {
            if !self.t.constructors[*c].fields.is_empty() {
                return Err(sx.err(pat, "expected constructor fields"));
            }
            Some(*c)
        } else {
            if sx.sym(pat) != Some("_") {
                self.locals.push(binding_name(sx, pat)?, Some(v));
            }
            cases.default = true;
            None
        };
        cases.tests.push(if let Some(c) = cid {
            if self.t.constructors[c].sort != self.t.nodes[v].sort {
                return Err(sx.err(pat, "wrong pattern sort"));
            }
            cases.covered.insert(c);
            self.t.node(BOOL, Op::Test(c), vec![v])?
        } else {
            self.t.node(BOOL, Op::Constant(true), vec![])?
        });
        Ok(body)
    }

    /// The value of a `match` from those of its bodies: the first matching alternative wins, and
    /// the last body is the default once the cases are known to be exhaustive.
    fn choose(&mut self, cases: &Cases, bodies: &[Id]) -> Result<Id, Error> {
        let (sx, i) = (self.sx, cases.at);
        let ty = self.t.nodes[cases.scrutinee].sort;
        if !cases.default && cases.covered.len() != self.t.sorts[ty].constructors.len() {
            return Err(sx.err(i, "non-exhaustive match"));
        }
        let (&last, bodies) = bodies
            .split_last()
            .ok_or_else(|| sx.err(i, "empty match"))?;
        let mut result = last;
        let sort = self.t.nodes[result].sort;
        for (&test, &body) in cases.tests.iter().zip(bodies).rev() {
            self.typed(i, body, sort)?;
            result = self.t.node(sort, Op::Ite, vec![test, body, result])?;
        }
        Ok(result)
    }
}
