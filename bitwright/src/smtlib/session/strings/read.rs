//! Type-check without recursion. Each let evaluates every right-hand side
//! in the outer scope before binding any of the names.
use super::*;

pub(super) fn sort(sx: &Sx<'_>, id: u32) -> Result<Sort, Error> {
    match sx.sym(id) {
        Some("Bool") => Ok(Sort::Bool),
        Some("Int") => Ok(Sort::Int),
        Some("String") => Ok(Sort::Str),
        Some("RegLan") => Ok(Sort::Reg),
        _ => Err(sx.err(
            id,
            "expected a string, integer, Boolean or regular-language sort",
        )),
    }
}

enum Task<'a> {
    Read(u32),
    Finish(u32, usize),
    Scope(Vec<&'a str>, u32),
    Leave(Vec<(&'a str, Option<(Id, usize)>)>),
    Name(u32, usize),
}

impl Theory {
    pub(super) fn expect(&self, sx: &Sx<'_>, id: u32, term: Id, kind: Sort) -> Result<(), Error> {
        if self.terms[term].sort == kind {
            return Ok(());
        }
        Err(sx.err(id, &format!("expected {}", kind.name())))
    }

    pub(super) fn read(&mut self, sx: &Sx<'_>, root: u32) -> Result<Id, Error> {
        let mut todo = vec![Task::Read(root)];
        let mut vals = Vec::new();
        let mut scope = HashMap::new();
        let mut depth = 0;
        let mut closed = 0;
        while let Some(task) = todo.pop() {
            match task {
                Task::Read(id) => match sx.tok(id) {
                    Tok::Sym(name) => {
                        if let Some(&(v, at)) = scope.get(name) {
                            if at <= closed {
                                return Err(sx.err(id, "a named term must be closed"));
                            }
                            vals.push(v);
                            continue;
                        }
                        if let Some(&v) = self.names.get(name) {
                            vals.push(v);
                            continue;
                        }
                        let v = match name {
                            "true" | "false" => Value::Bool(name == "true"),
                            "re.none" => Value::Reg(regular::Language::Empty),
                            "re.all" => Value::Reg(regular::Language::Any),
                            "re.allchar" => Value::Reg(regular::Language::Range(0, 0x2ffff)),
                            _ => return Err(sx.err(id, "unbound string-logic symbol")),
                        };
                        vals.push(self.terms.constant(v));
                    }
                    Tok::Lit(t) => {
                        let v = if t.starts_with('"') {
                            Value::Str(value::literal(t).ok_or_else(||sx.err(id,"expected printable SMT-LIB string characters or Unicode escapes"))?)
                        } else if t.bytes().all(|b| b.is_ascii_digit()) {
                            Value::Int(t.parse().map_err(|_| {
                                sx.err(id, "integer literal exceeds the supported range")
                            })?)
                        } else {
                            return Err(sx.err(id, "expected a string or integer literal"));
                        };
                        vals.push(self.terms.constant(v));
                    }
                    Tok::List(..) => {
                        let Some((&head, args)) = sx.list(id).unwrap().split_first() else {
                            return Err(sx.err(id, "empty application"));
                        };
                        match (sx.sym(head), args) {
                            (Some("!"), [body, attrs @ ..]) => {
                                let (pairs, extra) = attrs.as_chunks::<2>();
                                if pairs.is_empty()
                                    || !extra.is_empty()
                                    || pairs.iter().any(|p| {
                                        sx.sym(p[0]) != Some(":named") || sx.sym(p[1]).is_none()
                                    })
                                {
                                    return Err(sx.err(id, "expected a named assertion"));
                                }
                                for pair in pairs.iter().rev() {
                                    todo.push(Task::Name(pair[1], closed));
                                }
                                closed = depth;
                                todo.push(Task::Read(*body));
                            }
                            (Some("let"), [defs, body]) => {
                                let fail = || {
                                    sx.err(
                                        *defs,
                                        "expected nonempty let bindings with distinct names",
                                    )
                                };
                                let entries = sx.list(*defs).ok_or_else(fail)?;
                                if entries.is_empty() {
                                    return Err(fail());
                                }
                                let mut seen = HashSet::new();
                                let mut names = Vec::with_capacity(entries.len());
                                let mut values = Vec::with_capacity(entries.len());
                                for &pair in entries {
                                    let Some(&[name, value]) = sx.list(pair) else {
                                        return Err(fail());
                                    };
                                    let name = sx.name(name)?;
                                    if !seen.insert(name) {
                                        return Err(fail());
                                    }
                                    names.push(name);
                                    values.push(value);
                                }
                                todo.push(Task::Scope(names, *body));
                                todo.extend(values.into_iter().rev().map(Task::Read));
                            }
                            (Some("_"), [c, hex]) if sx.sym(*c) == Some("char") => {
                                let ch = sx
                                    .text(*hex)
                                    .strip_prefix("#x")
                                    .filter(|h| {
                                        h.len() <= 5 && h.bytes().all(|b| b.is_ascii_hexdigit())
                                    })
                                    .and_then(|s| u32::from_str_radix(s, 16).ok())
                                    .filter(|&n| n <= 0x2ffff)
                                    .ok_or_else(|| sx.err(*hex, "invalid character code"))?;
                                vals.push(self.terms.constant(Value::Str(Word::from([ch]))));
                            }
                            (Some(op @ ("str.++" | "and" | "or" | "+" | "*")), [_, _, ..]) => {
                                let flat = sx.operands(op, args, 2)?;
                                todo.push(Task::Finish(head, flat.len()));
                                todo.extend(flat.iter().rev().copied().map(Task::Read));
                            }
                            _ => {
                                todo.push(Task::Finish(head, args.len()));
                                todo.extend(args.iter().rev().copied().map(Task::Read));
                            }
                        }
                    }
                },
                Task::Finish(head, n) => {
                    let args = vals.split_off(vals.len() - n);
                    let term = self.application(sx, head, args)?;
                    vals.push(term);
                }
                Task::Name(name, outer) => {
                    self.bind(sx, name, *vals.last().expect("annotation body"), false)?;
                    closed = outer;
                }
                Task::Scope(names, body) => {
                    depth += 1;
                    let values = vals.split_off(vals.len() - names.len());
                    let old = names
                        .into_iter()
                        .zip(values)
                        .map(|(name, v)| (name, scope.insert(name, (v, depth))))
                        .collect();
                    todo.push(Task::Leave(old));
                    todo.push(Task::Read(body));
                }
                Task::Leave(old) => {
                    depth -= 1;
                    for (name, v) in old {
                        if let Some(v) = v {
                            scope.insert(name, v);
                        } else {
                            scope.remove(name);
                        }
                    }
                }
            }
        }
        Ok(vals[0])
    }

    fn application(&mut self, sx: &Sx<'_>, head: u32, args: Vec<Id>) -> Result<Id, Error> {
        use Op::*;
        use Sort::*;
        let kinds: Vec<_> = args.iter().map(|&id| self.terms[id].sort).collect();
        if let Some(spec) = sx.list(head) {
            let (lo, hi) = match (spec, kinds.as_slice()) {
                ([tag, op, n], [Reg])
                    if sx.sym(*tag) == Some("_") && sx.sym(*op) == Some("re.^") =>
                {
                    let n = sx.numeral(*n)?;
                    (n, n)
                }
                ([tag, op, lo, hi], [Reg])
                    if sx.sym(*tag) == Some("_") && sx.sym(*op) == Some("re.loop") =>
                {
                    (sx.numeral(*lo)?, sx.numeral(*hi)?)
                }
                _ => {
                    return Err(sx.err(
                        head,
                        "expected indexed re.^ or re.loop on one regular expression",
                    ));
                }
            };
            return Ok(self.terms.make(Loop(lo, hi), args, Reg));
        }
        let equal = |k| kinds.len() >= 2 && kinds.iter().all(|&s| s == k);
        let (op, sort) = match (sx.name(head)?, kinds.as_slice()) {
            ("ite", [Bool, a, b]) if a == b => (Ite, *a),
            ("=", [k, ..]) if equal(*k) => (Eq, Bool),
            ("distinct", [k, ..]) if equal(*k) => (Distinct, Bool),
            ("not", [Bool]) => (Not, Bool),
            ("and", _) if equal(Bool) => (And, Bool),
            ("or", _) if equal(Bool) => (Or, Bool),
            ("xor", _) if equal(Bool) => (Xor, Bool),
            ("=>", _) if equal(Bool) => (Implies, Bool),
            ("+", _) if equal(Int) => (Plus, Int),
            ("-", [Int, ..]) if kinds.len() == 1 || equal(Int) => (Minus, Int),
            ("*", _) if equal(Int) => (Times, Int),
            ("<=", _) if equal(Int) => (Le, Bool),
            ("<", _) if equal(Int) => (Lt, Bool),
            (">=", _) if equal(Int) => (Ge, Bool),
            (">", _) if equal(Int) => (Gt, Bool),
            ("str.++", _) if equal(Str) => (Concat, Str),
            ("str.len", [Str]) => (Len, Int),
            ("str.at", [Str, Int]) => (At, Str),
            ("str.substr", [Str, Int, Int]) => (Substr, Str),
            ("str.contains", [Str, Str]) => (Contains, Bool),
            ("str.prefixof", [Str, Str]) => (Prefix, Bool),
            ("str.suffixof", [Str, Str]) => (Suffix, Bool),
            ("str.indexof", [Str, Str, Int]) => (Index, Int),
            ("str.replace", [Str, Str, Str]) => (Replace, Str),
            ("str.replace_all", [Str, Str, Str]) => (ReplaceAll, Str),
            ("str.replace_re", [Str, Reg, Str]) => (ReplaceRe, Str),
            ("str.replace_re_all", [Str, Reg, Str]) => (ReplaceReAll, Str),
            ("str.<", _) if equal(Str) => (Before, Bool),
            ("str.<=", _) if equal(Str) => (BeforeEq, Bool),
            ("str.is_digit", [Str]) => (Digit, Bool),
            ("str.to_code", [Str]) => (ToCode, Int),
            ("str.from_code", [Int]) => (FromCode, Str),
            ("str.to_int", [Str]) => (ToInt, Int),
            ("str.from_int", [Int]) => (FromInt, Str),
            ("str.in_re", [Str, Reg]) => (In, Bool),
            ("str.to_re", [Str]) => (ToRe, Reg),
            ("re.range", [Str, Str]) => (Range, Reg),
            ("re.++", _) if equal(Reg) => (Sequence, Reg),
            ("re.union", _) if equal(Reg) => (Union, Reg),
            ("re.inter", _) if equal(Reg) => (Inter, Reg),
            ("re.*", [Reg]) => (Star, Reg),
            ("re.+", [Reg]) => (OneOrMore, Reg),
            ("re.opt", [Reg]) => (Optional, Reg),
            ("re.comp", [Reg]) => (Complement, Reg),
            ("re.diff", [Reg, Reg]) => (Diff, Reg),
            _ => {
                return Err(sx.err(
                    head,
                    "unknown operator, incorrect arity or argument sorts in string application",
                ));
            }
        };
        Ok(self.terms.make(op, args, sort))
    }
}
