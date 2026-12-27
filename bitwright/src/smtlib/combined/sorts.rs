//! Declared sorts: uninterpreted ones, aliases, and datatypes, each of which can
//! take parameters. An application to other sorts is a sort of its own.

use super::super::{Sx, Tok};
use super::terms::Sort;
use crate::{Error, FpFormat};
use std::collections::HashMap;

/// Nested sorts deeper than this are refused rather than read recursively.
const DEPTH: u32 = 100;
/// More instances than this only come from datatypes that nest without end.
const INSTANCES: usize = 20_000;

/// A sort with parameters still open.
#[derive(Clone, Debug)]
enum Tree {
    Fixed(Sort),
    Parameter(u32),
    Array(Box<[Tree; 2]>),
    Free(u32, Vec<Tree>),
    Data(u32, Vec<Tree>),
}

#[derive(Clone, Debug)]
enum Definition {
    Free { symbol: u32, arity: usize },
    Alias { arity: usize, tree: Tree },
    Data(u32),
}

struct Template {
    name: String,
    arity: usize,
    constructors: Vec<(String, Vec<(String, Tree)>)>,
}

/// What a name in a term means when a datatype introduced it.
#[derive(Clone, Copy, Debug)]
pub(super) enum Member {
    /// Of a template, the constructor.
    Constructor(u32, u32),
    /// Of a template and constructor, the field.
    Field(u32, u32, u32),
}

pub(super) struct Data {
    pub(super) name: String,
    pub(super) constructors: core::ops::Range<u32>,
    template: u32,
    arguments: Vec<Sort>,
}

pub(super) struct Constructor {
    pub(super) name: String,
    pub(super) data: u32,
    pub(super) fields: Vec<(String, Sort)>,
}

#[derive(Default)]
pub(super) struct Sorts {
    /// Index and element of each array sort.
    pub(super) arrays: Vec<(Sort, Sort)>,
    /// How each uninterpreted sort is written.
    pub(super) frees: Vec<String>,
    pub(super) data: Vec<Data>,
    pub(super) constructors: Vec<Constructor>,
    free_index: HashMap<(u32, Vec<Sort>), u32>,
    data_index: HashMap<(u32, Vec<Sort>), u32>,
    array_index: HashMap<(Sort, Sort), u32>,
    templates: Vec<Template>,
    symbols: Vec<String>,
    /// How many elements of an uninterpreted sort the script can mean by their numbers.
    pub(super) elements: HashMap<Sort, u32>,
    /// The sort [`Self::numbering`] gives.
    numbers: Option<u32>,
    definitions: HashMap<String, Definition>,
    members: HashMap<String, Member>,
    /// Names in the order they were bound, and whether they name a sort.
    journal: Vec<(String, bool)>,
}

/// The name as SMT-LIB writes it.
fn quoted(name: &str) -> String {
    super::super::super::session::Symbol(name).to_string()
}

impl Sorts {
    pub(super) fn mark(&self) -> usize {
        self.journal.len()
    }

    /// Drops the names bound since. Sorts themselves stay: terms still have them.
    pub(super) fn forget(&mut self, mark: usize) {
        for (name, sort) in self.journal.drain(mark..) {
            if sort {
                self.definitions.remove(&name);
            } else {
                self.members.remove(&name);
            }
        }
    }

    pub(super) fn member(&self, name: &str) -> Option<Member> {
        self.members.get(name).copied()
    }

    pub(super) fn array(&mut self, index: Sort, element: Sort) -> Sort {
        let next = self.arrays.len() as u32;
        let i = *self.array_index.entry((index, element)).or_insert(next);
        if i == next {
            self.arrays.push((index, element));
        }
        Sort::Array(i)
    }

    /// Index and element, if this is an array sort.
    pub(super) fn cells(&self, sort: Sort) -> Option<(Sort, Sort)> {
        match sort {
            Sort::Array(i) => Some(self.arrays[i as usize]),
            _ => None,
        }
    }

    pub(super) fn text(&self, sort: Sort) -> String {
        match sort {
            Sort::Bool => "Bool".into(),
            Sort::Word(w) => format!("(_ BitVec {})", w.bits()),
            Sort::Float(f) => format!("(_ FloatingPoint {} {})", f.eb(), f.sb()),
            Sort::Rounding => "RoundingMode".into(),
            Sort::Int => "Int".into(),
            Sort::Real => "Real".into(),
            Sort::Text => "String".into(),
            Sort::Language => "RegLan".into(),
            Sort::Array(i) => {
                let (index, element) = self.arrays[i as usize];
                format!("(Array {} {})", self.text(index), self.text(element))
            }
            Sort::Free(i) => self.frees[i as usize].clone(),
            Sort::Data(i) => self.data[i as usize].name.clone(),
        }
    }

    fn applied(&self, name: &str, arguments: &[Sort]) -> String {
        if arguments.is_empty() {
            return quoted(name);
        }
        let parts: Vec<_> = arguments.iter().map(|&s| self.text(s)).collect();
        format!("({} {})", quoted(name), parts.join(" "))
    }

    fn tree(&self, sx: &Sx<'_>, id: u32, open: &[&str], depth: u32) -> Result<Tree, Error> {
        if depth == 0 {
            return Err(Error::Unsupported("a sort nested this deeply".into()));
        }
        if let Some(name) = sx.sym(id) {
            if let Some(i) = open.iter().rposition(|p| *p == name) {
                return Ok(Tree::Parameter(i as u32));
            }
            return match self.definitions.get(name) {
                Some(d) => self.named(sx, id, d, Vec::new()),
                None => plain(name)
                    .map(Tree::Fixed)
                    .ok_or_else(|| sx.err(id, "unknown sort")),
            };
        }
        let Some((&head, args)) = sx.list(id).and_then(|k| k.split_first()) else {
            return Err(sx.err(id, "expected a sort"));
        };
        match (sx.sym(head), args) {
            (Some("_"), &[name, n]) if sx.sym(name) == Some("BitVec") => {
                Ok(Tree::Fixed(Sort::Word(sx.width(n, sx.numeral(n)?)?)))
            }
            (Some("_"), &[name, eb, sb]) if sx.sym(name) == Some("FloatingPoint") => {
                let f = FpFormat::new(sx.numeral(eb)?, sx.numeral(sb)?);
                let f = f.map_err(|e| sx.err(id, &e.to_string()))?;
                Ok(Tree::Fixed(Sort::Float(f)))
            }
            (Some("Array"), &[index, element]) if !self.definitions.contains_key("Array") => {
                let index = self.tree(sx, index, open, depth - 1)?;
                let element = self.tree(sx, element, open, depth - 1)?;
                Ok(Tree::Array(Box::new([index, element])))
            }
            (Some(name), args) => {
                let Some(d) = self.definitions.get(name) else {
                    return Err(sx.err(id, "unknown sort"));
                };
                let args = args
                    .iter()
                    .map(|&a| self.tree(sx, a, open, depth - 1))
                    .collect::<Result<_, _>>()?;
                self.named(sx, id, d, args)
            }
            _ => Err(sx.err(id, "expected a sort")),
        }
    }

    fn named(&self, sx: &Sx<'_>, id: u32, d: &Definition, args: Vec<Tree>) -> Result<Tree, Error> {
        let arity = match d {
            Definition::Free { arity, .. } | Definition::Alias { arity, .. } => *arity,
            Definition::Data(t) => self.templates[*t as usize].arity,
        };
        if arity != args.len() {
            return Err(sx.err(id, "wrong number of sort arguments"));
        }
        Ok(match d {
            Definition::Free { symbol, .. } => Tree::Free(*symbol, args),
            Definition::Data(t) => Tree::Data(*t, args),
            Definition::Alias { tree, .. } => substitute(tree, &args),
        })
    }

    fn resolve(&mut self, tree: &Tree, open: &[Sort]) -> Result<Sort, Error> {
        let all = |s: &mut Self, trees: &[Tree]| {
            trees
                .iter()
                .map(|t| s.resolve(t, open))
                .collect::<Result<Vec<_>, _>>()
        };
        match tree {
            Tree::Fixed(s) => Ok(*s),
            Tree::Parameter(i) => Ok(open[*i as usize]),
            Tree::Array(pair) => {
                let pair = all(self, &pair[..])?;
                Ok(self.array(pair[0], pair[1]))
            }
            Tree::Free(symbol, args) => {
                let args = all(self, args)?;
                let key = (*symbol, args);
                if let Some(&i) = self.free_index.get(&key) {
                    return Ok(Sort::Free(i));
                }
                let name = self.applied(&self.symbols[key.0 as usize], &key.1);
                self.frees.push(name);
                let i = self.frees.len() as u32 - 1;
                self.free_index.insert(key, i);
                Ok(Sort::Free(i))
            }
            Tree::Data(template, args) => {
                let args = all(self, args)?;
                self.instance(*template, args)
            }
        }
    }

    /// The datatype a template gives for these sorts. The fields of a recursive one
    /// mention it, so instances are numbered first and their fields follow.
    fn instance(&mut self, template: u32, arguments: Vec<Sort>) -> Result<Sort, Error> {
        let key = (template, arguments);
        if let Some(&i) = self.data_index.get(&key) {
            return Ok(Sort::Data(i));
        }
        if self.data.len() >= INSTANCES {
            return Err(Error::Unsupported("too many datatype instances".into()));
        }
        let t = &self.templates[template as usize];
        let constructors = t.constructors.clone();
        let name = self.applied(&t.name, &key.1);
        let i = self.data.len() as u32;
        let first = self.constructors.len() as u32;
        self.data.push(Data {
            name,
            constructors: first..first + constructors.len() as u32,
            template,
            arguments: key.1.clone(),
        });
        for (name, _) in &constructors {
            self.constructors.push(Constructor {
                name: name.clone(),
                data: i,
                fields: Vec::new(),
            });
        }
        let arguments = key.1.clone();
        self.data_index.insert(key, i);
        for (k, (_, fields)) in constructors.iter().enumerate() {
            let fields = fields
                .iter()
                .map(|(name, tree)| Ok((name.clone(), self.resolve(tree, &arguments)?)))
                .collect::<Result<_, Error>>()?;
            self.constructors[first as usize + k].fields = fields;
        }
        Ok(Sort::Data(i))
    }

    pub(super) fn read(&mut self, sx: &Sx<'_>, id: u32) -> Result<Sort, Error> {
        let tree = self.tree(sx, id, &[], DEPTH)?;
        self.resolve(&tree, &[])
    }

    fn bind(&mut self, sx: &Sx<'_>, id: u32, d: Definition) -> Result<(), Error> {
        let name = sx.name(id)?;
        if self.definitions.contains_key(name) || plain(name).is_some() || name == "Array" {
            return Err(sx.err(id, "already a sort"));
        }
        self.definitions.insert(name.to_string(), d);
        self.journal.push((name.to_string(), true));
        Ok(())
    }

    pub(super) fn declare(&mut self, sx: &Sx<'_>, name: u32, arity: usize) -> Result<(), Error> {
        self.symbols.push(sx.name(name)?.to_string());
        let symbol = self.symbols.len() as u32 - 1;
        self.bind(sx, name, Definition::Free { symbol, arity })
    }

    pub(super) fn define(
        &mut self,
        sx: &Sx<'_>,
        name: u32,
        params: u32,
        body: u32,
    ) -> Result<(), Error> {
        let open = names(sx, params)?;
        let tree = self.tree(sx, body, &open, DEPTH)?;
        let arity = open.len();
        self.bind(sx, name, Definition::Alias { arity, tree })
    }

    /// Declares datatypes that may mention each other. `free` tells whether a name is
    /// still free for a constructor or a field.
    pub(super) fn datatypes(
        &mut self,
        sx: &Sx<'_>,
        heads: &[(u32, usize)],
        bodies: &[u32],
        free: impl Fn(&str) -> bool,
    ) -> Result<(), Error> {
        let first = self.templates.len() as u32;
        for (i, &(name, arity)) in heads.iter().enumerate() {
            self.bind(sx, name, Definition::Data(first + i as u32))?;
            self.templates.push(Template {
                name: sx.name(name)?.to_string(),
                arity,
                constructors: Vec::new(),
            });
        }
        for (i, &body) in bodies.iter().enumerate() {
            let template = first + i as u32;
            let Some(mut list) = sx.list(body) else {
                return Err(sx.err(body, "expected constructors"));
            };
            let mut open = Vec::new();
            if let &[par, params, inner] = list
                && sx.sym(par) == Some("par")
            {
                open = names(sx, params)?;
                list = sx
                    .list(inner)
                    .ok_or_else(|| sx.err(inner, "expected constructors"))?;
            }
            if open.len() != heads[i].1 {
                return Err(sx.err(body, "wrong number of sort parameters"));
            }
            if list.is_empty() {
                return Err(sx.err(body, "a datatype needs a constructor"));
            }
            for (k, &c) in list.iter().enumerate() {
                // A constructor without fields may stand without parentheses.
                let (head, fields) = match sx.tok(c) {
                    Tok::List(..) => sx
                        .list(c)
                        .and_then(|l| l.split_first())
                        .ok_or_else(|| sx.err(c, "expected a constructor"))?,
                    _ => (&c, &[][..]),
                };
                let bind = |this: &mut Self, id: u32, m: Member| {
                    let name = sx.name(id)?;
                    if this.members.contains_key(name) || !free(name) {
                        return Err(sx.err(id, "already declared"));
                    }
                    this.members.insert(name.to_string(), m);
                    this.journal.push((name.to_string(), false));
                    Ok(name.to_string())
                };
                let k = k as u32;
                let name = bind(self, *head, Member::Constructor(template, k))?;
                let mut out = Vec::with_capacity(fields.len());
                for (j, &f) in fields.iter().enumerate() {
                    let Some(&[field, sort]) = sx.list(f) else {
                        return Err(sx.err(f, "expected (selector sort)"));
                    };
                    let member = Member::Field(template, k, j as u32);
                    let field = bind(self, field, member)?;
                    out.push((field, self.tree(sx, sort, &open, DEPTH)?));
                }
                let constructors = &mut self.templates[template as usize].constructors;
                constructors.push((name, out));
            }
        }
        if (first..self.templates.len() as u32).any(|t| !self.grounded(t)) {
            return Err(sx.err(bodies[0], "a datatype without any value"));
        }
        // Without parameters an instance exists right away, so its order of
        // declaration is that of its numbers.
        for (i, &(_, arity)) in heads.iter().enumerate() {
            if arity == 0 {
                self.instance(first + i as u32, Vec::new())?;
            }
        }
        Ok(())
    }

    /// Whether a value of the template can be built bottom up.
    fn grounded(&self, template: u32) -> bool {
        let mut known = vec![false; self.templates.len()];
        loop {
            let mut changed = false;
            for (i, t) in self.templates.iter().enumerate() {
                let ready = |tree: &Tree| match tree {
                    Tree::Data(t, _) => known[*t as usize],
                    Tree::Array(pair) => match pair[1] {
                        Tree::Data(t, _) => known[t as usize],
                        _ => true,
                    },
                    _ => true,
                };
                let good = |c: &(String, Vec<(String, Tree)>)| c.1.iter().all(|(_, s)| ready(s));
                if !known[i] && t.constructors.iter().any(good) {
                    known[i] = true;
                    changed = true;
                }
            }
            if !changed {
                return known[template as usize];
            }
        }
    }

    /// The constructor `member` names for arguments of these sorts, or for a result of the
    /// sort asked for.
    pub(super) fn constructor(
        &mut self,
        template: u32,
        constructor: u32,
        args: &[Sort],
        result: Option<Sort>,
    ) -> Result<Option<u32>, Error> {
        let t = &self.templates[template as usize];
        let fields = &t.constructors[constructor as usize].1;
        if fields.len() != args.len() {
            return Ok(None);
        }
        let mut open = vec![None; t.arity];
        if let Some(Sort::Data(i)) = result {
            let d = &self.data[i as usize];
            if d.template != template {
                return Ok(None);
            }
            open = d.arguments.iter().copied().map(Some).collect();
        }
        for ((_, tree), &sort) in fields.iter().zip(args) {
            if !self.unify(tree, sort, &mut open) {
                return Ok(None);
            }
        }
        let Some(arguments) = open.into_iter().collect::<Option<Vec<_>>>() else {
            return Err(Error::Unsupported(
                "a constructor whose sort needs an annotation (as … …)".into(),
            ));
        };
        let Sort::Data(i) = self.instance(template, arguments)? else {
            unreachable!("a datatype")
        };
        Ok(Some(self.data[i as usize].constructors.start + constructor))
    }

    fn unify(&self, tree: &Tree, sort: Sort, open: &mut [Option<Sort>]) -> bool {
        let mut all = |trees: &[Tree], sorts: &[Sort]| {
            (trees.iter().zip(sorts)).all(|(t, &s)| self.unify(t, s, open))
        };
        match (tree, sort) {
            (Tree::Parameter(i), s) => *open[*i as usize].get_or_insert(s) == s,
            (Tree::Fixed(t), s) => *t == s,
            (Tree::Array(pair), Sort::Array(i)) => {
                let (x, y) = self.arrays[i as usize];
                all(&pair[..], &[x, y])
            }
            (Tree::Data(t, trees), Sort::Data(i)) => {
                let d = &self.data[i as usize];
                d.template == *t && all(trees, &d.arguments)
            }
            (Tree::Free(symbol, trees), Sort::Free(i)) => {
                let mut found = self.free_index.iter().filter(|(_, v)| **v == i);
                found.any(|((s, args), _)| s == symbol && all(trees, args))
            }
            _ => false,
        }
    }

    /// The constructor of this datatype sort that a template's one gives.
    pub(super) fn constructor_of(
        &self,
        sort: Sort,
        template: u32,
        constructor: u32,
    ) -> Option<u32> {
        let Sort::Data(i) = sort else { return None };
        let d = &self.data[i as usize];
        (d.template == template).then_some(d.constructors.start + constructor)
    }

    /// A sort no script can name, with at least this many elements that have a number.
    pub(super) fn numbering(&mut self, count: usize) -> Sort {
        let at = *self.numbers.get_or_insert_with(|| {
            self.frees.push("|a number|".into());
            self.frees.len() as u32 - 1
        });
        let sort = Sort::Free(at);
        let known = self.elements.entry(sort).or_default();
        *known = (*known).max(count as u32);
        sort
    }

    /// Whether values of the sort have elements of an uninterpreted one in them.
    pub(super) fn has_free(&self, sort: Sort) -> bool {
        let mut seen = Vec::new();
        let mut stack = vec![sort];
        while let Some(s) = stack.pop() {
            match s {
                Sort::Free(_) => return true,
                Sort::Array(i) => {
                    let (index, element) = self.arrays[i as usize];
                    stack.extend([index, element]);
                }
                Sort::Data(d) if !seen.contains(&d) => {
                    seen.push(d);
                    let all = self.data[d as usize].constructors.clone();
                    let fields = all.flat_map(|c| &self.constructors[c as usize].fields);
                    stack.extend(fields.map(|f| f.1));
                }
                _ => {}
            }
        }
        false
    }

    /// How many values the sort has, `None` for infinitely many. Large counts saturate. A
    /// model may give an uninterpreted sort as many as it likes.
    pub(super) fn count(&self, sort: Sort) -> Option<u64> {
        self.count_under(sort, None, &mut Vec::new())
    }

    /// How many values the sort has in every model. An uninterpreted sort has one.
    pub(super) fn at_least(&self, sort: Sort) -> Option<u64> {
        self.count_under(sort, Some(1), &mut Vec::new())
    }

    fn count_under(&self, sort: Sort, free: Option<u64>, open: &mut Vec<u32>) -> Option<u64> {
        match sort {
            Sort::Bool => Some(2),
            Sort::Rounding => Some(5),
            Sort::Word(w) => Some(1u64.checked_shl(w.bits().into()).unwrap_or(u64::MAX)),
            Sort::Float(f) => Some(numbers_of_sign(f).saturating_mul(2).saturating_add(1)),
            Sort::Free(_) => free,
            Sort::Int | Sort::Real | Sort::Text | Sort::Language => None,
            Sort::Array(i) => {
                let (index, element) = self.arrays[i as usize];
                match (
                    self.count_under(index, free, open),
                    self.count_under(element, free, open),
                ) {
                    (_, Some(1)) => Some(1),
                    (Some(n), Some(m)) => Some(m.saturating_pow(n.try_into().unwrap_or(u32::MAX))),
                    _ => None,
                }
            }
            Sort::Data(i) => {
                if open.contains(&i) {
                    return None;
                }
                open.push(i);
                let mut total = Some(0u64);
                for c in self.data[i as usize].constructors.clone() {
                    let fields = &self.constructors[c as usize].fields;
                    let n = (fields.iter()).try_fold(1u64, |n, &(_, s)| {
                        Some(n.saturating_mul(self.count_under(s, free, open)?))
                    });
                    total = total.zip(n).map(|(a, b)| a.saturating_add(b));
                }
                open.pop();
                total
            }
        }
    }
}

/// How many floats of a format have one sign and are no NaN: those of the positive sign are
/// the words from zero on. All the NaNs are one more value.
pub(super) fn numbers_of_sign(f: FpFormat) -> u64 {
    let (bits, fraction) = (f.eb() + f.sb() - 1, f.sb() - 1);
    match 1u64.checked_shl(bits) {
        Some(all) => all - (1 << fraction) + 1,
        None => u64::MAX,
    }
}

fn plain(name: &str) -> Option<Sort> {
    let float = |eb, sb| FpFormat::new(eb, sb).ok().map(Sort::Float);
    match name {
        "Bool" => Some(Sort::Bool),
        "Int" => Some(Sort::Int),
        "Real" => Some(Sort::Real),
        "String" => Some(Sort::Text),
        "RegLan" => Some(Sort::Language),
        "RoundingMode" => Some(Sort::Rounding),
        "Float16" => float(5, 11),
        "Float32" => float(8, 24),
        "Float64" => float(11, 53),
        "Float128" => float(15, 113),
        _ => None,
    }
}

fn names<'s>(sx: &Sx<'s>, id: u32) -> Result<Vec<&'s str>, Error> {
    let list = sx
        .list(id)
        .ok_or_else(|| sx.err(id, "expected sort parameters"))?;
    list.iter().map(|&n| sx.name(n)).collect()
}

fn substitute(tree: &Tree, args: &[Tree]) -> Tree {
    let all = |trees: &[Tree]| trees.iter().map(|t| substitute(t, args)).collect();
    match tree {
        Tree::Fixed(s) => Tree::Fixed(*s),
        Tree::Parameter(i) => args[*i as usize].clone(),
        Tree::Array(p) => Tree::Array(Box::new([substitute(&p[0], args), substitute(&p[1], args)])),
        Tree::Free(s, t) => Tree::Free(*s, all(t)),
        Tree::Data(d, t) => Tree::Data(*d, all(t)),
    }
}
