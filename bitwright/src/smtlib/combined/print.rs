//! Terms as SMT-LIB text, for the functions of a model that a formula defines.

use super::big::Rat;
use super::read::Parts;
use super::simplify::{Item, parts_of};
use super::sorts::Sorts;
use super::terms::{Atom, Id, Leaf, Op, Sort, TextOp};
use super::{quoted, text, word_text};
use crate::expr::OpCode;
use crate::hash::IdMap;
use crate::smtlib::export;
use crate::{Error, Expr, Width};
use std::collections::HashMap;
use std::fmt::Write;

/// Longer texts get a name, so that none is copied over and over.
const LONG: usize = 160;

fn unprintable() -> Error {
    Error::Unsupported("a model with a function defined by such a formula".into())
}

/// What has been written: the text of every part, and names for long ones and those that
/// occur more than once.
struct Printer<'p, 'a> {
    p: &'p mut Parts<'a>,
    names: &'p IdMap<Id, String>,
    texts: HashMap<Item, String>,
    /// Expressions that say two numbers are equal.
    equations: HashMap<u32, (Id, Id)>,
    lets: Vec<(String, String)>,
    /// Told apart from those of the formulas around it.
    depth: usize,
}

impl Parts<'_> {
    /// The text of a term that has nothing in it but the variables with a name.
    pub(super) fn print(
        &mut self,
        t: Id,
        names: &IdMap<Id, String>,
        depth: usize,
    ) -> Result<String, Error> {
        self.print_item(Item::Term(t), names, depth)
    }

    fn print_item(
        &mut self,
        goal: Item,
        names: &IdMap<Id, String>,
        depth: usize,
    ) -> Result<String, Error> {
        let mut w = Printer {
            p: self,
            names,
            texts: HashMap::new(),
            equations: HashMap::new(),
            lets: Vec::new(),
            depth,
        };
        let mut uses: HashMap<Item, u32> = HashMap::new();
        let mut order = Vec::new();
        let mut stack = vec![(goal, false)];
        while let Some((i, ready)) = stack.pop() {
            if ready {
                order.push(i);
                continue;
            }
            let n = uses.entry(i).or_default();
            *n += 1;
            if *n == 1 {
                stack.push((i, true));
                stack.extend(w.parts(i).into_iter().rev().map(|i| (i, false)));
            }
        }
        for i in order {
            let mut text = match i {
                Item::Term(t) => w.term(t)?,
                Item::Expr(e) => w.expr(e)?,
            };
            if text.starts_with('(') && (uses[&i] > 1 || text.len() > LONG) && i != goal {
                text = w.name(text);
            }
            w.texts.insert(i, text);
        }
        let mut out = String::new();
        for (name, text) in &w.lets {
            let _ = write!(out, "(let (({name} {text})) ");
        }
        out.push_str(&w.texts[&goal]);
        out.push_str(&")".repeat(w.lets.len()));
        Ok(out)
    }
}

impl Printer<'_, '_> {
    fn name(&mut self, text: String) -> String {
        let name = format!("a!{}!{}", self.depth, self.lets.len());
        self.lets.push((name.clone(), text));
        name
    }

    /// What the text is made of. Quantified formulas are printed by themselves.
    fn parts(&mut self, i: Item) -> Vec<Item> {
        let store = &self.p.t.store;
        let mut out = Vec::new();
        if let Item::Expr(e) = i
            && let Some(&(a, b)) = store.sides.get(&e)
            && store.sort(a).is_number()
        {
            // Only if they are made of what its comparisons speak of: something in both, which
            // these do without, could have the equality in it.
            for c in self.p.cx.node(e).children() {
                let (atom, _) = self.p.literal(self.p.cx.handle(c));
                parts_of(self.p.cx, store, Item::Expr(atom.index()), &mut out);
            }
            let known = |t: Id| (store.parts(t).0.iter()).all(|u| out.contains(&Item::Term(u.0)));
            if known(a) && known(b) {
                self.equations.insert(e, (a, b));
                return vec![Item::Term(a), Item::Term(b)];
            }
            out.clear();
        }
        if let Item::Term(t) = i
            && matches!(store.get(t).op, Op::Forall(_))
        {
            return Vec::new();
        }
        parts_of(self.p.cx, store, i, &mut out);
        out
    }

    fn of(&self, t: Id) -> &str {
        &self.texts[&Item::Term(t)]
    }

    /// The text of a number where one of this sort is wanted.
    fn number(&self, t: Id, sort: Sort) -> String {
        let text = self.of(t);
        match self.p.t.store.as_number(t) {
            Some(x) => x.text(sort == Sort::Real),
            None if sort == Sort::Real && self.p.t.store.sort(t) == Sort::Int => {
                format!("(to_real {text})")
            }
            None => text.to_string(),
        }
    }

    fn sum<'t>(
        &self,
        terms: impl Iterator<Item = (Id, &'t Rat)>,
        constant: &Rat,
        sort: Sort,
    ) -> String {
        let mut all: Vec<String> = terms
            .map(|(t, k)| {
                let t = self.number(t, sort);
                if *k == Rat::ONE {
                    t
                } else {
                    format!("(* {} {t})", k.text(sort == Sort::Real))
                }
            })
            .collect();
        if !constant.is_zero() || all.is_empty() {
            all.push(constant.text(sort == Sort::Real));
        }
        match &all[..] {
            [one] => one.clone(),
            _ => format!("(+ {})", all.join(" ")),
        }
    }

    fn term(&mut self, t: Id) -> Result<String, Error> {
        let term = self.p.t.store.get(t).clone();
        let (args, sort) = (&term.args, term.sort);
        let apply = |head: &str| {
            let mut out = format!("({head}");
            for &a in args {
                let _ = write!(out, " {}", self.of(a));
            }
            out.push(')');
            out
        };
        let sorts: &Sorts = self.p.t.sorts;
        Ok(match &term.op {
            Op::Word(e) => return self.word(*e, sort),
            Op::Bound(_) => self.names.get(&t).ok_or_else(unprintable)?.clone(),
            Op::If(c) => format!(
                "(ite {} {} {})",
                self.texts[&Item::Expr(c.index())],
                self.number(args[0], sort),
                self.number(args[1], sort)
            ),
            Op::Number(x) => x.text(sort == Sort::Real),
            Op::Sum(factors, constant) => {
                self.sum(args.iter().copied().zip(factors.iter()), constant, sort)
            }
            Op::Product | Op::Divide => {
                let head = if term.op == Op::Product { "*" } else { "/" };
                let args: Vec<_> = args.iter().map(|&a| self.number(a, sort)).collect();
                format!("({head} {})", args.join(" "))
            }
            Op::Quotient => apply("div"),
            Op::Floor => format!("(to_int {})", self.number(args[0], Sort::Real)),
            Op::Select => apply("select"),
            Op::Store => apply("store"),
            Op::Fill => apply(&format!("(as const {})", sorts.text(sort))),
            Op::Construct(c) => {
                let made = &sorts.constructors[*c as usize];
                let mut name = quoted(&made.name);
                // A constructor of a datatype with parameters needs its sort.
                if sorts.data[made.data as usize].name.starts_with('(') {
                    name = format!("(as {name} {})", sorts.text(sort));
                }
                if args.is_empty() { name } else { apply(&name) }
            }
            Op::Field(c, i) => apply(&quoted(
                &sorts.constructors[*c as usize].fields[*i as usize].0,
            )),
            Op::FromWord(signed) => apply(if *signed { "sbv_to_int" } else { "ubv_to_int" }),
            Op::ToWord => {
                let w = sort.width().ok_or_else(unprintable)?;
                apply(&format!("(_ int_to_bv {})", w.bits()))
            }
            Op::FloatValue => apply("fp.to_real"),
            Op::Round => {
                let Sort::Float(f) = sort else {
                    return Err(unprintable());
                };
                let (e, s) = (f.eb(), f.sb());
                let x = self.number(args[1], Sort::Real);
                format!("((_ to_fp {e} {s}) {} {x})", self.of(args[0]))
            }
            Op::Letters(x) => text::quote(x),
            Op::Text(op) => match args.is_empty() {
                true => text_name(*op),
                false => apply(&text_name(*op)),
            },
            Op::Abstract(k) => format!("(as @v{k} {})", sorts.text(sort)),
            Op::Forall(_) => {
                let (vars, body) = self.p.body_of(t)?;
                let mut names = self.names.clone();
                let mut bound = String::new();
                for (i, &v) in vars.iter().enumerate() {
                    let name = format!("y!{}!{i}", self.depth);
                    let sort = self.p.t.sorts.text(self.p.t.store.sort(v));
                    let space = if i == 0 { "" } else { " " };
                    let _ = write!(bound, "{space}({name} {sort})");
                    names.insert(v, name);
                }
                let body = Item::Expr(body.index());
                let body = self.p.print_item(body, &names, self.depth + 1)?;
                format!("(forall ({bound}) {body})")
            }
            // (Only a function given by recursion is still there, in its own definition.)
            Op::Apply(f) if self.p.t.store.functions[*f as usize].declared => {
                let f = &self.p.t.store.functions[*f as usize];
                let mut out = format!("({}", quoted(&f.name));
                for (&a, &s) in args.iter().zip(&f.params) {
                    let _ = write!(out, " {}", self.number(a, s));
                }
                out.push(')');
                out
            }
            // The model gives these a value first.
            Op::Variable(_) | Op::Witness(_) | Op::Part(_) | Op::Apply(_) => {
                return Err(unprintable());
            }
        })
    }

    /// An expression as a term of a sort with its bits.
    fn word(&self, e: Expr, sort: Sort) -> Result<String, Error> {
        if let Some(v) = self.p.cx.as_const(e)? {
            return Ok(word_text(sort, &v));
        }
        let text = &self.texts[&Item::Expr(e.index())];
        match sort {
            Sort::Bool => Ok(text.clone()),
            Sort::Word(Width::W1) => Ok(bit(text)),
            Sort::Word(_) => Ok(text.clone()),
            Sort::Float(f) => {
                let (e, s) = (f.eb(), f.sb());
                Ok(format!("((_ to_fp {e} {s}) {text})"))
            }
            _ => Err(unprintable()),
        }
    }

    /// The text of an expression, as a truth value where it has one bit.
    fn expr(&mut self, e: u32) -> Result<String, Error> {
        let store = &self.p.t.store;
        if let Some(&(a, b)) = self.equations.get(&e) {
            let real = [a, b].iter().any(|&t| store.sort(t) == Sort::Real);
            let sort = if real { Sort::Real } else { Sort::Int };
            return Ok(format!(
                "(= {} {})",
                self.number(a, sort),
                self.number(b, sort)
            ));
        }
        match store.leaves.get(&e) {
            Some(&Leaf::Term(t)) => {
                return match store.sort(t) {
                    Sort::Word(Width::W1) => Ok(format!("(= {} #b1)", self.of(t))),
                    Sort::Bool | Sort::Word(_) => Ok(self.of(t).to_string()),
                    _ => Err(unprintable()),
                };
            }
            Some(&Leaf::Atom(a)) => {
                return Ok(match &store.atoms[a as usize].0 {
                    Atom::Below { row, bound, strict } => {
                        let row = &store.rows[*row as usize];
                        let ints = |(t, k): &(Id, Rat)| store.sort(*t) == Sort::Int && k.is_int();
                        let int = bound.is_int() && row.terms.iter().all(ints);
                        let sort = if int { Sort::Int } else { Sort::Real };
                        let sum = row.terms.iter().map(|(t, k)| (*t, k));
                        let sum = self.sum(sum, &Rat::ZERO, sort);
                        let less = if *strict { "<" } else { "<=" };
                        format!("({less} {sum} {})", bound.text(!int))
                    }
                    Atom::Same(a, b) => format!("(= {} {})", self.of(*a), self.of(*b)),
                    Atom::Test(c, x) => {
                        let name = quoted(&self.p.t.sorts.constructors[*c as usize].name);
                        format!("((_ is {name}) {})", self.of(*x))
                    }
                    Atom::Truth(x) => self.of(*x).to_string(),
                });
            }
            None => {}
        }
        let cx = &self.p.cx;
        let n = cx.node(e);
        let w = cx.wid(e);
        if let Some(v) = cx.const_val(e) {
            return Ok(if w == 1 {
                (!v.is_zero()).to_string()
            } else {
                export::literal(&v)
            });
        }
        // (The value of a symbol is in its place already, and of floats the format is lost.)
        if n.op == OpCode::Sym || cx.fp_desc(e).is_some() {
            return Err(unprintable());
        }
        let kids: Vec<(String, u16)> = (n.children())
            .map(|c| (self.texts[&Item::Expr(c)].clone(), cx.wid(c)))
            .collect();
        let truths = kids.iter().all(|k| k.1 == 1);
        let logic = match n.op {
            OpCode::Not => "not",
            OpCode::And => "and",
            OpCode::Or => "or",
            OpCode::Xor | OpCode::Ne => "xor",
            OpCode::Eq => "=",
            OpCode::Select => "ite",
            _ => "",
        };
        if truths && !logic.is_empty() {
            let args: Vec<_> = kids.into_iter().map(|k| k.0).collect();
            return Ok(format!("({logic} {})", args.join(" ")));
        }
        let lo = if n.op == OpCode::Extract { n.b } else { 0 };
        let tag = format!("b!{}!{}", self.depth, self.lets.len());
        let args: Vec<String> = (kids.iter())
            .map(|(k, w)| if *w == 1 { bit(k) } else { k.clone() })
            .collect();
        let arg_w: Vec<u16> = kids.iter().map(|k| k.1).collect();
        let mut helpers = String::new();
        let app = export::App {
            tag: &tag,
            w,
            args: &args,
            arg_w: &arg_w,
            lo,
            fp: None,
            arg_fp: &[],
            pure_fp: None,
        };
        let text = export::term(&mut helpers, n.op, &app)?;
        // `(define-fun name () (_ BitVec n) text)` each.
        for line in helpers.lines() {
            let (name, rest) = (line.strip_prefix("(define-fun "))
                .and_then(|l| l.split_once(" () (_ BitVec "))
                .ok_or_else(unprintable)?;
            let body = (rest.split_once(") "))
                .and_then(|(_, body)| body.strip_suffix(')'))
                .ok_or_else(unprintable)?;
            self.lets.push((name.to_string(), body.to_string()));
        }
        Ok(if w == 1 {
            // A comparison has a truth value inside.
            match text
                .strip_prefix("(ite ")
                .and_then(|t| t.strip_suffix(" #b1 #b0)"))
            {
                Some(c) => c.to_string(),
                None => format!("(= {text} #b1)"),
            }
        } else {
            text
        })
    }
}

/// A truth value as one bit.
fn bit(text: &str) -> String {
    match text {
        "true" => "#b1".into(),
        "false" => "#b0".into(),
        _ => match text
            .strip_prefix("(= ")
            .and_then(|t| t.strip_suffix(" #b1)"))
        {
            Some(b) if !b.contains(' ') => b.to_string(),
            _ => format!("(ite {text} #b1 #b0)"),
        },
    }
}

fn text_name(op: TextOp) -> String {
    match op {
        TextOp::Concat => "str.++",
        TextOp::Length => "str.len",
        TextOp::At => "str.at",
        TextOp::Substring => "str.substr",
        TextOp::Contains => "str.contains",
        TextOp::Prefix => "str.prefixof",
        TextOp::Suffix => "str.suffixof",
        TextOp::Index => "str.indexof",
        TextOp::Replace => "str.replace",
        TextOp::ReplaceAll => "str.replace_all",
        TextOp::ReplaceRe => "str.replace_re",
        TextOp::ReplaceReAll => "str.replace_re_all",
        TextOp::Less => "str.<",
        TextOp::LessEqual => "str.<=",
        TextOp::IsDigit => "str.is_digit",
        TextOp::ToCode => "str.to_code",
        TextOp::FromCode => "str.from_code",
        TextOp::ToInt => "str.to_int",
        TextOp::FromInt => "str.from_int",
        TextOp::In => "str.in_re",
        TextOp::Language => "str.to_re",
        TextOp::ReNone => "re.none",
        TextOp::ReAll => "re.all",
        TextOp::ReAny => "re.allchar",
        TextOp::ReConcat => "re.++",
        TextOp::ReUnion => "re.union",
        TextOp::ReIntersect => "re.inter",
        TextOp::ReStar => "re.*",
        TextOp::ReComplement => "re.comp",
        TextOp::ReRange => "re.range",
        TextOp::ReLoop(m, n) => return format!("(_ re.loop {m} {n})"),
    }
    .into()
}
