//! Strings and regular languages, by the ground operations of string sessions.

use super::big::{Int, Rat};
use super::model::Value;
use super::terms::{Id, Op, Sort, Store, TextOp};
use crate::hash::IdMap;
use crate::smtlib::session::strings::{self, regular::Language, value};

pub(super) fn literal(text: &str) -> Option<Box<[u32]>> {
    value::literal(text).map(|w| w.to_vec().into())
}

pub(super) fn quote(word: &[u32]) -> String {
    value::quote(word)
}

fn operator(op: TextOp) -> strings::Op {
    use strings::Op as O;
    match op {
        TextOp::Concat => O::Concat,
        TextOp::Length => O::Len,
        TextOp::At => O::At,
        TextOp::Substring => O::Substr,
        TextOp::Contains => O::Contains,
        TextOp::Prefix => O::Prefix,
        TextOp::Suffix => O::Suffix,
        TextOp::Index => O::Index,
        TextOp::Replace => O::Replace,
        TextOp::ReplaceAll => O::ReplaceAll,
        TextOp::ReplaceRe => O::ReplaceRe,
        TextOp::ReplaceReAll => O::ReplaceReAll,
        TextOp::Less => O::Before,
        TextOp::LessEqual => O::BeforeEq,
        TextOp::IsDigit => O::Digit,
        TextOp::ToCode => O::ToCode,
        TextOp::FromCode => O::FromCode,
        TextOp::ToInt => O::ToInt,
        TextOp::FromInt => O::FromInt,
        TextOp::In => O::In,
        TextOp::Language => O::ToRe,
        TextOp::ReConcat => O::Sequence,
        TextOp::ReUnion => O::Union,
        TextOp::ReIntersect => O::Inter,
        TextOp::ReStar => O::Star,
        TextOp::ReComplement => O::Complement,
        TextOp::ReRange => O::Range,
        TextOp::ReLoop(a, b) => O::Loop(a, b),
        TextOp::ReNone | TextOp::ReAll | TextOp::ReAny => unreachable!("a constant"),
    }
}

/// The language of an expression whose strings are all known.
pub(super) fn language(store: &Store, t: Id) -> Option<Language> {
    // Arguments have smaller numbers than what contains them.
    let mut parts = vec![t];
    let mut i = 0;
    while let Some(&t) = parts.get(i) {
        i += 1;
        if store.sort(t) == Sort::Language {
            parts.extend_from_slice(&store.get(t).args);
        }
    }
    parts.sort_unstable();
    parts.dedup();
    let mut known: IdMap<Id, strings::Value> = IdMap::default();
    let mut work = strings::Work::steps(1 << 22);
    for t in parts {
        let term = store.get(t);
        let v = match term.op {
            Op::Letters(ref w) => strings::Value::Str(w.to_vec().into()),
            Op::Text(TextOp::ReNone) => strings::Value::Reg(Language::Empty),
            Op::Text(TextOp::ReAll) => strings::Value::Reg(Language::Any),
            Op::Text(TextOp::ReAny) => strings::Value::Reg(Language::Range(0, 0x2ffff)),
            Op::Text(op) => {
                let args: Option<Vec<_>> = term.args.iter().map(|a| known.get(a)).collect();
                value::apply(&operator(op), &args?, &mut work).ok()?
            }
            _ => return None,
        };
        known.insert(t, v);
    }
    match known.remove(&t)? {
        strings::Value::Reg(l) => Some(l),
        _ => None,
    }
}

/// An operator on values, `None` when it is too large to compute.
pub(super) fn evaluate(store: &Store, op: TextOp, ids: &[Id], args: &[&Value]) -> Option<Value> {
    // Numbers outside this range act like its ends wherever a string has a position.
    let number = |x: &Int| {
        x.small().map_or(
            if x.is_negative() {
                i128::MIN
            } else {
                i128::MAX
            },
            i128::from,
        )
    };
    if matches!(
        op,
        TextOp::Language
            | TextOp::ReNone
            | TextOp::ReAll
            | TextOp::ReAny
            | TextOp::ReConcat
            | TextOp::ReUnion
            | TextOp::ReIntersect
            | TextOp::ReStar
            | TextOp::ReComplement
            | TextOp::ReRange
            | TextOp::ReLoop(..)
    ) {
        // A language stands for itself: its term is what an operator reads.
        return Some(Value::Element(0));
    }
    match (op, args) {
        (TextOp::FromInt, [x]) => {
            let x = x.int()?;
            let digits = if x.is_negative() {
                String::new()
            } else {
                x.to_string()
            };
            return Some(Value::Text(digits.bytes().map(u32::from).collect()));
        }
        (TextOp::ToInt, [x]) => {
            let digits: Option<String> = (x.text()?.iter())
                .map(|&c| char::from_u32(c).filter(char::is_ascii_digit))
                .collect();
            let n = digits.and_then(|d| Int::parse(&d));
            return Some(Value::Number(n.unwrap_or(Int::from(-1)).into()));
        }
        _ => {}
    }
    let mut values = Vec::with_capacity(args.len());
    for (&t, v) in ids.iter().zip(args) {
        values.push(match v {
            Value::Text(w) => strings::Value::Str(w.to_vec().into()),
            Value::Number(_) => strings::Value::Int(number(v.int()?)),
            _ if store.sort(t) == Sort::Language => strings::Value::Reg(language(store, t)?),
            _ => return None,
        });
    }
    let refs: Vec<_> = values.iter().collect();
    let mut work = strings::Work::steps(1 << 24);
    Some(match value::apply(&operator(op), &refs, &mut work).ok()? {
        strings::Value::Bool(b) => Value::Word(vec![b.into()], 1),
        strings::Value::Int(n) => Value::Number(i64::try_from(n).ok()?.into()),
        strings::Value::Str(w) => Value::Text(w.to_vec().into()),
        strings::Value::Reg(_) => return None,
    })
}

impl Store {
    /// Applies a string operator, computing it when everything is known.
    pub(super) fn text(&mut self, op: TextOp, args: &[Id], result: Sort) -> Id {
        if op == TextOp::Concat {
            return self.concat(args);
        }
        if op == TextOp::At {
            let one = self.number(Rat::ONE, Sort::Int);
            return self.text(TextOp::Substring, &[args[0], args[1], one], result);
        }
        if result != Sort::Language {
            let known = |&t: &Id| match &self.get(t).op {
                Op::Letters(w) => Some(Value::Text(w.to_vec().into())),
                Op::Number(x) => Some(Value::Number(x.clone())),
                _ if self.sort(t) == Sort::Language => Some(Value::Element(0)),
                _ => None,
            };
            let values: Option<Vec<_>> = args.iter().map(known).collect();
            if let Some(values) = values {
                let refs: Vec<_> = values.iter().collect();
                match evaluate(self, op, args, &refs) {
                    Some(Value::Text(w)) => {
                        return self.add(Op::Letters(w.to_vec().into()), &[], result);
                    }
                    Some(Value::Number(x)) => return self.number(x, result),
                    Some(v @ Value::Word(..)) => {
                        let value = v.bits().is_some_and(|b| !b.is_zero());
                        return self.truths[usize::from(!value)];
                    }
                    _ => {}
                }
            }
        }
        if op == TextOp::Length {
            // The length of a sum of strings is the sum of their lengths.
            let mut items = Vec::new();
            let mut constant = 0i64;
            for t in self.pieces(args[0]) {
                if let Op::Letters(w) = &self.get(t).op {
                    constant += w.len() as i64;
                } else {
                    items.push((self.add(Op::Text(op), &[t], Sort::Int), Rat::ONE));
                }
            }
            return self.sum(&items, constant.into(), Sort::Int);
        }
        self.add(Op::Text(op), args, result)
    }

    pub(super) fn length(&mut self, t: Id) -> Id {
        self.text(TextOp::Length, &[t], Sort::Int)
    }

    /// A concatenation without nesting, empty parts or neighbouring constants.
    pub(super) fn concat(&mut self, args: &[Id]) -> Id {
        let mut out: Vec<Id> = Vec::new();
        for &a in args {
            for t in self.pieces(a) {
                let Op::Letters(w) = &self.get(t).op else {
                    out.push(t);
                    continue;
                };
                if w.is_empty() {
                    continue;
                }
                if let Some(&last) = out.last()
                    && let Op::Letters(v) = &self.get(last).op
                {
                    let joined: Box<[u32]> = v.iter().chain(w.iter()).copied().collect();
                    out.pop();
                    out.push(self.add(Op::Letters(joined), &[], Sort::Text));
                } else {
                    out.push(t);
                }
            }
        }
        match *out {
            [] => self.add(Op::Letters([].into()), &[], Sort::Text),
            [t] => t,
            _ => self.add(Op::Text(TextOp::Concat), &out, Sort::Text),
        }
    }
}

impl Store {
    pub(super) fn pieces(&self, t: Id) -> Vec<Id> {
        let term = self.get(t);
        if term.op == Op::Text(TextOp::Concat) {
            term.args.to_vec()
        } else {
            vec![t]
        }
    }
}
