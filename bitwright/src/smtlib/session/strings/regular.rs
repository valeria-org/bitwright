//! Closed regular-language expressions. Derivatives use the equivalence
//! classes of character codes induced by the range endpoints. Limits on
//! the number of derived expressions are a reason to return unknown.
use super::*;
use std::collections::VecDeque;
mod derivative;

const LAST: u32 = 0x2ffff;

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub(in crate::smtlib) enum Language {
    Empty,
    Any,
    Range(u32, u32),
    Exact(Word),
    Group(Arc<Group>),
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub(in crate::smtlib) struct Group {
    pub(super) op: Op,
    pub(super) parts: Vec<Language>,
    size: usize,
    depth: usize,
}

pub(in crate::smtlib) fn apply(
    op: &Op,
    a: &[&Value],
    work: &mut Work<'_>,
) -> Result<Language, Unknown> {
    if *op == Op::ToRe {
        let Value::Str(w) = a[0] else { unreachable!() };
        return Ok(Language::Exact(w.clone()));
    }
    if *op == Op::Range {
        let ([x], [y]) = (a[0].word(), a[1].word()) else {
            return Ok(Language::Empty);
        };
        return Ok(if x > y {
            Language::Empty
        } else {
            Language::Range(*x, *y)
        });
    }
    let parts: Vec<_> = a.iter().map(|t| t.language().clone()).collect();
    Language::group(op.clone(), parts, work)
}

impl Language {
    pub(in crate::smtlib) fn group(
        op: Op,
        parts: Vec<Self>,
        work: &mut Work<'_>,
    ) -> Result<Self, Unknown> {
        if let Op::Loop(lo, hi) = op {
            if lo > hi || (lo > 0 && matches!(parts[0], Self::Empty)) {
                return Ok(Self::Empty);
            }
            if hi == 0
                || matches!(parts[0], Self::Empty)
                || matches!(&parts[0], Self::Exact(w) if w.is_empty())
            {
                return Ok(Self::Exact(Word::from([])));
            }
            if (lo == 1 && hi == 1) || matches!(parts[0], Self::Any) {
                return Ok(parts[0].clone());
            }
        }
        if op == Op::Star && matches!(parts[0], Self::Range(0, LAST) | Self::Any) {
            return Ok(Self::Any);
        }
        let mut size = 1;
        let mut depth = 1;
        for r in &parts {
            size += r.size();
            if let Self::Group(g) = r {
                depth = depth.max(g.depth + 1);
            }
            if size > 2_000_000 || depth > 100 {
                return Err(limit());
            }
        }
        work.spend(size)?;
        Ok(Self::Group(Arc::new(Group {
            op,
            parts,
            size,
            depth,
        })))
    }
    fn size(&self) -> usize {
        match self {
            Self::Group(g) => g.size,
            Self::Exact(w) => w.len() + 1,
            _ => 1,
        }
    }
    pub(super) fn text(&self) -> String {
        match self {
            Self::Empty => "re.none".into(),
            Self::Any => "re.all".into(),
            Self::Range(0, LAST) => "re.allchar".into(),
            Self::Range(a, b) => {
                format!("(re.range {} {})", value::quote(&[*a]), value::quote(&[*b]))
            }
            Self::Exact(w) => format!("(str.to_re {})", value::quote(w)),
            Self::Group(g) => {
                if let Op::Loop(lo, hi) = g.op {
                    let item = g.parts[0].text();
                    return if lo == hi {
                        format!("((_ re.^ {lo}) {item})")
                    } else {
                        format!("((_ re.loop {lo} {hi}) {item})")
                    };
                }
                let name = match g.op {
                    Op::Sequence => "re.++",
                    Op::Union => "re.union",
                    Op::Inter => "re.inter",
                    Op::Star => "re.*",
                    Op::OneOrMore => "re.+",
                    Op::Optional => "re.opt",
                    Op::Complement => "re.comp",
                    Op::Diff => "re.diff",
                    _ => unreachable!(),
                };
                format!(
                    "({} {})",
                    name,
                    g.parts.iter().map(Self::text).collect::<Vec<_>>().join(" ")
                )
            }
        }
    }

    pub(in crate::smtlib) fn accepts(
        &self,
        w: &[u32],
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        match self {
            Self::Empty => Ok(false),
            Self::Any => Ok(true),
            Self::Range(a, b) => Ok(w.len() == 1 && (*a..=*b).contains(&w[0])),
            Self::Exact(v) => Ok(v.as_ref() == w),
            Self::Group(g) if let Op::Loop(lo, hi) = g.op => {
                let counts = lo as usize..=hi as usize;
                match &g.parts[0] {
                    Self::Exact(unit) if !unit.is_empty() => Ok(counts
                        .contains(&(w.len() / unit.len()))
                        && w.chunks(unit.len()).all(|part| part == unit.as_ref())),
                    Self::Range(a, b) => {
                        Ok(counts.contains(&w.len()) && w.iter().all(|c| (*a..=*b).contains(c)))
                    }
                    _ => derivative::accepts(self, w, work),
                }
            }
            Self::Group(g) if g.op == Op::Star && matches!(g.parts[0], Self::Exact(_)) => {
                let Self::Exact(unit) = &g.parts[0] else {
                    unreachable!()
                };
                Ok(if unit.is_empty() {
                    w.is_empty()
                } else {
                    w.chunks(unit.len()).all(|part| part == unit.as_ref())
                })
            }
            Self::Group(g) if matches!(g.op, Op::Inter | Op::Union) => {
                let done = g.op == Op::Union;
                for child in &g.parts {
                    work.spend(w.len())?;
                    if child.accepts(w, work)? == done {
                        return Ok(done);
                    }
                }
                Ok(!done)
            }
            Self::Group(g) if g.op == Op::Complement => Ok(!g.parts[0].accepts(w, work)?),
            _ => derivative::accepts(self, w, work),
        }
    }

    pub(super) fn equivalent(&self, b: &Self, work: &mut Work<'_>) -> Result<bool, Unknown> {
        work.spend(self.size() + b.size())?;
        if self == b {
            return Ok(true);
        }
        if matches!(self, Self::Empty) {
            return b.empty(work);
        }
        if matches!(b, Self::Empty) {
            return self.empty(work);
        }
        derivative::equivalent(self, b, work)
    }

    fn empty(&self, work: &mut Work<'_>) -> Result<bool, Unknown> {
        match self {
            Self::Empty => Ok(true),
            Self::Any | Self::Exact(_) | Self::Range(..) => Ok(false),
            Self::Group(g) => match g.op {
                Op::Star | Op::Optional | Op::Loop(0, _) => Ok(false),
                Op::OneOrMore | Op::Loop(..) => g.parts[0].empty(work),
                Op::Sequence | Op::Union => {
                    let done = g.op == Op::Sequence;
                    for sub in &g.parts {
                        if sub.empty(work)? == done {
                            return Ok(done);
                        }
                    }
                    Ok(!done)
                }
                Op::Inter if g.parts.len() == 2 => {
                    let mut a = Vec::new();
                    let mut b = Vec::new();
                    if g.parts[0].pattern(&mut a) && g.parts[1].pattern(&mut b) {
                        return Ok(!compatible(&a, &b, work)?);
                    }
                    Ok(self.witness(work)?.is_none())
                }
                _ => Ok(self.witness(work)?.is_none()),
            },
        }
    }

    pub(in crate::smtlib) fn witness(&self, work: &mut Work<'_>) -> Result<Option<Word>, Unknown> {
        // The least permitted number of copies of a shortest word is
        // itself a shortest witness. Never size a buffer from the index
        // before checking its product with the word length.
        if let Self::Group(g) = self
            && let Op::Loop(lo, _) = g.op
        {
            if lo == 0 {
                return Ok(Some(Word::from([])));
            }
            let Some(unit) = g.parts[0].witness(work)? else {
                return Ok(None);
            };
            if unit.is_empty() {
                return Ok(Some(unit));
            }
            let count = lo as usize;
            if count > value::MAX_WORD / unit.len() {
                return Err(limit());
            }
            work.spend(count * unit.len())?;
            return Ok(Some(unit.repeat(count).into()));
        }
        if let Self::Exact(w) = self {
            return Ok(Some(w.clone()));
        }
        derivative::witness(self, work)
    }

    fn pattern(&self, p: &mut Vec<Token>) -> bool {
        match self {
            Self::Any => {
                if !matches!(p.last(), Some(Token::Many)) {
                    p.push(Token::Many);
                }
            }
            Self::Range(a, b) => p.push(Token::One(*a, *b)),
            Self::Exact(w) => p.extend(w.iter().map(|&c| Token::One(c, c))),
            Self::Group(g) if g.op == Op::Sequence => return g.parts.iter().all(|r| r.pattern(p)),
            _ => return false,
        }
        true
    }
}

#[derive(Clone, Copy)]
enum Token {
    Many,
    One(u32, u32),
}

// Cell (i,j) asks whether some word fits both prefixes. An arbitrary
// string can be empty, or it can consume a character of the other prefix.
// Two such wildcards can drop their common trailing characters.
fn compatible(a: &[Token], b: &[Token], work: &mut Work<'_>) -> Result<bool, Unknown> {
    if b.len() > a.len() {
        return compatible(b, a, work);
    }
    let mut row = vec![false; b.len() + 1];
    row[0] = true;
    for (j, &y) in b.iter().enumerate() {
        row[j + 1] = matches!(y, Token::Many) && row[j];
    }
    for &x in a {
        work.spend(b.len() + 1)?;
        let mut previous = row[0];
        row[0] &= matches!(x, Token::Many);
        let mut possible = row[0];
        for (j, &y) in b.iter().enumerate() {
            let next = match (x, y) {
                (Token::One(l, h), Token::One(m, n)) => previous && l <= n && m <= h,
                _ => row[j] || row[j + 1],
            };
            previous = row[j + 1];
            row[j + 1] = next;
            possible |= next;
        }
        if !possible {
            return Ok(false);
        }
    }
    Ok(row[b.len()])
}

impl Language {
    /// An upper bound on the length of an accepted word, if available.
    /// A finite union needs a bound on each alternative. For an
    /// intersection, any one operand can supply a bound.
    pub(in crate::smtlib) fn max_length(&self) -> Option<u128> {
        match self {
            Self::Empty => Some(0),
            Self::Range(..) => Some(1),
            Self::Exact(w) => Some(w.len() as u128),
            Self::Any => None,
            Self::Group(g) => match g.op {
                Op::Sequence => g
                    .parts
                    .iter()
                    .try_fold(0u128, |k, r| k.checked_add(r.max_length()?)),
                Op::Union => g
                    .parts
                    .iter()
                    .try_fold(0u128, |k, r| Some(k.max(r.max_length()?))),
                Op::Inter => g.parts.iter().filter_map(Self::max_length).min(),
                Op::Loop(_, hi) => g.parts[0].max_length()?.checked_mul(u128::from(hi)),
                Op::Diff | Op::Optional => g.parts[0].max_length(),
                Op::Star | Op::OneOrMore if g.parts[0].max_length() == Some(0) => Some(0),
                _ => None,
            },
        }
    }
}
