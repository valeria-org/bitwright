//! Evaluation uses SMT-LIB character codes, including values which are not
//! Unicode scalar values. Rust byte offsets or chars would change lengths.

use super::*;
mod edits;
pub(in crate::smtlib) use edits::Word;
use std::fmt::Write;

pub(super) const MAX_WORD: usize = 4_000_000;

fn escape(s: &str) -> Option<(u32, usize)> {
    let h = s.strip_prefix("\\u")?;
    let (digits, used) = if let Some(d) = h.strip_prefix('{') {
        let n = d.bytes().take(6).take_while(u8::is_ascii_hexdigit).count();
        if !(1..=5).contains(&n) || d.as_bytes().get(n) != Some(&b'}') {
            return None;
        }
        (&d[..n], 4 + n)
    } else {
        (h.get(..4)?, 6)
    };
    if !digits.bytes().all(|u| u.is_ascii_hexdigit()) {
        return None;
    }
    let v = u32::from_str_radix(digits, 16).ok()?;
    (v <= 0x2ffff).then_some((v, used))
}

pub(in crate::smtlib) fn literal(t: &str) -> Option<Word> {
    let mut s = t.strip_prefix('"')?.strip_suffix('"')?;
    let mut word = Vec::new();
    while let Some(&first) = s.as_bytes().first() {
        if word.len() >= MAX_WORD {
            return None;
        }
        if first == b'"' {
            word.push(34);
            s = s.strip_prefix("\"\"")?;
        } else if first == b'\\'
            && let Some((code, n)) = escape(s)
        {
            word.push(code);
            s = &s[n..];
        } else {
            if !(32..=126).contains(&first) {
                return None;
            }
            word.push(first as u32);
            s = &s[1..];
        }
    }
    Some(word.into())
}

fn write_chars(s: &mut String, word: &[u32]) {
    for &c in word {
        match c {
            34 => s.push_str("\"\""),
            32..=126 if c != 92 => s.push(c as u8 as char),
            _ => {
                let _ = write!(s, "\\u{{{c:x}}}");
            }
        }
    }
}

pub(in crate::smtlib) fn quote(word: &[u32]) -> String {
    let mut s = String::from("\"");
    write_chars(&mut s, word);
    s.push('"');
    s
}

impl Value {
    pub(super) fn text(&self) -> Result<String, Error> {
        Ok(match self {
            Self::Bool(b) => b.to_string(),
            Self::Int(i) if *i < 0 => format!("(- {})", i.unsigned_abs()),
            Self::Int(i) => i.to_string(),
            Self::Str(word) => {
                let mut s = String::from("\"");
                word.visit(0..word.len(), |part| write_chars(&mut s, part));
                s.push('"');
                s
            }
            Self::Reg(r) => r.text(),
        })
    }
    pub(super) fn sort(&self) -> Sort {
        match self {
            Self::Bool(_) => Sort::Bool,
            Self::Int(_) => Sort::Int,
            Self::Str(_) => Sort::Str,
            Self::Reg(_) => Sort::Reg,
        }
    }
    pub(super) fn bool(&self) -> bool {
        let Self::Bool(b) = self else { unreachable!() };
        *b
    }
    pub(super) fn int(&self) -> i128 {
        let Self::Int(n) = self else { unreachable!() };
        *n
    }
    fn string(&self) -> &Word {
        let Self::Str(s) = self else { unreachable!() };
        s
    }
    pub(super) fn word(&self) -> &[u32] {
        self.string()
    }
    pub(super) fn language(&self) -> &regular::Language {
        let Self::Reg(r) = self else { unreachable!() };
        r
    }
    pub(super) fn equivalent(&self, other: &Self, work: &mut Work<'_>) -> Result<bool, Unknown> {
        if let (Self::Reg(a), Self::Reg(b)) = (self, other) {
            return a.equivalent(b, work);
        }
        if let (Self::Str(a), Self::Str(b)) = (self, other) {
            work.spend(a.cost())?;
            if a.shared(b) {
                return Ok(true);
            }
            work.spend(a.len().min(b.len()))?;
        }
        Ok(self == other)
    }
}

// KMP preprocessing also keeps replacement linear on overlapping needles.
pub(super) fn find(hay: &[u32], needle: &[u32]) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    let mut pos = None;
    matches(hay, needle, false, |at| {
        pos = Some(at);
        false
    });
    pos
}

/// Match a nonempty pattern. Return false from the callback to stop.
pub(super) fn matches(
    hay: &[u32],
    needle: &[u32],
    overlap: bool,
    mut emit: impl FnMut(usize) -> bool,
) {
    if needle.len() > hay.len() {
        return;
    }
    let mut failure = vec![0; needle.len()];
    let mut n = 0;
    for i in 1..needle.len() {
        while n > 0 && needle[n] != needle[i] {
            n = failure[n - 1];
        }
        if needle[n] == needle[i] {
            n += 1;
        }
        failure[i] = n;
    }
    n = 0;
    for (i, &c) in hay.iter().enumerate() {
        while n > 0 && needle[n] != c {
            n = failure[n - 1];
        }
        if needle[n] == c {
            n += 1;
        }
        if n == needle.len() {
            if !emit(i + 1 - n) {
                return;
            }
            n = if overlap { failure[n - 1] } else { 0 };
        }
    }
}

fn append(out: &mut Vec<u32>, part: &[u32], work: &mut Work<'_>) -> Result<(), Unknown> {
    if part.len() > MAX_WORD.saturating_sub(out.len()) {
        return Err(limit());
    }
    work.spend(part.len())?;
    out.extend_from_slice(part);
    Ok(())
}

fn replace(
    hay: &[u32],
    needle: &[u32],
    with: &[u32],
    all: bool,
    work: &mut Work<'_>,
) -> Result<Word, Unknown> {
    let mut out = Vec::new();
    let mut begin = 0;
    if needle.is_empty() {
        if !all {
            append(&mut out, with, work)?;
        }
    } else {
        let mut result = Ok(());
        matches(hay, needle, false, |pos| {
            result = append(&mut out, &hay[begin..pos], work)
                .and_then(|()| append(&mut out, with, work));
            begin = pos + needle.len();
            result.is_ok() && all
        });
        result?;
    }
    append(&mut out, &hay[begin..], work)?;
    Ok(out.into())
}

fn replace_regular(
    hay: &Word,
    language: &regular::Language,
    with: &[u32],
    all: bool,
    work: &mut Work<'_>,
) -> Result<Word, Unknown> {
    use regular::Language;
    if let Language::Exact(needle) = language {
        work.spend(needle.len())?;
        return replace(hay, needle, with, all, work);
    }
    // A literal or range cannot match empty here. The shortest
    // admissible run is sufficient, even when the upper bound is huge.
    if let Language::Group(g) = language
        && let Op::Loop(lo, _) = g.op
    {
        if lo == 0 && !all {
            return replace(hay, &[], with, false, work);
        }
        let count = lo.max(1) as usize;
        match &g.parts[0] {
            Language::Exact(unit) if !unit.is_empty() => {
                if count > hay.len() / unit.len() {
                    return Ok(hay.clone());
                }
                work.spend(count * unit.len())?;
                return replace(hay, &unit.repeat(count), with, all, work);
            }
            Language::Range(a, b) => {
                let mut run = 0;
                let ranges = hay.iter().enumerate().filter_map(|(i, c)| {
                    run = if (*a..=*b).contains(c) { run + 1 } else { 0 };
                    (run >= count).then(|| (i + 1 - count, i + 1))
                });
                return splice(
                    hay,
                    ranges.take(if all { usize::MAX } else { 1 }),
                    with,
                    work,
                );
            }
            _ => {}
        }
    }
    splice(hay, language.matches(hay, all, work)?, with, work)
}

fn splice(
    hay: &Word,
    ranges: impl Iterator<Item = (usize, usize)>,
    with: &[u32],
    work: &mut Work<'_>,
) -> Result<Word, Unknown> {
    let mut out = Vec::new();
    let mut begin = 0;
    for (start, end) in ranges {
        if start < begin {
            continue;
        }
        append(&mut out, &hay[begin..start], work)?;
        append(&mut out, with, work)?;
        begin = end;
    }
    if begin == 0 && out.is_empty() {
        return Ok(hay.clone());
    }
    append(&mut out, &hay[begin..], work)?;
    Ok(out.into())
}

fn substring(word: &Word, i: i128, n: i128, work: &mut Work<'_>) -> Result<Word, Unknown> {
    if i < 0 || i >= word.len() as i128 || n <= 0 {
        return Ok(Word::from([]));
    }
    let end = i.saturating_add(n).min(word.len() as i128);
    work.spend((end - i) as usize)?;
    Ok(word.slice(i as usize..end as usize))
}

impl Terms {
    pub(super) fn constant(&mut self, v: Value) -> Id {
        let sort = v.sort();
        self.make(Op::Const(v), Vec::new(), sort)
    }

    pub(super) fn order(&self, roots: &[Id], work: &mut Work<'_>) -> Result<Vec<Id>, Unknown> {
        work.spend(self.nodes.len())?;
        let mut live = vec![false; self.nodes.len()];
        for &r in roots {
            live[r] = true;
        }
        let mut order = Vec::new();
        for id in (0..self.nodes.len()).rev() {
            if live[id] {
                order.push(id);
                for &a in self[id].args.iter() {
                    live[a] = true;
                }
            }
        }
        order.reverse();
        Ok(order)
    }

    pub(super) fn evaluate(
        &self,
        roots: &[Id],
        model: &Model,
        work: &mut Work<'_>,
    ) -> Result<Vec<Value>, Unknown> {
        let order = self.order(roots, work)?;
        let mut vals = vec![Value::Bool(false); self.nodes.len()];
        for id in order {
            let node = &self[id];
            work.spend(node.args.len() + 1)?;
            vals[id] = match &node.op {
                Op::Var(i) => model[*i].clone(),
                Op::Const(v) => v.clone(),
                op => {
                    let args: Vec<_> = node.args.iter().map(|&a| &vals[a]).collect();
                    apply(op, &args, work)?
                }
            };
        }
        Ok(roots.iter().map(|&r| vals[r].clone()).collect())
    }
}

pub(in crate::smtlib) fn apply(
    op: &Op,
    a: &[&Value],
    work: &mut Work<'_>,
) -> Result<Value, Unknown> {
    use Op::*;
    use Value::*;
    let x = a[0];
    let overflow = || Unknown::Unsupported("integer outside string arithmetic range".into());
    let digit = |c: &u32| (48..=57).contains(c);
    if *op == Replace
        && x.string().len() >= 4096
        && a[1].string().len() <= x.string().len() / 8
        && let Some(s) = x
            .string()
            .replace_first(a[1].string(), a[2].string(), work)?
    {
        return Ok(Str(s));
    }
    if matches!(op, Contains | Index) {
        let start = if *op == Index { a[2].int() } else { 0 };
        if start < 0 || start > x.string().len() as i128 {
            return Ok(Int(-1));
        }
        if let Some(i) = x.string().index(a[1].string(), start as usize) {
            return Ok(if *op == Index { Int(i) } else { Bool(i >= 0) });
        }
    }
    if !matches!(op, Len | At | Substr | Ite | Concat | Eq | Distinct) {
        for t in a {
            if let Str(w) = t {
                work.spend(w.len())?;
            }
        }
    }
    Ok(match op {
        Var(_) | Const(_) => unreachable!(),
        Ite => a[if x.bool() { 1 } else { 2 }].clone(),
        Eq => {
            for t in &a[1..] {
                if !x.equivalent(t, work)? {
                    return Ok(Bool(false));
                }
            }
            Bool(true)
        }
        Distinct => {
            if matches!(x, Reg(_)) {
                for (i, t) in a.iter().enumerate() {
                    work.spend(i)?;
                    for u in &a[..i] {
                        if t.equivalent(u, work)? {
                            return Ok(Bool(false));
                        }
                    }
                }
            } else {
                #[expect(
                    clippy::mutable_key_type,
                    reason = "Word caches only the immutable character sequence used by Eq and Hash"
                )]
                let mut seen = HashSet::new();
                for &t in a {
                    if let Str(s) = t {
                        work.spend(s.len())?;
                    }
                    if !seen.insert(t) {
                        return Ok(Bool(false));
                    }
                }
            }
            Bool(true)
        }
        Not => Bool(!x.bool()),
        And => Bool(a.iter().all(|t| t.bool())),
        Or => Bool(a.iter().any(|t| t.bool())),
        Xor => Bool(a.iter().fold(false, |b, t| b ^ t.bool())),
        Implies => Bool(a[..a.len() - 1].iter().any(|t| !t.bool()) || a.last().unwrap().bool()),
        Minus if a.len() == 1 => Int(x.int().checked_neg().ok_or_else(overflow)?),
        Plus | Minus | Times => {
            let f = match op {
                Plus => i128::checked_add,
                Minus => i128::checked_sub,
                _ => i128::checked_mul,
            };
            Int(a[1..]
                .iter()
                .try_fold(x.int(), |v, t| f(v, t.int()))
                .ok_or_else(overflow)?)
        }
        Le | Ge | Lt | Gt => Bool(a.windows(2).all(|p| {
            let (m, n) = (p[0].int(), p[1].int());
            match op {
                Le => m <= n,
                Ge => m >= n,
                Lt => m < n,
                _ => m > n,
            }
        })),
        Concat => {
            let mut s = Vec::new();
            for v in a {
                append(&mut s, v.word(), work)?;
            }
            Str(s.into())
        }
        Len => Int(x.string().len() as i128),
        At => Str(substring(x.string(), a[1].int(), 1, work)?),
        Substr => Str(substring(x.string(), a[1].int(), a[2].int(), work)?),
        Contains => Bool(find(x.word(), a[1].word()).is_some()),
        Prefix => Bool(a[1].word().starts_with(x.word())),
        Suffix => Bool(a[1].word().ends_with(x.word())),
        Index => {
            let i = a[2].int();
            Int(find(&x.word()[i as usize..], a[1].word()).map_or(-1, |j| i + j as i128))
        }
        ReplaceRe | ReplaceReAll => Str(replace_regular(
            x.string(),
            a[1].language(),
            a[2].word(),
            *op == ReplaceReAll,
            work,
        )?),
        Replace | ReplaceAll => Str(replace(
            x.word(),
            a[1].word(),
            a[2].word(),
            *op == ReplaceAll,
            work,
        )?),
        Before | BeforeEq => Bool(a.windows(2).all(|p| {
            if *op == Before {
                p[0].word() < p[1].word()
            } else {
                p[0].word() <= p[1].word()
            }
        })),
        Digit => Bool(x.word().len() == 1 && digit(&x.word()[0])),
        ToCode => Int(if x.word().len() == 1 {
            x.word()[0] as i128
        } else {
            -1
        }),
        FromCode => Str(if (0..=0x2ffff).contains(&x.int()) {
            Word::from([x.int() as u32])
        } else {
            Word::from([])
        }),
        ToInt => {
            if x.word().is_empty() || !x.word().iter().all(digit) {
                Int(-1)
            } else {
                Int(x
                    .word()
                    .iter()
                    .try_fold(0i128, |v, &c| {
                        v.checked_mul(10)?.checked_add((c - 48) as i128)
                    })
                    .ok_or_else(overflow)?)
            }
        }
        FromInt => Str(if x.int() < 0 {
            Word::from([])
        } else {
            x.int().to_string().bytes().map(u32::from).collect()
        }),
        In => Bool(a[1].language().accepts(x.word(), work)?),
        ToRe | Range | Sequence | Union | Inter | Star | OneOrMore | Optional | Complement
        | Loop(..) | Diff => Reg(regular::apply(op, a, work)?),
    })
}
