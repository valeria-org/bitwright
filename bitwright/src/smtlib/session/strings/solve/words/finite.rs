//! Complete a small product of finite regular domains. A language only
//! supplies an upper bound on the alphabet. Every concrete code point in
//! that bound must be tried, even when regex derivatives group them.
use super::*;

const LIMIT: usize = 2048;
const LETTERS: usize = 16;

fn alphabet(r: &Language, letters: &mut Vec<u32>, work: &mut Work<'_>) -> Result<bool, Unknown> {
    work.spend(1)?;
    let add = |c| {
        if !letters.contains(&c) {
            letters.push(c);
        }
        letters.len() <= LETTERS
    };
    Ok(match r {
        Language::Empty => true,
        Language::Any => false,
        Language::Exact(s) => s.len() <= LETTERS && s.iter().copied().all(add),
        Language::Range(a, b) => (*a..=*b).all(add),
        Language::Group(g) if g.op == Op::Inter => {
            // Every intersection is a subset of each of its operands.
            let mark = letters.len();
            for part in &g.parts {
                if alphabet(part, letters, work)? {
                    return Ok(true);
                }
                letters.truncate(mark);
            }
            false
        }
        Language::Group(g) => {
            let parts = match g.op {
                Op::Diff => &g.parts[..1],
                Op::Sequence
                | Op::Union
                | Op::Star
                | Op::Loop(..)
                | Op::OneOrMore
                | Op::Optional => &g.parts[..],
                _ => return Ok(false),
            };
            for sub in parts {
                if !alphabet(sub, letters, work)? {
                    return Ok(false);
                }
            }
            true
        }
    })
}

pub(super) fn check(p: &mut Problem<'_, '_>, ranges: &[Length]) -> Result<Verdict, Unknown> {
    if ranges.len() > 8 || p.terms.nodes.len() > 256 || p.facts.predicates.iter().all(Vec::is_empty)
    {
        return Ok(Verdict::Open);
    }
    let mut vars = Vec::new();
    let mut total = 1;
    for (i, r) in ranges.iter().enumerate() {
        if p.facts.fixed[i].is_some() {
            continue;
        }
        if !matches!(p.model[i], Value::Str(_)) {
            return Ok(Verdict::Open);
        }
        let Some(max) = r.max.filter(|&n| n <= 8) else {
            return Ok(Verdict::Open);
        };
        let mut letters = Vec::new();
        if max != 0 {
            let mut found = false;
            for lang in &p.facts.predicates[i] {
                letters.clear();
                if alphabet(lang, &mut letters, p.work)? {
                    found = true;
                    break;
                }
            }
            if !found {
                return Ok(Verdict::Open);
            }
        }
        // An empty alphabet only admits the empty word. In this case
        // exponent zero contributes one candidate and all others zero.
        let mut words = Vec::new();
        for n in r.min..=max {
            let choices = letters.len().saturating_pow(n as u32);
            if choices.saturating_add(words.len()) > LIMIT / total {
                return Ok(Verdict::Open);
            }
            p.work.spend(choices * (n as usize + 1))?;
            for mut k in 0..choices {
                let word = (0..n)
                    .map(|_| {
                        let c = letters[k % letters.len()];
                        k /= letters.len();
                        c
                    })
                    .collect();
                words.push(Value::Str(word));
            }
        }
        if words.is_empty() {
            return Ok(Verdict::Conflict);
        }
        total *= words.len();
        vars.push((i, words));
    }
    for mut k in 0..total {
        for (i, words) in &vars {
            p.model[*i] = words[k % words.len()].clone();
            k /= words.len();
        }
        if p.check()? {
            return Ok(Verdict::Witness);
        }
    }
    Ok(Verdict::Conflict)
}
