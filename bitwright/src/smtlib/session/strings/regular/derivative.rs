//! Brzozowski derivatives. Each reachable node denotes the set of
//! remaining suffixes after reading a prefix. A nullable node accepts it.
use super::*;

#[derive(Clone, Hash, PartialEq, Eq)]
enum Form {
    Zero,
    One,
    All,
    Char(u32, u32),
    Seq(Vec<Id>),
    Sum(Vec<Id>),
    Both(Vec<Id>),
    Repeat(Id),
    Bounded(Id, u32, u32),
    Not(Id),
}

#[derive(Default)]
struct Machine {
    forms: Vec<Form>,
    ids: HashMap<Form, Id>,
    nullable: Vec<bool>,
    steps: HashMap<(Id, u32), Id>,
    codes: Vec<u32>,
    cost: usize,
}

const ZERO: Id = 0;
const ONE: Id = 1;
const ALL: Id = 2;

impl Machine {
    fn new() -> Result<Self, Unknown> {
        let mut m = Machine::default();
        m.codes.push(0);
        m.intern(Form::Zero)?;
        m.intern(Form::One)?;
        m.intern(Form::All)?;
        Ok(m)
    }
    fn intern(&mut self, form: Form) -> Result<Id, Unknown> {
        if let Some(&id) = self.ids.get(&form) {
            return Ok(id);
        }
        let id = self.forms.len();
        if self.cost > 1_000_000 || id >= 32_768 {
            return Err(limit());
        }
        let nullable = match &form {
            Form::One | Form::All | Form::Repeat(_) => true,
            Form::Bounded(x, lo, _) => *lo == 0 || self.nullable[*x],
            Form::Not(x) => !self.nullable[*x],
            Form::Zero => false,
            Form::Char(l, h) => {
                self.codes.push(*l);
                if *h < LAST {
                    self.codes.push(*h + 1);
                }
                false
            }
            Form::Seq(xs) | Form::Both(xs) => {
                self.cost += xs.len();
                xs.iter().all(|&x| self.nullable[x])
            }
            Form::Sum(xs) => {
                self.cost += xs.len();
                xs.iter().any(|&x| self.nullable[x])
            }
        };
        self.nullable.push(nullable);
        self.ids.insert(form.clone(), id);
        self.forms.push(form);
        Ok(id)
    }
    fn sequence(&mut self, xs: &[Id]) -> Result<Id, Unknown> {
        let mut seq = Vec::new();
        for &x in xs {
            if x == ZERO {
                return Ok(ZERO);
            }
            if x == ONE {
                continue;
            }
            match &self.forms[x] {
                Form::Seq(parts) => seq.extend(parts),
                _ => seq.push(x),
            }
            if seq.len() > 8192 {
                return Err(limit());
            }
        }
        match seq.as_slice() {
            [] => Ok(ONE),
            [id] => Ok(*id),
            _ => self.intern(Form::Seq(seq)),
        }
    }
    fn choice(&mut self, xs: &[Id], both: bool) -> Result<Id, Unknown> {
        let mut parts = Vec::new();
        let (done, skip) = if both { (ZERO, ALL) } else { (ALL, ZERO) };
        for &x in xs {
            if x == done {
                return Ok(x);
            }
            if x == skip {
                continue;
            }
            match &self.forms[x] {
                Form::Sum(p) if !both => parts.extend(p),
                Form::Both(p) if both => parts.extend(p),
                _ => parts.push(x),
            }
            if parts.len() > 8192 {
                return Err(limit());
            }
        }
        parts.sort_unstable();
        parts.dedup();
        match parts.as_slice() {
            [] => Ok(skip),
            [x] => Ok(*x),
            _ => self.intern(if both {
                Form::Both(parts)
            } else {
                Form::Sum(parts)
            }),
        }
    }
    fn negate(&mut self, x: Id) -> Result<Id, Unknown> {
        match self.forms[x] {
            Form::Zero => Ok(ALL),
            Form::All => Ok(ZERO),
            Form::Not(y) => Ok(y),
            _ => self.intern(Form::Not(x)),
        }
    }
    // A counter is one node even for the largest accepted index.
    fn bounded(&mut self, x: Id, lo: u32, hi: u32) -> Result<Id, Unknown> {
        debug_assert!(lo <= hi);
        if hi == 0 || x == ONE {
            Ok(ONE)
        } else if x == ZERO {
            Ok(if lo == 0 { ONE } else { ZERO })
        } else if x == ALL || (lo == 1 && hi == 1) {
            Ok(x)
        } else {
            self.intern(Form::Bounded(x, lo, hi))
        }
    }
    fn compile(&mut self, r: &Language, reverse: bool, work: &mut Work<'_>) -> Result<Id, Unknown> {
        work.spend(r.size())?;
        match r {
            Language::Empty => Ok(ZERO),
            Language::Any => Ok(ALL),
            Language::Range(l, h) => self.intern(Form::Char(*l, *h)),
            Language::Exact(w) => {
                if w.len() > 8192 {
                    return Err(limit());
                }
                let mut seq = w
                    .iter()
                    .map(|&c| self.intern(Form::Char(c, c)))
                    .collect::<Result<Vec<_>, _>>()?;
                if reverse {
                    seq.reverse();
                }
                self.sequence(&seq)
            }
            Language::Group(g) => {
                let mut ids = g
                    .parts
                    .iter()
                    .map(|x| self.compile(x, reverse, work))
                    .collect::<Result<Vec<_>, _>>()?;
                if reverse && g.op == Op::Sequence {
                    ids.reverse();
                }
                let x = ids[0];
                match g.op {
                    Op::Sequence => self.sequence(&ids),
                    Op::Loop(lo, hi) => self.bounded(x, lo, hi),
                    Op::Union | Op::Inter => self.choice(&ids, g.op == Op::Inter),
                    Op::Complement => self.negate(x),
                    Op::Diff => {
                        let y = self.negate(ids[1])?;
                        self.choice(&[x, y], true)
                    }
                    Op::Optional => self.choice(&[ONE, x], false),
                    Op::Star | Op::OneOrMore => {
                        let star = match self.forms[x] {
                            Form::One | Form::Zero => ONE,
                            Form::All | Form::Repeat(_) => x,
                            _ => self.intern(Form::Repeat(x))?,
                        };
                        if g.op == Op::Star {
                            Ok(star)
                        } else {
                            self.sequence(&[x, star])
                        }
                    }
                    _ => unreachable!(),
                }
            }
        }
    }
    fn step(
        &mut self,
        id: Id,
        code: u32,
        work: &mut Work<'_>,
        depth: usize,
    ) -> Result<Id, Unknown> {
        work.spend(1)?;
        if depth > 144 || self.steps.len() > 500_000 {
            return Err(limit());
        }
        if let Some(&d) = self.steps.get(&(id, code)) {
            return Ok(d);
        }
        let d = match self.forms[id].clone() {
            Form::Zero | Form::One => ZERO,
            Form::All => ALL,
            Form::Char(l, h) => {
                if (l..=h).contains(&code) {
                    ONE
                } else {
                    ZERO
                }
            }
            Form::Not(x) => {
                let y = self.step(x, code, work, depth + 1)?;
                self.negate(y)?
            }
            Form::Bounded(x, lo, hi) => {
                // For nullable x, skipping empty leading copies gives only
                // shorter powers, all included in the longest suffix power.
                let head = self.step(x, code, work, depth + 1)?;
                if head == ZERO {
                    ZERO
                } else {
                    let tail = self.bounded(x, lo.saturating_sub(1), hi - 1)?;
                    self.sequence(&[head, tail])?
                }
            }
            Form::Repeat(x) => {
                let y = self.step(x, code, work, depth + 1)?;
                self.sequence(&[y, id])?
            }
            Form::Sum(parts) | Form::Both(parts) => {
                let ds = parts
                    .iter()
                    .map(|&x| self.step(x, code, work, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                self.choice(&ds, matches!(self.forms[id], Form::Both(_)))?
            }
            Form::Seq(seq) => {
                let mut options = Vec::new();
                for (i, &x) in seq.iter().enumerate() {
                    let dx = self.step(x, code, work, depth + 1)?;
                    if dx != ZERO {
                        work.spend(seq.len() - i)?;
                        let mut suffix = seq[i..].to_vec();
                        suffix[0] = dx;
                        options.push(self.sequence(&suffix)?);
                    }
                    if !self.nullable[x] {
                        break;
                    }
                }
                self.choice(&options, false)?
            }
        };
        self.steps.insert((id, code), d);
        Ok(d)
    }
    // Every character test is a range introduced by compilation. A
    // derivative only reuses those tests. Its transitions therefore
    // depend on the interval, even when the input uses every code point.
    fn classes(&mut self, len: usize) -> impl Fn(u32) -> u32 + use<> {
        let starts = (len > self.codes.len()).then(|| self.alphabet());
        move |c| match &starts {
            Some(xs) => xs[xs.partition_point(|&x| x <= c) - 1],
            None => c,
        }
    }

    fn alphabet(&mut self) -> Vec<u32> {
        self.codes.sort_unstable();
        self.codes.dedup();
        std::mem::take(&mut self.codes)
    }
}

impl Language {
    /// A word of the language as long as `fixed`, with its known letters in place, that
    /// `taken` does not refuse. The outer `None` means that every word was refused, or that
    /// too many were, and an inner one that there is no word.
    #[expect(
        clippy::option_option,
        reason = "refused and absent are different answers"
    )]
    pub(in crate::smtlib) fn fill(
        &self,
        fixed: &[Option<u32>],
        mut taken: impl FnMut(&[u32]) -> bool,
        work: &mut Work<'_>,
    ) -> Result<Option<Option<Vec<u32>>>, Unknown> {
        const TRIES: usize = 256;
        const SPREAD: u32 = 16;
        let mut m = Machine::new()?;
        let root = m.compile(self, false, work)?;
        let starts = m.alphabet();
        // The states at each position, forwards, and then which of them can finish.
        let mut layers = vec![vec![root]];
        for &f in fixed {
            let mut next = Vec::new();
            for &s in layers.last().expect("a layer") {
                match f {
                    Some(c) => next.push(m.step(s, c, work, 0)?),
                    None => {
                        for &c in &starts {
                            next.push(m.step(s, c, work, 0)?);
                        }
                    }
                }
            }
            next.sort_unstable();
            next.dedup();
            work.spend(next.len() + 1)?;
            layers.push(next);
        }
        let mut alive: Vec<HashSet<Id>> = Vec::with_capacity(layers.len());
        let last = layers.pop().expect("a layer");
        alive.push(last.into_iter().filter(|&s| m.nullable[s]).collect());
        for (&f, layer) in fixed.iter().zip(&layers).rev() {
            let after = alive.last().expect("a layer");
            let mut here = HashSet::new();
            for &s in layer {
                let one = [f.unwrap_or(0)];
                let letters = if f.is_some() { &one[..] } else { &starts };
                for &c in letters {
                    if after.contains(&m.step(s, c, work, 0)?) {
                        here.insert(s);
                        break;
                    }
                }
            }
            alive.push(here);
        }
        alive.reverse();
        if !alive[0].contains(&root) {
            return Ok(Some(None));
        }
        // Depth first through what can finish: each entry has the letters left to try.
        let options = |m: &mut Machine, s: Id, at: usize, work: &mut Work<'_>| {
            let mut out = Vec::new();
            if let Some(c) = fixed[at] {
                out.push((c, m.step(s, c, work, 0)?));
            } else {
                for (i, &c) in starts.iter().enumerate() {
                    let end = starts.get(i + 1).map_or(LAST + 1, |&e| e);
                    let to = m.step(s, c, work, 0)?;
                    if alive[at + 1].contains(&to) {
                        // Prefer letters one can read.
                        let from = if c < 97 && 97 < end { 97 } else { c };
                        out.extend((from..end.min(from + SPREAD)).map(|c| (c, to)));
                    }
                }
                out.reverse();
            }
            Ok::<_, Unknown>(out)
        };
        let mut word = Vec::with_capacity(fixed.len());
        let mut stack = Vec::new();
        let mut state = root;
        let mut tries = 0;
        loop {
            if word.len() == fixed.len() {
                if !taken(&word) {
                    return Ok(Some(Some(word)));
                }
                tries += 1;
                if tries == TRIES {
                    return Ok(None);
                }
            } else {
                let next = options(&mut m, state, word.len(), work)?;
                stack.push(next);
            }
            loop {
                let depth = stack.len();
                let Some(top) = stack.last_mut() else {
                    return Ok(None);
                };
                word.truncate(depth - 1);
                if let Some((c, to)) = top.pop() {
                    word.push(c);
                    state = to;
                    break;
                }
                stack.pop();
            }
        }
    }

    /// Shortest matches in order of start. Only single replacement admits
    /// the empty match, which takes precedence at the very first position.
    pub(in super::super) fn matches(
        &self,
        hay: &[u32],
        all: bool,
        work: &mut Work<'_>,
    ) -> Result<impl Iterator<Item = (usize, usize)> + use<>, Unknown> {
        let mut m = Machine::new()?;
        let root = m.compile(self, true, work)?;
        let mut first = None;
        let mut ends = Vec::new();
        if !all && m.nullable[root] {
            first = Some((0, 0));
        } else if root != ZERO {
            // At the outermost power, extra copies can only lengthen
            // the match at a fixed start. If the base is nullable, its
            // first nonempty copy is enough since empty copies can pad
            // it to any required count. Keep nested bounds unchanged.
            let root = match m.forms[root] {
                Form::Bounded(x, 0..=1, _) | Form::Repeat(x) => x,
                Form::Bounded(x, _, _) if m.nullable[x] => x,
                Form::Bounded(x, lo, _) => m.bounded(x, lo, lo)?,
                _ => root,
            };
            if all {
                work.spend(hay.len())?;
                u32::try_from(hay.len()).map_err(|_| limit())?;
                ends.resize(hay.len(), 0u32);
            }
            // Scan the reversed language once, injecting a fresh start
            // before each character. Candidates stay ordered by increasing
            // end. If two enter the same derivative, extending them farther
            // left can never favor the longer one.
            let mut active = Vec::new();
            let mut next = Vec::new();
            let mut seen = Vec::new();
            let class = m.classes(hay.len());
            for (i, &code) in hay.iter().enumerate().rev() {
                let code = class(code);
                let mut found = false;
                for (id, end) in std::iter::once((root, i + 1)).chain(active.drain(..)) {
                    let step = m.step(id, code, work, 0)?;
                    if step == ZERO {
                        continue;
                    }
                    seen.resize(m.forms.len(), 0);
                    if seen[step] == i + 1 {
                        continue;
                    }
                    seen[step] = i + 1;
                    if step != ONE {
                        next.push((step, end));
                    }
                    if !found && m.nullable[step] {
                        found = true;
                        if all {
                            ends[i] = end as u32;
                        } else {
                            first = Some((i, end));
                        }
                    }
                }
                std::mem::swap(&mut active, &mut next);
            }
        }
        Ok(first.into_iter().chain(
            ends.into_iter()
                .enumerate()
                .filter_map(|(start, end)| (end != 0).then_some((start, end as usize))),
        ))
    }
}

pub(super) fn accepts(r: &Language, w: &[u32], work: &mut Work<'_>) -> Result<bool, Unknown> {
    let mut m = Machine::new()?;
    let mut at = m.compile(r, false, work)?;
    let class = m.classes(w.len());
    for &c in w {
        at = m.step(at, class(c), work, 0)?;
        if at == ZERO {
            return Ok(false);
        }
    }
    Ok(m.nullable[at])
}

pub(super) fn equivalent(a: &Language, b: &Language, work: &mut Work<'_>) -> Result<bool, Unknown> {
    let mut m = Machine::new()?;
    let start = (m.compile(a, false, work)?, m.compile(b, false, work)?);
    let alphabet = m.alphabet();
    let mut seen = HashSet::from([start]);
    let mut todo = vec![start];
    while let Some((x, y)) = todo.pop() {
        if x == y {
            continue;
        }
        if m.nullable[x] != m.nullable[y] {
            return Ok(false);
        }
        if seen.len() > 100_000 {
            return Err(limit());
        }
        for &c in &alphabet {
            let next = (m.step(x, c, work, 0)?, m.step(y, c, work, 0)?);
            if seen.insert(next) {
                todo.push(next);
            }
        }
    }
    Ok(true)
}

pub(super) fn witness(r: &Language, work: &mut Work<'_>) -> Result<Option<Word>, Unknown> {
    let mut m = Machine::new()?;
    let start = m.compile(r, false, work)?;
    let alphabet = m.alphabet();
    let mut prev = HashMap::from([(start, (start, 0u32))]);
    let mut queue = VecDeque::from([start]);
    while let Some(mut x) = queue.pop_front() {
        if m.nullable[x] {
            let mut word = Vec::new();
            while x != start {
                let (p, c) = prev[&x];
                word.push(c);
                x = p;
            }
            word.reverse();
            return Ok(Some(word.into()));
        }
        if x == ZERO {
            continue;
        }
        for &c in &alphabet {
            let next = m.step(x, c, work, 0)?;
            if let std::collections::hash_map::Entry::Vacant(e) = prev.entry(next) {
                e.insert((x, c));
                queue.push_back(next);
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn membership_and_replacement_use_the_same_interval_boundaries() {
        let mut work = Work::new(1_000_000, None);
        let excluded = Language::Range(0xd800, 0xd800);
        let other = Language::group(Op::Complement, vec![excluded], &mut work).unwrap();
        let atom =
            Language::group(Op::Inter, vec![Language::Range(0, LAST), other], &mut work).unwrap();
        let repeated = Language::group(Op::Star, vec![atom.clone()], &mut work).unwrap();
        let mut word = (0..=LAST).collect::<Vec<_>>();
        assert!(!repeated.accepts(&word, &mut work).unwrap());
        let matches = atom.matches(&word, true, &mut work).unwrap();
        assert!(matches.eq((0..word.len()).filter(|&i| i != 0xd800).map(|i| (i, i + 1))));
        word.remove(0xd800);
        assert!(repeated.accepts(&word, &mut work).unwrap());
    }

    #[test]
    fn only_the_outermost_power_can_drop_optional_copies() {
        let mut work = Work::new(100_000, None);
        let a = Language::Exact(Word::from([97]));
        let aa = Language::Exact(Word::from([97, 97]));
        let unit = Language::group(Op::Union, vec![a, aa], &mut work).unwrap();
        let long = Language::group(Op::Loop(2, u32::MAX), vec![unit], &mut work).unwrap();
        let word = vec![97; 4096];
        let matches = long.matches(&word, true, &mut work).unwrap();
        assert!(matches.eq((0..word.len() - 1).map(|i| (i, i + 2))));

        // A trailing character can force an extra copy. Restricting
        // this inner power to two copies would miss the earlier start.
        let a = Language::Exact(Word::from([97]));
        let b = Language::Exact(Word::from([98]));
        let inner = Language::group(Op::Loop(2, 3), vec![a], &mut work).unwrap();
        let followed = Language::group(Op::Sequence, vec![inner, b], &mut work).unwrap();
        let mut one = followed
            .matches(&[97, 97, 97, 98], false, &mut work)
            .unwrap();
        assert_eq!(one.next(), Some((0, 4)));
    }
}
