//! Small symbolic partitions for string operations with a few exceptional
//! values. Every split covers the unbounded domain, including the final
//! residual interval or character class. Only an explicit contradiction
//! in every case can refute the original conjunction.
use super::*;

const INF: i128 = i128::MAX / 4;

#[derive(Clone, Copy, Debug)]
struct Span {
    lo: i128,
    hi: i128,
}

const ZERO: Span = Span { lo: 0, hi: 0 };
const ONE: Span = Span { lo: 1, hi: 1 };
const NAT: Span = Span { lo: 0, hi: INF };
const INT: Span = Span { lo: -INF, hi: INF };

impl Span {
    fn exact(n: i128) -> Self {
        if n <= -INF || n >= INF {
            return INT;
        }
        Self { lo: n, hi: n }
    }
    fn value(self) -> Option<i128> {
        (self.lo == self.hi && self.lo > -INF && self.hi < INF).then_some(self.lo)
    }
    fn disjoint(self, b: Self) -> bool {
        self.hi < b.lo || b.hi < self.lo
    }
    fn plus(self, b: Self) -> Self {
        let lo = if self.lo == -INF || b.lo == -INF {
            -INF
        } else {
            (self.lo + b.lo).clamp(-INF, INF)
        };
        let hi = if self.hi == INF || b.hi == INF {
            INF
        } else {
            (self.hi + b.hi).clamp(-INF, INF)
        };
        Self { lo, hi }
    }
    fn negative(self) -> Self {
        Self {
            lo: -self.hi,
            hi: -self.lo,
        }
    }
}

#[derive(Clone)]
enum Part {
    Value(Value),
    Interval(Span),
}

struct Case<'a> {
    ranges: HashMap<Id, Span>,
    symbols: &'a [u32],
}

impl Case<'_> {
    fn span(&self, t: &Terms, v: Id) -> Span {
        if let Some(&span) = self.ranges.get(&v) {
            return span;
        }
        match t.known(v) {
            Some(Value::Str(w)) => Span::exact(w.len() as i128),
            Some(Value::Int(n)) => Span::exact(*n),
            _ => {
                if t[v].sort == Sort::Str {
                    NAT
                } else {
                    INT
                }
            }
        }
    }

    fn excludes(&self, t: &Terms, x: Id, y: Id) -> bool {
        if self.span(t, x).disjoint(self.span(t, y)) {
            return true;
        }
        for (u, v) in [(x, y), (y, x)] {
            if let Some(Value::Str(w)) = t.known(v) {
                if matches!(t[u].op, Op::Var(_))
                    && w.len() == 1
                    && self.symbols.contains(&w[0])
                    && self.ranges.contains_key(&u)
                {
                    return true;
                }
                if t[u].op == Op::FromInt && w.iter().any(|c| !(48..=57).contains(c)) {
                    return true;
                }
            }
        }
        false
    }

    fn infer(&self, t: &Terms, id: Id) -> Span {
        use Op::*;
        let n = &t[id];
        let args = &n.args;
        let v = |i: usize| self.span(t, args[i]);
        match n.op {
            Len => v(0),
            Plus | Concat => args.iter().fold(ZERO, |s, &a| s.plus(self.span(t, a))),
            Minus if args.len() == 1 => v(0).negative(),
            Minus => args[1..]
                .iter()
                .fold(v(0), |s, &a| s.plus(self.span(t, a).negative())),
            At | Substr => {
                let (s, i) = (v(0), v(1));
                let k = if n.op == At { ONE } else { v(2) };
                if i.hi < 0 || k.hi <= 0 || (s.hi < INF && i.lo >= s.hi) {
                    return ZERO;
                }
                let hi = if s.hi == INF { INF } else { s.hi - i.lo.max(0) };
                let lo = if i.lo >= 0 && i.hi < s.lo {
                    (s.lo - i.hi).min(k.lo.max(0))
                } else {
                    0
                };
                Span {
                    lo,
                    hi: hi.min(k.hi),
                }
            }
            Replace => {
                let (s, needle, with) = (v(0), v(1), v(2));
                if needle.lo > s.hi {
                    return s;
                }
                let changed = s.plus(needle.negative()).plus(with);
                let mut lo = s.lo.min(changed.lo.max(with.lo));
                if s.lo >= 1 && (needle.hi == 0 || self.excludes(t, args[0], args[1])) {
                    // Only removing the entire word could leave it empty.
                    lo = lo.max(1);
                }
                Span {
                    lo,
                    hi: s.hi.max(changed.hi),
                }
            }
            FromInt => {
                let x = v(0);
                if x.hi < 0 {
                    return ZERO;
                }
                // Integers need not fit a machine word.
                Span {
                    lo: if x.lo >= 0 { 1 } else { 0 },
                    hi: INF,
                }
            }
            FromCode => Span { lo: 0, hi: 1 },
            Index => Span {
                lo: -1,
                hi: v(0).hi,
            },
            Ite => Span {
                lo: v(1).lo.min(v(2).lo),
                hi: v(1).hi.max(v(2).hi),
            },
            _ => self.span(t, id),
        }
    }

    // A replacement in a source longer than the target cannot
    // equal (or fit inside) the target when the insert is at least
    // as long, except by consuming the source and yielding the target.
    fn exact_edit(&self, t: &mut Terms, target: Id, edit: Id) -> Option<Id> {
        if t[edit].op != Op::Replace {
            return None;
        }
        let (source, needle, insert) = (t[edit].args[0], t[edit].args[1], t[edit].args[2]);
        let limit = self.span(t, target).hi;
        if self.span(t, source).lo <= limit || self.span(t, insert).lo < limit {
            return None;
        }
        let whole = t.equal(source, needle);
        let same = t.equal(insert, target);
        Some(t.make(Op::And, vec![whole, same], Sort::Bool))
    }

    fn local(&mut self, t: &mut Terms, id: Id) -> Id {
        use Op::*;
        let op = t[id].op.clone();
        let a = t[id].args.clone();
        if a.is_empty() {
            return id;
        }
        let shape = self.infer(t, id);
        if t[id].sort == Sort::Str && shape.hi == 0 {
            return t.empty();
        }
        if t[id].sort == Sort::Int
            && let Some(n) = shape.value()
        {
            return t.integer(n);
        }
        self.ranges.insert(id, shape);
        let x = a[0];
        let y = a.get(1).copied().unwrap_or(x);
        let z = a.get(2).copied().unwrap_or(x);
        let (sx, sy, sz) = (self.span(t, x), self.span(t, y), self.span(t, z));
        match op {
            Eq if a.len() == 2
                && matches!(t[x].sort, Sort::Int | Sort::Str)
                && self.excludes(t, x, y) =>
            {
                return t.boolean(false);
            }
            Eq if a.len() == 2 && t[x].sort == Sort::Str => {
                if let Some(eq) = self
                    .exact_edit(t, x, y)
                    .or_else(|| self.exact_edit(t, y, x))
                {
                    return eq;
                }
            }
            Contains | Prefix | Suffix => {
                let (s, sub) = if op == Contains { (x, y) } else { (y, x) };
                let (big, small) = (self.span(t, s), self.span(t, sub));
                if t[sub].op == Replace && t[sub].args[2] == s {
                    let (u, v) = (t[sub].args[0], t[sub].args[1]);
                    if self.span(t, u).lo > self.span(t, v).hi {
                        // A proper match leaves at least one character
                        // in addition to the entire target.
                        let hit = t.make(Contains, vec![u, v], Sort::Bool);
                        let miss = t.make(Not, vec![hit], Sort::Bool);
                        let words = if op == Contains {
                            vec![s, u]
                        } else {
                            vec![u, s]
                        };
                        let before = t.make(op, words, Sort::Bool);
                        return t.make(And, vec![miss, before], Sort::Bool);
                    }
                }
                if small.lo > big.hi {
                    return t.boolean(false);
                }
                if t[s].op == Concat && matches!(op, Prefix | Suffix) && small.hi <= 1 {
                    let edge = if op == Prefix {
                        t[s].args[0]
                    } else {
                        *t[s].args.last().unwrap()
                    };
                    if self.span(t, edge).lo >= 1 {
                        return t.make(op, vec![sub, edge], Sort::Bool);
                    }
                }
                for (edit, orig, is_larger) in [(s, sub, true), (sub, s, false)] {
                    if t[edit].op == Replace && t[edit].args[0] == orig {
                        let a = self.span(t, t[edit].args[1]);
                        let b = self.span(t, t[edit].args[2]);
                        if (is_larger && b.hi <= a.lo) || (!is_larger && b.lo >= a.hi) {
                            return t.equal(orig, edit);
                        }
                    }
                }
                if small.lo == big.hi && big.hi < INF {
                    return t.equal(s, sub);
                }
                if t[s].op == FromInt
                    && let Some(Value::Str(w)) = t.known(sub)
                    && w.iter().any(|c| !(48..=57).contains(c))
                {
                    return t.boolean(false);
                }
            }
            Index => {
                if sz.hi < 0 || sz.lo > sx.hi || sy.lo > sx.hi || (x == y && sz.lo > 0) {
                    return t.integer(-1);
                }
                if self.excludes(t, x, y) && sy.lo == sx.hi {
                    return t.integer(-1);
                }
                if sy.hi == 0 && sz.lo >= 0 && sz.hi <= sx.lo && sz.hi < INF {
                    return z;
                }
            }
            Replace | ReplaceAll => {
                if op == Replace
                    && let Some(matches) = self.exact_edit(t, x, y)
                {
                    return t.make(Ite, vec![matches, z, x], Sort::Str);
                }
                if sx.hi < sy.lo || (sx.hi == sy.lo && self.excludes(t, x, y)) {
                    return x;
                }
                if sx.hi == sy.lo && x == z && sx.hi < INF {
                    return x;
                }
            }
            At | Substr => {
                // A positive integer v has at most v decimal digits.
                if t[x].op == FromInt && t[x].args[0] == y && sy.lo >= 1 {
                    return t.empty();
                }
                if t[y].op == Index && self.span(t, t[y].args[2]).lo >= sx.hi && sx.hi < INF {
                    return t.empty();
                }
                if sy.value() == Some(0) {
                    if (op == At || sz.lo >= 1) && sx.hi <= 1 {
                        return x;
                    }
                    if op == Substr && sz.lo >= sx.hi && sx.hi < INF {
                        return x;
                    }
                }
                if op == Substr && sz.value() == Some(1) {
                    return t.make(At, vec![x, y], Sort::Str);
                }
            }
            _ => {}
        }
        id
    }
}

impl Terms {
    pub(super) fn case_conflict(
        &mut self,
        roots: &[Id],
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        if self.nodes.len() > 256 {
            return Ok(false);
        }
        let live = self.order(roots, work)?;
        let mut alphabet = Vec::new();
        let mut variables = Vec::new();
        // Equality, concatenation and positional edits commute with
        // every permutation of the alphabet fixing all literal letters.
        // For such terms we can distinguish all equality patterns among
        // the one-letter variables using at most one fresh name per
        // variable. The longer words remain unrestricted. Keep the
        // residual class for operations that can observe a letter's code.
        let mut equivariant = true;
        let mut letters = Vec::new();
        for v in live {
            use Op::*;
            match &self[v].op {
                Var(_) => variables.push(v),
                Const(Value::Str(w)) => {
                    if w.len() == 1 && !alphabet.contains(&w[0]) {
                        alphabet.push(w[0]);
                    }
                    if w.len() > 32 {
                        equivariant = false;
                    } else if equivariant {
                        for &c in w.iter() {
                            if !letters.contains(&c) {
                                letters.push(c);
                            }
                            if letters.len() > 8 {
                                equivariant = false;
                                break;
                            }
                        }
                    }
                }
                Const(Value::Bool(_) | Value::Int(_))
                | Ite
                | Eq
                | Distinct
                | Not
                | And
                | Or
                | Xor
                | Implies
                | Plus
                | Minus
                | Times
                | Le
                | Lt
                | Ge
                | Gt
                | Concat
                | Len
                | At
                | Substr
                | Contains
                | Prefix
                | Suffix
                | Index
                | Replace
                | ReplaceAll => {}
                _ => equivariant = false,
            }
        }
        if variables.len() > 6 || alphabet.len() > 8 {
            return Ok(false);
        }
        let names = variables
            .iter()
            .filter(|&&v| self[v].sort == Sort::Str)
            .count();
        let rename = equivariant && (2..=3).contains(&names) && letters.len() + names <= 6;
        if rename {
            alphabet = letters;
            for _ in 0..names {
                let c = (0..).find(|c| !alphabet.contains(c)).unwrap();
                alphabet.push(c);
            }
        }
        let mut parts = Vec::new();
        let mut count = 1;
        for &v in &variables {
            let mut domain = vec![];
            match self[v].sort {
                Sort::Str => {
                    domain.push(Part::Value(Value::Str(Word::from([]))));
                    for &c in &alphabet {
                        domain.push(Part::Value(Value::Str(Word::from([c]))));
                    }
                    if !rename {
                        domain.push(Part::Interval(ONE));
                    }
                    domain.push(Part::Interval(Span { lo: 2, hi: INF }));
                }
                Sort::Int => {
                    domain.push(Part::Interval(Span { lo: -INF, hi: -1 }));
                    domain.push(Part::Value(Value::Int(0)));
                    domain.push(Part::Value(Value::Int(1)));
                    domain.push(Part::Interval(Span { lo: 2, hi: INF }));
                }
                Sort::Bool => {
                    for b in [false, true] {
                        domain.push(Part::Value(Value::Bool(b)));
                    }
                }
                _ => return Ok(false),
            }
            count *= domain.len();
            if count > 512 {
                return Ok(false);
            }
            parts.push(domain);
        }
        let mark = self.nodes.len();
        for mut k in 0..count {
            let mut case = Case {
                ranges: HashMap::new(),
                symbols: &alphabet,
            };
            let mut fixed = HashMap::new();
            for (&v, part) in variables.iter().zip(&parts) {
                match &part[k % part.len()] {
                    Part::Value(value) => {
                        fixed.insert(v, self.constant(value.clone()));
                    }
                    Part::Interval(span) => {
                        case.ranges.insert(v, *span);
                    }
                }
                k /= part.len();
            }
            let mut goals = roots.to_vec();
            for _ in 0..6 {
                let mut ids = vec![0; self.nodes.len()];
                for id in self.order(&goals, work)? {
                    let n = &self[id];
                    work.spend(n.args.len() + 1)?;
                    ids[id] = if n.args.is_empty() {
                        fixed.get(&id).copied().unwrap_or(id)
                    } else {
                        let args = n.args.iter().map(|&v| ids[v]).collect();
                        let new = self.reduce(n.op.clone(), args, n.sort, work)?;
                        case.local(self, new)
                    };
                }
                let next = goals.iter().map(|&v| ids[v]).collect::<Vec<_>>();
                if goals == next {
                    break;
                }
                goals = next;
            }
            let rejected = goals
                .iter()
                .any(|&v| self.known(v) == Some(&Value::Bool(false)));
            self.truncate(mark);
            if !rejected {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
