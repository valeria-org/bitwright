//! Equalities valid for all assignments. A rule only shortens a term or
//! puts its arguments into a canonical order. Constant folding uses the
//! model evaluator, including its integer and allocation checks.
use super::*;

impl Terms {
    pub(super) fn simplify(
        &mut self,
        mut roots: Vec<Id>,
        work: &mut Work<'_>,
    ) -> Result<Vec<Id>, Unknown> {
        for _ in 0..8 {
            let order = self.order(&roots, work)?;
            let mut ids = vec![0; self.nodes.len()];
            for id in order {
                let node = &self[id];
                let op = node.op.clone();
                let sort = node.sort;
                let args: Vec<_> = node.args.iter().map(|&i| ids[i]).collect();
                work.spend(args.len() + 1)?;
                ids[id] = if args.is_empty() {
                    id
                } else {
                    self.reduce(op, args, sort, work)?
                };
            }
            let mut changed = false;
            for r in &mut roots {
                changed |= *r != ids[*r];
                *r = ids[*r];
            }
            if !changed {
                break;
            }
        }
        Ok(roots)
    }

    pub(super) fn known(&self, id: Id) -> Option<&Value> {
        if let Op::Const(v) = &self[id].op {
            Some(v)
        } else {
            None
        }
    }
    pub(super) fn nil(&self, id: Id) -> bool {
        matches!(self.known(id),Some(Value::Str(s)) if s.is_empty())
    }
    pub(super) fn num(&self, id: Id) -> Option<i128> {
        match self.known(id) {
            Some(Value::Int(i)) => Some(*i),
            _ => None,
        }
    }
    pub(super) fn empty(&mut self) -> Id {
        self.constant(Value::Str(Word::from([])))
    }
    pub(super) fn boolean(&mut self, b: bool) -> Id {
        self.constant(Value::Bool(b))
    }
    pub(super) fn integer(&mut self, i: i128) -> Id {
        self.constant(Value::Int(i))
    }
    pub(super) fn equal(&mut self, a: Id, b: Id) -> Id {
        self.make(Op::Eq, vec![a.min(b), a.max(b)], Sort::Bool)
    }
    pub(super) fn single(&self, id: Id) -> bool {
        matches!(self.known(id),Some(Value::Str(s)) if s.len()==1)
    }
    pub(super) fn at_most_one(&self, id: Id) -> bool {
        match self[id].op {
            Op::At | Op::FromCode => true,
            Op::Substr => self.num(self[id].args[2]).is_some_and(|n| n <= 1),
            _ => self.nil(id) || self.single(id),
        }
    }

    fn join(&mut self, parts: &[Id]) -> Id {
        match parts {
            [] => self.empty(),
            [a] => *a,
            _ => self.make(Op::Concat, parts.to_vec(), Sort::Str),
        }
    }

    fn pieces(&self, x: Id) -> Vec<Id> {
        if self[x].op == Op::Concat {
            self[x].args.to_vec()
        } else {
            vec![x]
        }
    }

    // Cancel common symbols in the free monoid. The remaining factors
    // are allowed to be empty, including both remainders.
    fn cancel(&mut self, x: Id, y: Id, work: &mut Work<'_>) -> Result<Option<Id>, Unknown> {
        if self[x].op != Op::Concat && self[y].op != Op::Concat {
            return Ok(None);
        }
        work.spend(self[x].args.len() + self[y].args.len())?;
        let (u, v) = (self.pieces(x), self.pieces(y));
        let p = u.iter().zip(&v).take_while(|(a, b)| a == b).count();
        let (u, v) = (&u[p..], &v[p..]);
        let s = u
            .iter()
            .rev()
            .zip(v.iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        if p == 0 && s == 0 {
            return Ok(None);
        }
        let u = self.join(&u[..u.len() - s]);
        let v = self.join(&v[..v.len() - s]);
        Ok(Some(self.equal(u, v)))
    }

    // A one-character match lies entirely in one component. For first
    // replacement, later repetitions of a previously examined component
    // can never contain the first occurrence.
    fn trim_replacement(
        &mut self,
        x: Id,
        y: Id,
        z: Id,
        work: &mut Work<'_>,
    ) -> Result<Option<Id>, Unknown> {
        let parts = &self[x].args;
        work.spend(parts.len())?;
        let mut seen = HashSet::new();
        let mut keep = None;
        let mut last = 0;
        for (i, &p) in parts.iter().enumerate() {
            if !seen.insert(p) {
                continue;
            }
            if let Some(Value::Str(w)) = self.known(p) {
                work.spend(w.len())?;
                if !w.contains(&self.known(y).unwrap().word()[0]) {
                    continue;
                }
            }
            keep.get_or_insert(i);
            last = i;
        }
        let Some(first) = keep else {
            return Ok(Some(x));
        };
        if first == 0 && last + 1 == parts.len() {
            return Ok(None);
        }
        let mut parts = parts.to_vec();
        let inner = self.join(&parts[first..=last]);
        let edit = self.make(Op::Replace, vec![inner, y, z], Sort::Str);
        parts.splice(first..=last, [edit]);
        Ok(Some(self.join(&parts)))
    }

    // Removing the first occurrence of c leaves a suffix if and
    // only if c was absent or at the very beginning.
    fn absent_or_first(&mut self, word: Id, c: Id) -> Id {
        let any = self.make(Op::Contains, vec![word, c], Sort::Bool);
        let none = self.make(Op::Not, vec![any], Sort::Bool);
        let first = self.make(Op::Prefix, vec![c, word], Sort::Bool);
        self.make(Op::Or, vec![none, first], Sort::Bool)
    }

    fn lookup_word(&mut self, idx: Id, word: Id) -> Id {
        let end = self.integer(-1);
        let missing = self.equal(idx, end);
        let empty = self.empty();
        self.make(Op::Ite, vec![missing, empty, word], Sort::Str)
    }

    pub(super) fn reduce(
        &mut self,
        op: Op,
        mut a: Vec<Id>,
        sort: Sort,
        work: &mut Work<'_>,
    ) -> Result<Id, Unknown> {
        use Op::*;
        if let Some(args) = a.iter().map(|&i| self.known(i)).collect::<Option<Vec<_>>>() {
            let v = value::apply(&op, &args, work)?;
            // Interning hashes the full sequence, including any shared edits.
            if let Value::Str(s) = &v
                && s.edited()
            {
                work.spend(s.len())?;
            }
            return Ok(self.constant(v));
        }
        let x = a[0];
        let y = a.get(1).copied().unwrap_or(x);
        let z = a.get(2).copied().unwrap_or(x);
        match op {
            Eq if a.iter().all(|&b| b == x) => return Ok(self.boolean(true)),
            Eq if a.len() == 2 => {
                a.sort_unstable();
                if self[x].sort == Sort::Str
                    && let Some(short) = self.cancel(x, y, work)?
                {
                    return Ok(short);
                }
                for (u, v) in [(x, y), (y, x)] {
                    if self.single(u) && self[v].op == At && self.num(self[v].args[1]) == Some(0) {
                        return Ok(self.make(Prefix, vec![u, self[v].args[0]], Sort::Bool));
                    }
                    if matches!(self[v].op, At | Substr) && self[v].args[0] == u {
                        let start = self[v].args[1];
                        if self.num(start).is_some_and(|n| n != 0)
                            || (self[v].op == Substr && self[v].args[2] == start)
                        {
                            let empty = self.empty();
                            return Ok(self.equal(u, empty));
                        }
                    }
                    if self[v].op == Replace
                        && self.single(u)
                        && self[v].args[1] == u
                        && self.nil(self[v].args[2])
                    {
                        // Deleting one c leaves just c precisely on cc.
                        let doubled = self.join(&[u, u]);
                        return Ok(self.equal(self[v].args[0], doubled));
                    }
                    if self[v].op == Replace
                        && self[v].args[1] == u
                        && self[v].args[0] == self[v].args[2]
                    {
                        // Replacing a factor by the whole word preserves
                        // or increases length, with equality only if the
                        // result is unchanged.
                        return Ok(self.equal(u, self[v].args[0]));
                    }
                    if self[v].op == Replace && self[v].args[0] == u {
                        // If a first occurrence exists, cancellation leaves
                        // just the equality of the old and new substrings.
                        let (needle, with) = (self[v].args[1], self[v].args[2]);
                        let same = self.equal(needle, with);
                        let occurs = self.make(Contains, vec![u, needle], Sort::Bool);
                        let absent = self.make(Not, vec![occurs], Sort::Bool);
                        return Ok(self.make(Or, vec![same, absent], Sort::Bool));
                    }
                    if let Some(Value::Bool(b)) = self.known(u) {
                        return Ok(if *b {
                            v
                        } else {
                            self.make(Not, vec![v], Sort::Bool)
                        });
                    }
                    if self.nil(u) && self[v].op == Concat {
                        let args = self[v].args.clone();
                        let eqs = args.iter().map(|&s| self.equal(u, s)).collect();
                        return Ok(self.make(And, eqs, Sort::Bool));
                    }
                }
            }
            Distinct => {
                a.sort_unstable();
                if a.windows(2).any(|p| p[0] == p[1]) {
                    return Ok(self.boolean(false));
                }
                if a.len() == 2 {
                    let eq = self.equal(x, y);
                    return Ok(self.make(Not, vec![eq], Sort::Bool));
                }
            }
            Ite => {
                if y == z {
                    return Ok(y);
                }
                if self[x].op == Eq && self[x].args.contains(&y) {
                    // Every operand of a true equality has the same value.
                    work.spend(self[x].args.len())?;
                    a[1] = self[x].args[0];
                }
                if let Some(Value::Bool(b)) = self.known(x) {
                    return Ok(if *b { y } else { z });
                }
            }
            Not if self[x].op == Not => return Ok(self[x].args[0]),
            And | Or => {
                let done = op == Or;
                a.sort_unstable();
                a.dedup();
                if a.iter().any(|&v| self.known(v) == Some(&Value::Bool(done))) {
                    return Ok(self.boolean(done));
                }
                a.retain(|&v| self.known(v).is_none());
                for &v in &a {
                    if self[v].op != Not {
                        continue;
                    }
                    let inner = self[v].args[0];
                    if a.binary_search(&inner).is_ok() {
                        return Ok(self.boolean(done));
                    }
                    // x or not(x and y), and the Boolean dual.
                    if matches!((&op, &self[inner].op), (And, Or) | (Or, And))
                        && self[inner].args.len() <= 16
                        && self[inner].args.iter().any(|w| a.binary_search(w).is_ok())
                    {
                        return Ok(self.boolean(done));
                    }
                }
                if a.is_empty() {
                    return Ok(self.boolean(!done));
                }
                if a.len() == 1 {
                    return Ok(a[0]);
                }
            }
            Plus | Times => {
                if op == Times && a.iter().any(|&i| self.num(i) == Some(0)) {
                    return Ok(self.integer(0));
                }
                let unit = if op == Plus { 0 } else { 1 };
                a.retain(|&i| self.num(i) != Some(unit));
                if a.is_empty() {
                    return Ok(self.integer(unit));
                }
                if a.len() == 1 {
                    return Ok(a[0]);
                }
                a.sort_unstable();
            }
            Minus if a.len() == 2 && x == y => return Ok(self.integer(0)),
            Minus if a.len() == 2 && self.num(y) == Some(0) => return Ok(x),
            Le | Ge | Lt | Gt | Before | BeforeEq if a.iter().all(|&i| i == x) => {
                return Ok(self.boolean(matches!(op, Le | Ge | BeforeEq)));
            }
            Concat => {
                // Bound expansion on shared subexpressions (x ++ x).
                if a.len() <= 32
                    && a.iter().any(|&v| self[v].op == Concat)
                    && a.iter()
                        .map(|&v| {
                            if self[v].op == Concat {
                                self[v].args.len()
                            } else {
                                1
                            }
                        })
                        .sum::<usize>()
                        <= 32
                {
                    a = a.into_iter().flat_map(|v| self.pieces(v)).collect();
                }
                a.retain(|&i| !self.nil(i));
                if a.is_empty() {
                    return Ok(self.empty());
                }
                if a.len() == 1 {
                    return Ok(a[0]);
                }
            }
            At | Substr => {
                // At a successful search for a single character, the
                // character is known. A failed search is out of range.
                if op == At
                    && self[y].op == Index
                    && self[y].args[0] == x
                    && self.single(self[y].args[1])
                {
                    return Ok(self.lookup_word(y, self[y].args[1]));
                }
                if op == Substr {
                    if self[z].op == Index
                        && self[z].args[1] == x
                        && self.num(y) == Some(0)
                        && let Some(Value::Str(s)) = self.known(x)
                        && self
                            .num(self[z].args[2])
                            .is_some_and(|p| p >= s.len() as i128)
                    {
                        return Ok(self.lookup_word(z, x));
                    }
                    if let Some(Value::Str(w)) = self.known(x)
                        && let Some(n) = self.num(y)
                        && n > 0
                    {
                        if n >= w.len() as i128 {
                            return Ok(self.empty());
                        }
                        work.spend(w.len())?;
                        let rest = self.constant(Value::Str(Word::from(w[n as usize..].to_vec())));
                        let zero = self.integer(0);
                        return Ok(self.make(Substr, vec![rest, zero, z], Sort::Str));
                    }
                    // Slicing a prefix cannot extend beyond its end.
                    if self[x].op == Substr
                        && self.num(self[x].args[1]) == Some(0)
                        && self[x].args[2] == z
                    {
                        let rest = self.make(Minus, vec![z, y], Sort::Int);
                        return Ok(self.make(Substr, vec![self[x].args[0], y, rest], Sort::Str));
                    }
                    // With start == length, any nonempty slice starts
                    // strictly after the leading single character.
                    if y == z && self[x].op == Concat && self.single(self[x].args[0]) {
                        let rest = self.join(&self[x].args.clone()[1..]);
                        let one = self.integer(1);
                        let offset = self.make(Minus, vec![y, one], Sort::Int);
                        return Ok(self.make(Substr, vec![rest, offset, z], Sort::Str));
                    }
                }
                // Looking up the empty word returns the start or -1.
                // Both starts yield an empty slice outside the source.
                if self[y].op == Index && self.nil(self[y].args[1]) {
                    let start = self[y].args[2];
                    if self[y].args[0] == x {
                        a[1] = start;
                        return Ok(self.make(op, a, Sort::Str));
                    }
                    if op == Substr && start == z {
                        return Ok(self.make(Substr, vec![x, z, y], Sort::Str));
                    }
                }
                if op == Substr
                    && self[z].op == Index
                    && self.nil(self[z].args[1])
                    && self[z].args[0] == x
                    && self[z].args[2] == y
                {
                    return Ok(self.make(Substr, vec![x, y, y], Sort::Str));
                }
                if self.num(y) == Some(0) {
                    if self[x].op == Replace {
                        let (s, u, v) = (self[x].args[0], self[x].args[1], self[x].args[2]);
                        if op == At && s == v {
                            return Ok(self.make(At, vec![s, y], Sort::Str));
                        }
                        if self.single(u) && self.single(v) {
                            a[0] = s;
                            let prefix = self.make(op, a, Sort::Str);
                            return Ok(self.make(Replace, vec![prefix, u, v], Sort::Str));
                        }
                    }
                    if op == At && self[x].op == Concat {
                        let head = self[x].args[0];
                        work.spend(self[x].args.len())?;
                        if self[x].args.iter().all(|&v| v == head) {
                            return Ok(self.make(At, vec![head, y], Sort::Str));
                        }
                    }
                }
                if self[x].op == Substr && self[x].args[2] == y {
                    return Ok(self.empty());
                }
                if self.nil(x)
                    || self.num(y).is_some_and(|n| n < 0)
                    || (self[y].op == Len && self[y].args[0] == x)
                {
                    return Ok(self.empty());
                }
                if op == Substr && self.num(z).is_some_and(|n| n <= 0) {
                    return Ok(self.empty());
                }
                if op == Substr && self.num(y) == Some(0) {
                    if self[x].op == Substr && self[x].args[2] == z {
                        return Ok(x);
                    }
                    if self[x].op == At {
                        let head =
                            self.make(Substr, vec![self[x].args[0], self[x].args[1], z], Sort::Str);
                        return Ok(self.make(At, vec![head, y], Sort::Str));
                    }
                }
                if self[x].op == Concat
                    && let Some(n) = self.num(y)
                    && n >= 0
                {
                    let parts = &self[x].args;
                    if let Some(Value::Str(prefix)) = self.known(parts[0]) {
                        let len = prefix.len() as i128;
                        if n >= len {
                            work.spend(parts.len())?;
                            let rest = self.join(&parts.clone()[1..]);
                            a[0] = rest;
                            a[1] = self.integer(n - len);
                            return Ok(self.make(op, a, Sort::Str));
                        }
                        if op == At || self.num(z).is_some_and(|k| k <= len - n) {
                            a[0] = parts[0];
                            return Ok(self.make(op, a, Sort::Str));
                        }
                    }
                }
                if self.num(y) == Some(0)
                    && self.at_most_one(x)
                    && (op == At || self.num(z).is_some_and(|n| n >= 1))
                {
                    return Ok(x);
                }
                if op == Substr
                    && self.num(y) == Some(0)
                    && self[z].op == Len
                    && self[z].args[0] == x
                {
                    return Ok(x);
                }
                if op == Substr && self.num(z) == Some(1) {
                    return Ok(self.make(At, vec![x, y], Sort::Str));
                }
            }
            Contains | Prefix | Suffix => {
                let (s, t) = if op == Contains { (x, y) } else { (y, x) };
                if self.nil(t) || s == t {
                    return Ok(self.boolean(true));
                }
                if op != Contains
                    && let Some(Value::Str(w)) = self.known(s)
                    && w.len() <= 256
                    && w.iter().all(|c| Some(c) == w.first())
                {
                    return Ok(self.make(Contains, vec![s, t], Sort::Bool));
                }
                if self[t].op == Replace {
                    let (hay, needle, with) = (self[t].args[0], self[t].args[1], self[t].args[2]);
                    if op == Suffix && self.nil(with) && self.single(needle) && s == hay {
                        return Ok(self.absent_or_first(s, needle));
                    }
                    if op == Contains && self.single(s) && self.single(needle) && self.nil(with) {
                        // For the result to fit inside one character, the
                        // input can only be a prefix of cd or dc.
                        let cd = self.join(&[s, needle]);
                        let dc = self.join(&[needle, s]);
                        let left = self.make(Prefix, vec![hay, cd], Sort::Bool);
                        if cd == dc {
                            return Ok(left);
                        }
                        let right = self.make(Prefix, vec![hay, dc], Sort::Bool);
                        return Ok(self.make(Or, vec![left, right], Sort::Bool));
                    }
                    if with == hay && s == needle {
                        // A proper factor cannot contain the whole word,
                        // even after that factor is replaced by the word.
                        let args = if op == Contains {
                            vec![s, hay]
                        } else {
                            vec![hay, s]
                        };
                        return Ok(self.make(op, args, Sort::Bool));
                    }
                    if s == hay && (with == hay || self.single(with) && self.at_most_one(needle)) {
                        return Ok(self.equal(s, t));
                    }
                }
                if self[t].op == Concat {
                    work.spend(self[t].args.len())?;
                    if self[t].args.contains(&s) {
                        return Ok(self.equal(s, t));
                    }
                }
                if self[s].op == Replace {
                    let (hay, needle, with) = (self[s].args[0], self[s].args[1], self[s].args[2]);
                    if op == Contains && t == with {
                        let left = self.make(Contains, vec![hay, needle], Sort::Bool);
                        let right = self.make(Contains, vec![hay, with], Sort::Bool);
                        return Ok(self.make(Or, vec![left, right], Sort::Bool));
                    }
                    if self.single(t) && self.single(needle) {
                        if op == Prefix && t == with {
                            let left = self.make(Prefix, vec![needle, hay], Sort::Bool);
                            let right = self.make(Prefix, vec![with, hay], Sort::Bool);
                            return Ok(self.make(Or, vec![left, right], Sort::Bool));
                        }
                        if op == Prefix && t == needle && self.nil(with) {
                            let twice = self.join(&[t, t]);
                            return Ok(self.make(Prefix, vec![twice, hay], Sort::Bool));
                        }
                    }
                    if op == Contains && self.single(t) && self.single(with) && with != t {
                        let empty = self.empty();
                        let erased = self.make(Replace, vec![hay, needle, empty], Sort::Str);
                        return Ok(self.make(Contains, vec![erased, t], Sort::Bool));
                    }
                    if op == Suffix
                        && self.single(t)
                        && t == needle
                        && self.single(with)
                        && t != with
                    {
                        let empty = self.empty();
                        let erased = self.make(Replace, vec![hay, t, empty], Sort::Str);
                        return Ok(self.make(Suffix, vec![t, erased], Sort::Bool));
                    }
                    if hay == with {
                        if op == Contains && (t == hay || t == needle) {
                            return Ok(if t == hay {
                                self.boolean(true)
                            } else {
                                self.make(Contains, vec![hay, t], Sort::Bool)
                            });
                        }
                        // Write the original as p u q with u the
                        // needle. The result is pp u qq. Being a prefix
                        // of p u or pp u imposes the same periodicity on
                        // u. The suffix argument uses q in reverse.
                        if t == needle && matches!(op, Prefix | Suffix) {
                            return Ok(self.make(op, vec![t, hay], Sort::Bool));
                        }
                        if op == Prefix && t == hay && self.single(needle) {
                            return Ok(self.absent_or_first(hay, needle));
                        }
                        if self.at_most_one(t) {
                            let args = if op == Contains {
                                vec![hay, t]
                            } else {
                                vec![t, hay]
                            };
                            return Ok(self.make(op, args, Sort::Bool));
                        }
                    }
                    if t == hay && self.nil(with) {
                        return Ok(self.equal(t, s));
                    }
                    if t == hay && self.at_most_one(with) {
                        // Only an empty match can increase the length and
                        // then the inserted character is at the beginning.
                        if self.single(needle) {
                            return Ok(self.equal(t, s));
                        }
                        if op == Contains {
                            return Ok(self.make(Suffix, vec![t, s], Sort::Bool));
                        }
                    }
                    if op == Prefix
                        && t == needle
                        && self.single(t)
                        && self.single(with)
                        && t != with
                    {
                        return Ok(self.boolean(false));
                    }
                    if op != Contains && self.single(hay) && hay == with {
                        // The result is one or two copies of the character.
                        return Ok(self.make(Contains, vec![s, t], Sort::Bool));
                    }
                }
                if self.at_most_one(s) {
                    if self.nil(s) || self.single(t) {
                        return Ok(self.equal(s, t));
                    }
                    if op != Contains {
                        return Ok(self.make(Contains, vec![s, t], Sort::Bool));
                    }
                }
                if self[s].op == Concat {
                    let parts = &self[s].args;
                    work.spend(parts.len())?;
                    if let &[p, q] = &**parts {
                        // The word is a prefix of c ++ word, or a suffix of
                        // word ++ c, iff it consists only of copies of c.
                        if (op == Prefix && q == t && self.single(p))
                            || (op == Suffix && p == t && self.single(q))
                        {
                            let opposite = self.join(&[q, p]);
                            return Ok(self.equal(s, opposite));
                        }
                    }
                    if op == Contains && self.single(t) && parts.len() <= 32 {
                        let ids = parts
                            .clone()
                            .iter()
                            .copied()
                            .map(|v| self.make(Contains, vec![v, t], Sort::Bool))
                            .collect();
                        return Ok(self.make(Or, ids, Sort::Bool));
                    }
                    if matches!(op, Prefix | Suffix) && self.single(t) {
                        let edge = if op == Prefix {
                            parts[0]
                        } else {
                            *parts.last().unwrap()
                        };
                        if self.single(edge) {
                            return Ok(self.boolean(t == edge));
                        }
                        if parts.iter().all(|&v| v == edge || self.single(v) && v != t) {
                            return Ok(self.make(op, vec![t, edge], Sort::Bool));
                        }
                    }
                    if (op == Contains && parts.contains(&t))
                        || (op == Prefix && parts[0] == t)
                        || (op == Suffix && parts.last() == Some(&t))
                    {
                        return Ok(self.boolean(true));
                    }
                }
                if matches!(self[t].op, At | Substr)
                    && self[t].args[0] == s
                    && (op == Contains || (op == Prefix && self.num(self[t].args[1]) == Some(0)))
                {
                    return Ok(self.boolean(true));
                }
                if matches!(self[s].op, At | Substr) && self[s].args[0] == t {
                    return Ok(self.equal(s, t));
                }
            }
            Index => {
                if self.num(z).is_some_and(|n| n < 0) {
                    return Ok(self.integer(-1));
                }
                if self.num(z) == Some(0) && (x == y || self.nil(y)) {
                    return Ok(self.integer(0));
                }
                if x == y && self.num(z).is_some_and(|n| n > 0) {
                    return Ok(self.integer(-1));
                }
                if self[z].op == Len && self[z].args[0] == x && self.nil(y) {
                    return Ok(z);
                }
            }
            Replace | ReplaceAll => {
                if y == z {
                    return Ok(x);
                }
                if let (Some(Value::Str(u)), Some(Value::Str(v))) = (self.known(x), self.known(y)) {
                    work.spend(u.len() + v.len())?;
                    let Some(i) = value::find(u, v) else {
                        return Ok(x);
                    };
                    if op == Replace && u.len() <= 1024 {
                        let prefix = Word::from(u[..i].to_vec());
                        let suffix = Word::from(u[i + v.len()..].to_vec());
                        let left = self.constant(Value::Str(prefix));
                        let right = self.constant(Value::Str(suffix));
                        return Ok(self.join(&[left, z, right]));
                    }
                }
                if op == Replace {
                    if self[y].op == Replace && self[y].args[0] == x && self[y].args[1] == z {
                        let other = self[y].args[2];
                        // Replacing a factor by the whole word makes the
                        // result longer unless it was the entire word.
                        // A different character preserves length but
                        // changes the content. Neither can match x.
                        if other == x || (self.single(z) && self.single(other) && other != z) {
                            let occurs = self.make(Contains, vec![x, z], Sort::Bool);
                            return Ok(self.make(Ite, vec![occurs, x, z], Sort::Str));
                        }
                    }
                    if self[x].op == Replace && self[x].args[0] == y {
                        let (needle, with) = (self[x].args[1], self[x].args[2]);
                        if with == y
                            || (self.single(needle)
                                && with == z
                                && self.at_most_one(with)
                                && self.known(with).is_some()
                                && with != needle)
                        {
                            // Let y = p needle q at its first occurrence.
                            // In p y q the first y must start at |p|. An
                            // earlier start would locate needle earlier
                            // inside y. An edit that strictly shortens y
                            // or changes one character rules out a match.
                            let occurs = self.make(Contains, vec![y, needle], Sort::Bool);
                            let edited = self.make(Replace, vec![y, needle, z], Sort::Str);
                            return Ok(self.make(Ite, vec![occurs, edited, z], Sort::Str));
                        }
                    }
                    if self[x].op == Replace && self.single(y) {
                        let (word, first, insert) =
                            (self[x].args[0], self[x].args[1], self[x].args[2]);
                        if first == y && insert == word {
                            // The first occurrence is now inside the
                            // inserted word. A single character cannot
                            // match across the boundary.
                            let next = self.make(Replace, vec![word, y, z], Sort::Str);
                            return Ok(self.make(Replace, vec![word, y, next], Sort::Str));
                        }
                        if self.nil(z) && self.nil(insert) && self.single(first) && first > y {
                            // Deleting different letters commutes.
                            let swapped = self.make(Replace, vec![word, y, z], Sort::Str);
                            return Ok(self.make(Replace, vec![swapped, first, z], Sort::Str));
                        }
                    }
                    // If the nested replacement changes y into a strictly
                    // longer word containing x, neither the original nor
                    // that result can be a factor of x.
                    if self[y].op == Replace
                        && self[y].args[1] == x
                        && self[y].args[0] == self[y].args[2]
                    {
                        a[1] = self[y].args[0];
                        return Ok(self.make(Replace, a, Sort::Str));
                    }
                    if self[z].op == Replace
                        && self[z].args[0] == y
                        && self[z].args[1] == x
                        && self[z].args[2] == y
                    {
                        return Ok(x);
                    }
                    if self[y].op == At
                        && self[y].args[0] == x
                        && self.num(self[y].args[1]) == Some(0)
                        && self.nil(z)
                    {
                        let one = self.integer(1);
                        let size = self.make(Len, vec![x], Sort::Int);
                        return Ok(self.make(Substr, vec![x, one, size], Sort::Str));
                    }
                    if self[y].op == Replace
                        && self[y].args[0] == z
                        && self.single(x)
                        && self.single(self[y].args[2])
                        && self[y].args[2] != x
                    {
                        return Ok(x);
                    }
                }
                if op == Replace && self[x].op == Concat {
                    if let &[c, w] = &*self[x].args
                        && w == y
                        && self.single(c)
                        && (z == c || self.nil(z))
                    {
                        // An earlier match than position one forces the
                        // whole source to be copies of the first character.
                        return Ok(self.join(&[c, z]));
                    }
                    if self[x].args[0] == y {
                        work.spend(self[x].args.len())?;
                        let mut parts = self[x].args.to_vec();
                        parts[0] = z;
                        return Ok(self.join(&parts));
                    }
                    if self.single(y)
                        && let Some(result) = self.trim_replacement(x, y, z, work)?
                    {
                        return Ok(result);
                    }
                }
                if op == Replace && x == y {
                    return Ok(z);
                }
                if op == ReplaceAll && (self.nil(y) || self.nil(x)) {
                    return Ok(x);
                }
                if op == Replace && self.nil(y) {
                    return Ok(self.make(Concat, vec![z, x], Sort::Str));
                }
                if x == y && self.single(x) {
                    return Ok(z);
                }
                if self.nil(x) && self.single(y) {
                    return Ok(x);
                }
                if self[y].op == Concat {
                    work.spend(self[y].args.len())?;
                    if self[y].args.contains(&x) {
                        if x == z || self[y].args.iter().any(|&t| self.single(t) && t != x) {
                            return Ok(x);
                        }
                        if op == Replace {
                            let same = self.equal(x, y);
                            return Ok(self.make(Ite, vec![same, z, x], Sort::Str));
                        }
                    }
                }
                if self[y].op == Replace && self[y].args[0] == x && self[y].args[2] == x && z == x {
                    return Ok(x);
                }
            }
            ToInt if self[x].op == FromInt && self.num(self[x].args[0]).is_some_and(|i| i >= 0) => {
                return Ok(self[x].args[0]);
            }
            _ => {}
        }
        Ok(self.make(op, a, sort))
    }
}
