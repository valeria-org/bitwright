//! Small finite domains with exclusions x - y != k. Domain bits are
//! offsets from proved lower bounds, possibly different for each variable.
//! Branch on a value for the smallest remaining domain and delete forbidden
//! offsets from all its neighbours. Fall back on sizes or budgets exceeded.

pub(crate) fn mask(n: usize) -> u128 {
    u128::MAX >> (128 - n)
}

/// Forbidden values for the target relative to a value of the source.
/// Keep positive offsets left aligned at 0 and negatives at bit 127.
#[derive(Clone, Copy, Default)]
pub(crate) struct Cuts {
    plus: u128,
    minus: u128,
}

impl Cuts {
    pub(crate) fn exclude(&mut self, offset: i128) {
        match offset {
            0..=127 => self.plus |= 1 << offset,
            -127..=-1 => self.minus |= 1 << (127 + offset),
            _ => {}
        }
    }

    pub(crate) fn at(self, x: u32) -> u128 {
        (self.plus << x) | (self.minus >> (127 - x))
    }

    /// The difference lies between 1-n and n-1. To exclude a nonzero
    /// residue modulo n both representatives must be forbidden.
    fn forbids(self, d: usize, n: usize) -> bool {
        self.plus >> d & 1 != 0 && (d == 0 || self.minus >> (127 + d - n) & 1 != 0)
    }
}

/// Deterministic tie breaking, local to one invocation.
pub(crate) struct Rng(pub(crate) u64);

impl Rng {
    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        crate::hash::mix64(self.0)
    }

    pub(crate) fn pick(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }
}

pub(crate) struct Table {
    pub(crate) values: Vec<u128>,
    pub(crate) cuts: Vec<Vec<Cuts>>,
}

pub(crate) enum Cost {
    Check(usize),
    Conflict,
}

pub(crate) enum Decision<T> {
    Infeasible,
    Witness(T),
}

impl Table {
    /// If n distinct ranks lie in 0..n they form a permutation. If the
    /// exclusions also make both x+d and x-d permutations modulo n, the
    /// sums and sums of squares must agree with the original ones. Adding
    /// the two square identities cancels all the unknown cross terms.
    pub(crate) fn permutations<E>(
        &self,
        work: &mut impl FnMut(Cost) -> Result<(), E>,
    ) -> Result<bool, E> {
        let n = self.values.len();
        if self.values.iter().any(|&v| v != mask(n)) {
            return Ok(false);
        }
        for (i, row) in self.cuts.iter().enumerate() {
            if row[..i].iter().any(|c| c.plus & 1 == 0) {
                return Ok(false);
            }
        }
        // Any verified set of shifts suffices. Failure to find one says
        // nothing about satisfiability. Fix the common translation at 0.
        let mut shifts = vec![0usize; n];
        for i in 1..n {
            for x in (1..n).chain([0]) {
                work(Cost::Check(i))?;
                if shifts[..i].iter().enumerate().all(|(j, &y)| {
                    let c = self.cuts[j][i];
                    c.forbids((n + x - y) % n, n) && c.forbids((n + y - x) % n, n)
                }) {
                    shifts[i] = x;
                    break;
                }
                if x == 0 {
                    return Ok(false);
                }
            }
        }
        let sum: usize = shifts.iter().sum();
        let squares: usize = shifts.iter().map(|&x| x * x).sum();
        Ok(!sum.is_multiple_of(n) || !(2 * squares).is_multiple_of(n))
    }

    fn accepts(&self, vals: &[u128]) -> bool {
        vals.iter().enumerate().all(|(i, &x)| {
            x & self.values[i] != 0
                && vals[..i]
                    .iter()
                    .enumerate()
                    .all(|(j, &y)| self.cuts[i][j].at(x.trailing_zeros()) & y == 0)
        })
    }

    /// Arc consistency: if x has no possible partner in a neighbour
    /// domain, deleting x cannot lose a solution. Revisit only domains
    /// whose changes might force further deletions. A cut with fewer
    /// offsets than there are partners can never exclude all of them.
    fn prune<E>(
        &self,
        values: &mut [u128],
        work: &mut impl FnMut(Cost) -> Result<(), E>,
    ) -> Result<bool, E> {
        let mut todo = mask(values.len());
        while todo != 0 {
            let j = todo.trailing_zeros() as usize;
            todo &= todo - 1;
            let partners = values[j];
            let count = partners.count_ones();
            work(Cost::Check(values.len()))?;
            for (i, d) in values.iter_mut().enumerate() {
                let cuts = self.cuts[i][j];
                if cuts.plus.count_ones() + cuts.minus.count_ones() < count {
                    continue;
                }
                let mut options = *d;
                work(Cost::Check(options.count_ones() as usize))?;
                while options != 0 {
                    let x = options.trailing_zeros();
                    options &= options - 1;
                    if partners & !cuts.at(x) == 0 {
                        *d &= !(1 << x);
                        if *d == 0 {
                            return Ok(false);
                        }
                        todo |= 1 << i;
                    }
                }
            }
        }
        Ok(true)
    }

    pub(crate) fn search<T, E>(
        &self,
        mut work: impl FnMut(Cost) -> Result<(), E>,
        mut candidate: impl FnMut(&[u128]) -> Option<T>,
    ) -> Result<Option<Decision<T>>, E> {
        if self.permutations(&mut work)? {
            return Ok(Some(Decision::Infeasible));
        }
        let n = self.values.len();
        // Cheap permutations for regular domains. Check each whole
        // assignment, including any constraints omitted from the table.
        if self.values.iter().all(|&d| d == mask(n)) {
            for stride in 1..n.min(9) {
                work(Cost::Check(n * n))?;
                let vals: Vec<u128> = (0..n).map(|i| 1 << (i * stride % n)).collect();
                if self.accepts(&vals)
                    && let Some(model) = candidate(&vals)
                {
                    return Ok(Some(Decision::Witness(model)));
                }
            }
        }
        // Equally spaced values are cheap to test on non-overlap
        // constraints. The caller validates the whole assignment.
        if n > 1 && self.values.iter().all(|d| d.count_ones() as usize > n) {
            for gap in 1..=4.min(127 / (n - 1)) {
                let vals: Vec<u128> = (0..n).map(|i| 1 << (i * gap)).collect();
                work(Cost::Check(n * n))?;
                if self.accepts(&vals)
                    && let Some(model) = candidate(&vals)
                {
                    return Ok(Some(Decision::Witness(model)));
                }
            }
        }
        let mut initial = self.values.clone();
        if !self.prune(&mut initial, &mut work)? {
            return Ok(Some(Decision::Infeasible));
        }
        let mut rng = Rng(7);
        let mut stack = vec![(mask(n), initial.clone())];
        // Exhaustion of the stack is exact. Resource limits fall through
        // to the selector solver instead of excluding unexplored values.
        for step in 0..80_000 {
            // A few short restarts help avoid a poor initial assignment.
            // Every restart restores *all* values before search resumes.
            if n >= 16 && (512..=8192).contains(&step) && step % 512 == 0 && !stack.is_empty() {
                stack.clear();
                stack.push((mask(n), initial.clone()));
            }
            let Some((mut todo, mut domains)) = stack.pop() else {
                return Ok(Some(Decision::Infeasible));
            };
            if todo == 0 {
                return Ok(candidate(&domains).map(Decision::Witness));
            }
            work(Cost::Check(n))?;
            let mut vars = todo;
            let mut v = vars.trailing_zeros() as usize;
            let mut ties = 0;
            while vars != 0 {
                let i = vars.trailing_zeros() as usize;
                vars &= vars - 1;
                let size = domains[i].count_ones();
                if size < domains[v].count_ones() {
                    v = i;
                    ties = 1;
                } else if size == domains[v].count_ones() {
                    ties += 1;
                    if rng.pick(ties) == 0 {
                        v = i;
                    }
                }
            }
            todo &= !(1 << v);
            let mut choices = domains[v];
            let mut x = choices.trailing_zeros();
            if choices.count_ones() > 1 {
                let mut rank = (u32::MAX, 0);
                // Leave as many options open for the neighbours as possible.
                while choices != 0 {
                    work(Cost::Check(n))?;
                    let a = choices.trailing_zeros();
                    choices &= choices - 1;
                    let mut damage = 0;
                    let mut rest = todo;
                    while rest != 0 {
                        let j = rest.trailing_zeros() as usize;
                        rest &= rest - 1;
                        damage += (domains[j] & self.cuts[v][j].at(a)).count_ones();
                    }
                    let score = (damage, rng.next());
                    if score < rank {
                        rank = score;
                        x = a;
                    }
                }
                if stack.len() >= 1024 {
                    return Ok(None);
                }
                let mut other = domains.clone();
                other[v] &= !(1 << x);
                stack.push((todo | 1 << v, other));
            }
            domains[v] = 1 << x;
            let mut rest = todo;
            while rest != 0 {
                let j = rest.trailing_zeros() as usize;
                rest &= rest - 1;
                domains[j] &= !self.cuts[v][j].at(x);
                if domains[j] == 0 {
                    break;
                }
            }
            if domains.contains(&0) {
                work(Cost::Conflict)?;
            } else {
                stack.push((todo, domains));
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::Cuts;
    #[test]
    fn both_ends_of_the_offset_mask() {
        for d in -130..=130i128 {
            let mut c = Cuts::default();
            c.exclude(d);
            for x in 0..128 {
                let y = x as i128 + d;
                assert_eq!(c.at(x), if (0..128).contains(&y) { 1 << y } else { 0 });
            }
        }
        let mut c = Cuts::default();
        c.exclude(-127);
        assert!(!c.forbids(1, 128));
        c.exclude(1);
        assert!(c.forbids(1, 128));
    }
}
