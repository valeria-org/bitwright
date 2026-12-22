//! Refute word equations by covering the nonnegative length plane with
//! local conflicts. Each conflict must carry all its own hypotheses.
//! Neither failing to transport a cut nor missing a sample proves anything.
use super::*;

const SIZE: usize = 128;
const DEPTH: usize = 6;
const MAX_CUTS: usize = 800;

// a*x + b*y + c, interpreted as >= 0 in a region or guard.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Form(i64, i64, i64);
impl Form {
    fn scaled(self, k: i64, other: Self) -> Self {
        Self(
            self.0 + k * other.0,
            self.1 + k * other.1,
            self.2 + k * other.2,
        )
    }
    fn value(self, x: i64, y: i64) -> i64 {
        self.0 * x + self.1 * y + self.2
    }
    fn normalized(self) -> Self {
        let d = gcd(self.0, self.1).max(1);
        Self(self.0 / d, self.1 / d, self.2.div_euclid(d))
    }
}
fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

enum Sample {
    Empty,
    Point(i64, i64),
    Open,
}

// Eliminate y over the rationals. For each integer x, the least integer
// y above all its lower bounds either works or exceeds some upper bound.
// Only exhaustion of the entire derived interval can prove emptiness.
fn sample(region: &[Form]) -> Sample {
    let (mut lo, mut hi) = (0, i64::MAX);
    let mut bound = |a: i64, c: i64| {
        if a > 0 {
            lo = lo.max(-c.div_euclid(a));
        } else if a < 0 {
            hi = hi.min(c.div_euclid(-a));
        } else if c < 0 {
            hi = -1;
        }
    };
    for &Form(a, b, c) in region {
        if b == 0 {
            bound(a, c);
        }
        if b > 0 {
            for &Form(p, q, r) in region {
                if q < 0 {
                    bound(b * p - q * a, b * r - q * c);
                }
            }
        }
    }
    for x in lo..lo + 24 {
        if x > hi {
            return Sample::Empty;
        }
        if x > 1_000_000 {
            break;
        }
        let y = region
            .iter()
            .filter(|g| g.1 > 0)
            .map(|&Form(a, b, c)| -(a * x + c).div_euclid(b))
            .max()
            .unwrap_or(0)
            .max(0);
        if y > 1_000_000 {
            break;
        }
        if region.iter().all(|g| g.value(x, y) >= 0) {
            return Sample::Point(x, y);
        }
    }
    Sample::Open
}

// A cut records the two character counts in a prefix of the common
// word (one distinguished letter versus everything else). Whole words
// contribute unknown count pairs, linear in their occurrence counts.
#[derive(Clone, Copy, Default)]
struct Cut {
    vars: [i16; VARS],
    a: i16,
    b: i16,
}
impl Cut {
    fn move_by(mut self, other: Self, s: i16) -> Self {
        for (u, v) in self.vars.iter_mut().zip(other.vars) {
            *u += s * v;
        }
        self.a += s * other.a;
        self.b += s * other.b;
        self
    }
}
type Lengths = [Option<Form>; VARS];

fn position(cut: Cut, lens: &Lengths) -> Option<Form> {
    let mut p = Form(0, 0, i64::from(cut.a + cut.b));
    for (n, &v) in cut.vars.into_iter().zip(lens) {
        if n != 0 {
            p = p.scaled(i64::from(n), v?);
        }
    }
    Some(p)
}

// Let the first two variables vary. Other variables can be left
// unparameterized: use only offsets in which their coefficients cancel.
// If exactly one more length z occurs in the total equation and
// a*x+b*y+c*z=k, c | a and c | k, then y must be a multiple of
// |c|/gcd(b,c). Substitute this multiple to keep z integral.
fn lengths(total: Cut, vars: &[usize]) -> Lengths {
    let (x, y) = (vars[0], vars[1]);
    let mut lens = [None; VARS];
    lens[x] = Some(Form(1, 0, 0));
    lens[y] = Some(Form(0, 1, 0));
    let mut others = vars[2..].iter().filter(|&&i| total.vars[i] != 0);
    if let Some(&z) = others.next()
        && others.next().is_none()
    {
        let [a, b, c] = [x, y, z].map(|i| i64::from(total.vars[i]));
        let k = -i64::from(total.a + total.b);
        if a % c == 0 && k % c == 0 {
            let multiple = c.abs() / gcd(b, c);
            lens[y] = Some(Form(0, multiple, 0));
            lens[z] = Some(Form(-a / c, -b * multiple / c, k / c));
        }
    }
    lens
}

#[derive(Default)]
struct Equation {
    vars: Vec<usize>,
    starts: [Vec<Cut>; VARS],
    cuts: Vec<Cut>,
    literals: Vec<(Cut, u32)>,
}
impl Equation {
    fn side(&mut self, side: &[Atom], c: u32, unit: &Forced) -> Cut {
        let mut p = Cut::default();
        for (idx, &atom) in side.iter().enumerate() {
            let atom = match atom {
                V(i) if unit[i] => C(c),
                x => x,
            };
            match atom {
                C(ch) => {
                    self.literals.push((p, ch));
                    if c == ch {
                        p.a += 1;
                    } else {
                        p.b += 1;
                    }
                    if let Some(&next) = side.get(idx + 1)
                        && (next == C(ch) || ch == c && matches!(next,V(i) if unit[i]))
                    {
                        continue;
                    }
                }
                V(i) => {
                    if self.starts[i].is_empty() {
                        self.vars.push(i);
                    }
                    self.starts[i].push(p);
                    p.vars[i] += 1;
                }
            }
            self.cuts.push(p);
        }
        p
    }
}

struct Node {
    cut: Cut,
    guards: Vec<Form>,
}
#[derive(Default)]
struct Prefixes {
    nodes: Vec<Node>,
    groups: HashMap<[i16; VARS], Vec<usize>>,
}
impl Prefixes {
    // Any two prefixes have comparable count pairs. If variable
    // contributions cancel exactly, opposite strict inequalities in
    // their remaining counts give a contradiction under both guards.
    fn insert(&mut self, p: Cut, guards: &[Form]) -> Option<Vec<Form>> {
        let group = self.groups.entry(p.vars).or_default();
        for &idx in group.iter() {
            let other = &self.nodes[idx];
            let q = other.cut;
            if p.a == q.a && p.b == q.b {
                return None;
            }
            if p.a < q.a && p.b > q.b || p.a > q.a && p.b < q.b {
                return Some([guards, &other.guards].concat());
            }
        }
        group.push(self.nodes.len());
        self.nodes.push(Node {
            cut: p,
            guards: guards.to_vec(),
        });
        None
    }
}

impl Equation {
    // Two different literal letters cannot share an absolute position.
    fn clashes(&self, lens: &Lengths) -> Vec<Form> {
        let mut out = Vec::new();
        for (i, &(p, a)) in self.literals.iter().enumerate() {
            for &(q, b) in &self.literals[..i] {
                if a != b
                    && let Some(d) = position(p.move_by(q, -1), lens)
                    && d.2 % gcd(d.0, d.1).max(1) == 0
                {
                    out.push(d.normalized());
                }
            }
        }
        out.sort_unstable_by_key(|g| (g.0.abs() + g.1.abs() + g.2.abs(), g.0, g.1, g.2));
        out.dedup();
        out
    }

    fn conflict(
        &self,
        lens: &Lengths,
        clashes: &[Form],
        sample: (i64, i64),
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Form>>, Unknown> {
        let (x, y) = sample;
        let clash = clashes
            .iter()
            .find(|d| d.value(x, y) == 0)
            .map(|&d| vec![d, Form(-d.0, -d.1, -d.2)]);
        let mut all = Prefixes::default();
        for &p in &self.cuts {
            if let Some(why) = all.insert(p, &[]) {
                return Ok(Some(why));
            }
        }
        let mut next = 0;
        while next < all.nodes.len() && all.nodes.len() < MAX_CUTS {
            let node = &all.nodes[next];
            next += 1;
            if node.guards.len() >= 2 * DEPTH {
                continue;
            }
            let (p, mut guards) = (node.cut, node.guards.clone());
            work.spend(self.cuts.len() * VARS)?;
            // When p lies in an occurrence of X, p-start counts a
            // prefix of X. The identical count pair is available at
            // that offset inside every other occurrence of X. Closed
            // bounds cover empty words and both boundary cuts.
            for (i, starts) in self.starts.iter().enumerate() {
                let Some(len) = lens[i] else {
                    continue;
                };
                if starts.len() < 2 {
                    continue;
                }
                for &start in starts {
                    let delta = p.move_by(start, -1);
                    let Some(off) = position(delta, lens) else {
                        continue;
                    };
                    let rem = len.scaled(-1, off);
                    if off.value(x, y) < 0 || rem.value(x, y) < 0 {
                        continue;
                    }
                    guards.extend([off, rem]);
                    work.spend(starts.len() * VARS)?;
                    for &target in starts {
                        if let Some(why) = all.insert(target.move_by(delta, 1), &guards) {
                            return Ok(Some(why));
                        }
                        if all.nodes.len() >= MAX_CUTS {
                            return Ok(clash);
                        }
                    }
                    guards.truncate(guards.len() - 2);
                }
            }
        }
        Ok(clash)
    }

    fn cover(&self, total: Cut, work: &mut Work<'_>) -> Result<bool, Unknown> {
        if self.vars.len() < 2 {
            return Ok(false);
        }
        let lens = lengths(total, &self.vars);
        work.spend(self.literals.len().pow(2) * VARS)?;
        let clashes = self.clashes(&lens);
        let mut pending = vec![lens.iter().flatten().copied().collect::<Vec<_>>()];
        for _ in 0..128 {
            let Some(mut region) = pending.pop() else {
                return Ok(true);
            };
            if region.len() > 64 {
                break;
            }
            work.spend(region.len() * region.len() + clashes.len())?;
            let point = match sample(&region) {
                Sample::Empty => continue,
                Sample::Point(x, y) => (x, y),
                Sample::Open => break,
            };
            let Some(why) = self.conflict(&lens, &clashes, point, work)? else {
                break;
            };
            // Exclude only the intersection of these guards. The
            // remaining regions partition according to the first failed
            // guard, so every integral solution remains in the queue.
            for g in why {
                let g = g.normalized();
                if g.0 >= 0 && g.1 >= 0 && g.2 >= 0 || region.contains(&g) {
                    continue;
                }
                let mut other = region.clone();
                other.push(Form(-g.0, -g.1, -g.2 - 1));
                pending.push(other);
                region.push(g);
            }
        }
        Ok(false)
    }
}

// Input coefficients are at most SIZE, and each transfer adds the
// difference of two prefixes. DEPTH bounds cut coefficients by 896
// and projected guards by 8*SIZE^2. The single elimination step and
// evaluation of the capped samples therefore fit i64 throughout.
pub(super) fn inconsistent(
    eqs: &[Pair],
    c: u32,
    forced: &Forced,
    rows: &[Row],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    let [(a, b)] = eqs else {
        return Ok(false);
    };
    if a.len() + b.len() > SIZE {
        return Ok(false);
    }
    let mut unit = [false; VARS];
    for row in rows {
        if let Some(i) = row[..VARS].iter().position(|&n| n != 0)
            && forced[i]
            && row[i] == row[VARS]
            && row[i + 1..VARS].iter().all(|&n| n == 0)
        {
            unit[i] = true;
        }
    }
    let first = a.iter().chain(b).find(|x| matches!(x, C(_)));
    if !unit.contains(&true) && first != Some(&C(c)) {
        return Ok(false);
    }
    let mut problem = Equation::default();
    problem.cuts.push(Cut::default());
    let left = problem.side(a, c, &unit);
    let right = problem.side(b, c, &unit);
    // Bound this optional pass separately, reserving room for ordinary
    // word-equation search. A real deadline always propagates.
    let budget = (work.limit.saturating_sub(work.used) / 4).min(2_000_000);
    let mut local = Work::new(budget, work.deadline);
    let answer = problem.cover(left.move_by(right, -1), &mut local);
    work.spend(local.used as usize)?;
    match answer {
        Err(Unknown::Budget { .. }) => Ok(false),
        result => result,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn small_regions_match_integer_enumeration() {
        let mut lines = Vec::new();
        for a in -2..=2 {
            for b in -2..=2 {
                for c in -2..=2 {
                    lines.push(Form(a, b, c));
                }
            }
        }
        let mut region = [
            Form(1, 0, 0),
            Form(0, 1, 0),
            Form(-1, 0, 4),
            Form(0, -1, 4),
            Form(0, 0, 0),
            Form(0, 0, 0),
        ];
        for &g in &lines {
            for &h in &lines {
                region[4] = g;
                region[5] = h;
                let valid = |x, y| region.iter().all(|d| d.value(x, y) >= 0);
                let exists = (0..=4).any(|x| (0..=4).any(|y| valid(x, y)));
                match sample(&region) {
                    Sample::Empty => assert!(!exists),
                    Sample::Point(x, y) => assert!(exists && valid(x, y)),
                    Sample::Open => panic!("small bounded region must be exhausted"),
                }
            }
        }
        // No integer point lies on this half-integral line, but the
        // projected interval is unbounded so sampling alone cannot refute it.
        assert!(matches!(
            sample(&[Form(2, -4, -1), Form(-2, 4, 1)]),
            Sample::Open
        ));
    }

    fn rejects(a: Side, b: Side, limit: u64) -> bool {
        let c = a
            .iter()
            .chain(&b)
            .find_map(|x| match *x {
                C(c) => Some(c),
                V(_) => None,
            })
            .unwrap();
        inconsistent(
            &[(a, b)],
            c,
            &[false; VARS],
            &[],
            &mut Work::new(limit, None),
        )
        .unwrap()
    }
    const A: Atom = C(97);
    const B: Atom = C(98);

    #[test]
    fn cancellation_of_unknown_counts_does_not_assign_unknown_lengths() {
        let (x, y, z, u, v) = (V(0), V(1), V(2), V(3), V(4));
        let mut a = vec![x, y, A, A, x, y, A, B, z, u];
        let b = vec![A, A, y, y, A, y, y, A, A, x, z, x, v];
        assert!(!rejects(a.clone(), b.clone(), 0));
        assert!(rejects(a.clone(), b.clone(), u64::MAX));
        // With the last literal changed, x=aabbab,y=z=b,u=bab,v="" works.
        a[7] = A;
        assert!(!rejects(a, b, u64::MAX));
    }

    #[test]
    fn a_dependent_third_length_respects_divisibility() {
        let (x, y, z) = (V(0), V(1), V(2));
        // 2|x| - 5|y| + 2|z| = 8, hence |y| must be even.
        let a = vec![x, B, A, A, x, B, y, z, B, z];
        let b = vec![y, A, y, A, y, A, y, A, B, A, y, A, y, B, A, A, B, A, A];
        assert!(rejects(a, b, u64::MAX));
    }
}
