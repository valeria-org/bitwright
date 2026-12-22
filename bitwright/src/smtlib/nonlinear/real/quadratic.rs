//! Some nonlinear comparisons have exact linear equivalents. Expand one
//! level of product definitions, collect terms and complete squares. Any
//! deeper product column remains a variable in this identity. Stop on a
//! size limit, an unrepresentable coefficient, or an unsupported shape.

use super::super::super::Products;
use super::{
    Aliases, Atom, BinOp, CmpOpExt, Expr, Form, Number, Relaxation, Result, Unknown, Work,
};
use std::collections::BTreeMap;
#[path = "coefficients.rs"]
mod coefficients;
#[path = "powers.rs"]
mod powers;
pub(super) use coefficients::refutes;

// Column zero in a monomial denotes the factor one. Keep the two columns
// sorted. In particular (0,0) stores the constant coefficient.
#[derive(Default)]
struct Polynomial(BTreeMap<(u32, u32), Number>);

fn terms(f: &Form) -> impl Iterator<Item = (u32, Number)> {
    f.row.iter().copied().chain([(0, f.offset)])
}

// Apply each asserted substitution once. The original equations
// remain in the relaxation. This also handles a pair such as
// x+y=5, x*y=6 as a univariate quadratic.
fn substitute(f: &Form, aliases: &Aliases) -> Option<Form> {
    if aliases.is_empty() || !f.row.iter().any(|(i, _)| aliases.contains_key(i)) {
        return Some(f.clone());
    }
    let mut row = Vec::with_capacity(f.row.len());
    let mut offset = f.offset;
    for &(i, c) in &*f.row {
        if let Some(g) = aliases.get(&i) {
            for &(j, a) in &*g.row {
                row.push((j, c.times(a).ok()?));
            }
            offset = offset.add_product(c, g.offset).ok()?;
        } else {
            row.push((i, c));
        }
    }
    Form::collect(row, offset).ok()
}

impl Polynomial {
    fn add(&mut self, i: u32, j: u32, c: Number) -> Option<()> {
        if c == Number::ZERO {
            return Some(());
        }
        let key = (i.min(j), i.max(j));
        let coefficient = self.0.get(&key).copied().unwrap_or_default().plus(c).ok()?;
        if coefficient == Number::ZERO {
            self.0.remove(&key);
        } else {
            self.0.insert(key, coefficient);
        }
        (self.0.len() <= 64).then_some(())
    }

    fn expand(
        atom: &Atom,
        products: &Products,
        aliases: &Aliases,
        room: &mut usize,
    ) -> Option<Self> {
        let (p, product) = Self::expanded(atom, products, aliases, room)?;
        product.then_some(p)
    }

    fn expanded(
        atom: &Atom,
        products: &Products,
        aliases: &Aliases,
        room: &mut usize,
    ) -> Option<(Self, bool)> {
        if atom.row.len() > 32 {
            return None;
        }
        let mut p = Self::default();
        p.add(0, 0, atom.bound.negate().ok()?)?;
        let mut any = false;
        for &(i, c) in atom.row.iter() {
            *room = room.checked_sub(1)?;
            if let Ok(index) = products.rows.binary_search_by_key(&i, |&(v, _)| v) {
                any = true;
                let (x, y) = &*products.rows[index].1;
                *room = room.checked_sub(x.row.len() + y.row.len())?;
                let x = substitute(x, aliases)?;
                let y = substitute(y, aliases)?;
                *room = room.checked_sub((1 + x.row.len()).checked_mul(1 + y.row.len())?)?;
                for (u, a) in terms(&x) {
                    for (v, b) in terms(&y) {
                        p.add(u, v, c.times(a).ok()?.times(b).ok()?)?;
                    }
                }
            } else if let Some(g) = aliases.get(&i) {
                *room = room.checked_sub(g.row.len())?;
                for (j, a) in terms(g) {
                    p.add(0, j, c.times(a).ok()?)?;
                }
            } else {
                p.add(0, i, c)?;
            }
        }
        Some((p, any))
    }

    /// Ordering products with a common factor reduces to comparing
    /// the factors' signs. Keep the zero case and both orientations.
    fn factor(&self) -> Option<(Form, Form)> {
        if self.0.len() < 2 {
            return None;
        }
        let &(i, j) = self.0.keys().find(|&&(u, v)| u != 0 && u != v)?;
        'next: for x in [i, j] {
            let mut row = Vec::new();
            let mut offset = Number::ZERO;
            for (&(a, b), &c) in &self.0 {
                let v = if a == x {
                    b
                } else if b == x {
                    a
                } else {
                    continue 'next;
                };
                if v == 0 {
                    offset = c;
                } else {
                    row.push((v, c));
                }
            }
            return Some((super::column(x as usize), Form::collect(row, offset).ok()?));
        }
        None
    }

    // Eliminate unbounded coordinates first. The remaining squares
    // then only involve variables with asserted endpoints.
    fn diagonal(&self, bounds: &[super::Range]) -> Option<(u32, Number)> {
        self.0
            .iter()
            .filter_map(|(&(i, j), &a)| (i != 0 && i == j).then_some((i, a)))
            .min_by_key(|&(i, _)| {
                let r = bounds[i as usize];
                r.lo.is_some() || r.hi.is_some()
            })
    }

    /// The minimum absolute value of a form over its interval gives
    /// a lower bound on each completed square. The minima need not
    /// be attained by the same assignment.
    fn outside(
        squares: &[(Form, Number)],
        offset: Number,
        open: bool,
        bounds: &[super::Range],
    ) -> bool {
        let mut floor = offset;
        for (f, d) in squares {
            let r = super::Range::affine(f, bounds);
            let edge =
                r.lo.filter(|x| x.num > 0)
                    .or_else(|| r.hi.filter(|x| x.num < 0));
            if let Some(x) = edge
                && let Ok(next) = x.divide(*d).and_then(|u| floor.add_product(u, x))
            {
                floor = next;
            }
        }
        floor.num > 0 || floor == Number::ZERO && open
    }

    /// a*x² + x*L + R = (2a*x+L)²/(4a) + (R - L²/(4a)).
    /// Return the squared form and its denominator. The residual
    /// polynomial on the right becomes the input to the next step.
    fn extract(&mut self, x: u32, a: Number, room: &mut usize) -> Option<(Form, Number)> {
        *room = room.checked_sub(self.0.len())?;
        let mut linear = Vec::new();
        self.0.retain(|&(i, j), c| {
            if i == x && j == x {
                return false;
            }
            if i == x || j == x {
                linear.push((if i == x { j } else { i }, *c));
                return false;
            }
            true
        });
        *room = room.checked_sub(linear.len() * linear.len())?;
        let den = a.times(Number::integer(4)).ok()?;
        let inv = Number::MINUS_ONE.divide(den).ok()?;
        for &(i, u) in &linear {
            for &(j, v) in &linear {
                self.add(i, j, inv.times(u).ok()?.times(v).ok()?)?;
            }
        }
        let mut offset = Number::ZERO;
        linear.retain(|&(i, c)| {
            if i == 0 {
                offset = c;
            }
            i != 0
        });
        linear.push((x, a.plus(a).ok()?));
        Some((Form::collect(linear, offset).ok()?, den))
    }

    fn reduce(
        mut self,
        lower: bool,
        strict: bool,
        bounds: &[super::Range],
        room: &mut usize,
    ) -> Option<Rule> {
        if let Some((x, y)) = self.factor() {
            return Some(Rule {
                invert: lower,
                open: strict ^ lower,
                kind: Test::Factors(x, y),
            });
        }
        // The atom compares P with zero. Force its leading diagonal
        // positive. A remaining lower bound is the complement of an
        // upper bound with the opposite strictness.
        let flip = self.diagonal(bounds).is_some_and(|(_, a)| a.num < 0);
        if flip {
            for c in self.0.values_mut() {
                *c = c.negate().ok()?;
            }
        }
        let invert = lower ^ flip;
        let open = strict ^ invert;
        let mut squares = Vec::new();
        while let Some((x, a)) = self.diagonal(bounds) {
            if squares.len() >= 8 {
                return None;
            }
            squares.push(self.extract(x, a, room)?);
        }
        let offset = self.0.remove(&(0, 0)).unwrap_or_default();
        let kind = if squares.is_empty() {
            let mut row = Vec::new();
            for ((i, j), coefficient) in self.0 {
                if i != 0 {
                    return None;
                }
                row.push((j, coefficient));
            }
            Test::Linear(Form {
                row: row.into(),
                offset,
            })
        } else if !self.0.is_empty() {
            return None;
        } else if squares.iter().any(|(_, d)| d.num < 0) {
            // A difference of two squares with a rational scaling is
            // a product of two affine forms. Other indefinite forms
            // must go back to the general relaxation.
            let [(f, den), (g, other)] = squares.as_slice() else {
                return None;
            };
            if offset != Number::ZERO {
                return None;
            }
            let ratio = den.negate().ok()?.divide(*other).ok()?;
            let terms = [f.clone(), g.scaled(super::sqrt(ratio)?).ok()?];
            Test::Factors(
                Form::sum(&terms, true).ok()?,
                Form::sum(&terms, false).ok()?,
            )
        } else if Self::outside(&squares, offset, open, bounds) {
            Test::Impossible
        } else if offset == Number::ZERO {
            Test::Zeros(squares)
        } else {
            let [(f, den)] = squares.as_slice() else {
                return None;
            };
            let r = super::sqrt(offset.negate().ok()?.times(*den).ok()?)?;
            Test::Interval(f.clone(), r)
        };
        Some(Rule { invert, open, kind })
    }
}

struct Rule {
    invert: bool,
    open: bool,
    kind: Test,
}

enum Test {
    Impossible,
    Factors(Form, Form),
    Linear(Form),
    Zeros(Vec<(Form, Number)>),
    Interval(Form, Number),
}

impl Relaxation<true> {
    /// Products of shifted or rescaled versions of the same two
    /// linear forms share a quadratic term, even if the products are
    /// used in different comparisons. For x = a*X+b and y = c*Y+d,
    /// p - (d*x + b*y - b*d) = a*c*X*Y. Normalize each linear
    /// direction by its first coefficient and equate the residuals.
    pub(super) fn proportional(
        &mut self,
        rows: &[(usize, &super::Factors)],
        work: &mut Work<'_>,
        cap: usize,
    ) -> std::result::Result<(), Unknown> {
        if rows.len() < 2 || rows.len() > 2048 {
            return Ok(());
        }
        // This is an optional shortcut. Keep large ratios out of the
        // linear system, where repeated pivots could exhaust i128
        // before an exact witness gets a chance to be tried.
        let small =
            |x: Number| x.num.unsigned_abs() <= i32::MAX as u128 && x.den <= i32::MAX as i128;
        let normalize = |f: &Form| {
            if !small(f.offset) || f.row.iter().any(|&(_, c)| !small(c)) {
                return None;
            }
            let k = f.row.first()?.1;
            let mut u = f.clone();
            u.offset = Number::ZERO;
            Some((u.scaled(Number::ONE.divide(k).ok()?).ok()?.row, k))
        };
        let centered = |i: usize, x: &Form, y: &Form| {
            Form::sum(
                &[super::column(i), super::plane(x, y, x.offset, y.offset)?],
                true,
            )
        };
        let mut leaders = BTreeMap::new();
        for &(i, (x, y)) in rows {
            work.charge(1 + x.row.len() + y.row.len())?;
            if self.cx.len() >= cap {
                break;
            }
            if x.row.len() + y.row.len() > 32 {
                continue;
            }
            let (Some((mut u, k)), Some((mut v, l))) = (normalize(x), normalize(y)) else {
                continue;
            };
            let Ok(a) = k.times(l) else { continue };
            if v < u {
                std::mem::swap(&mut u, &mut v);
            }
            let (j, w, z, b) = *leaders.entry((u, v)).or_insert((i, x, y, a));
            if i == j {
                continue;
            }
            let Ok(ratio) = a.divide(b) else { continue };
            if !small(ratio) {
                continue;
            }
            let relation = || {
                let p = centered(i, x, y)?;
                let q = centered(j, w, z)?.scaled(ratio)?;
                Ok::<_, super::Error>((p, q))
            };
            if let Ok((p, q)) = relation()
                && let Ok(eq) = self.equal(&p, &q)
            {
                self.roots.push(eq);
            }
        }
        Ok(())
    }

    fn reduced(&mut self, rule: &Rule) -> Result<Expr> {
        let lt = |r: &mut Self, x: &Form, y: &Form| {
            if rule.open {
                let ge = r.le(y, x)?;
                r.cx.not(ge)
            } else {
                r.le(x, y)
            }
        };
        let zero = Form::default();
        let test = match &rule.kind {
            Test::Impossible => self.cx.bool(false)?,
            Test::Factors(x, y) => {
                let a = lt(self, x, &zero)?;
                let b = lt(self, &zero, y)?;
                let c = lt(self, &zero, x)?;
                let d = lt(self, y, &zero)?;
                let left = self.cx.bin(BinOp::And, a, b)?;
                let right = self.cx.bin(BinOp::And, c, d)?;
                self.cx.bin(BinOp::Or, left, right)?
            }
            Test::Linear(f) => lt(self, f, &zero)?,
            Test::Zeros(terms) => {
                let mut all = self.cx.bool(true)?;
                for (f, _) in terms {
                    let eq = self.equal(f, &zero)?;
                    all = self.cx.bin(BinOp::And, all, eq)?;
                }
                all
            }
            Test::Interval(f, r) => {
                let lo = lt(self, &Form::constant(r.negate()?), f)?;
                let hi = lt(self, f, &Form::constant(*r))?;
                self.cx.bin(BinOp::And, lo, hi)?
            }
        };
        if rule.invert {
            self.cx.not(test)
        } else {
            Ok(test)
        }
    }

    pub(super) fn quadratics(
        &mut self,
        products: &Products,
        aliases: &Aliases,
        bounds: &[super::Range],
        original: usize,
        work: &mut Work<'_>,
        cap: usize,
    ) -> std::result::Result<(), Unknown> {
        // Relate the original comparison to its linear equivalent, so
        // Boolean nesting and both polarities have the same meaning.
        let mut total = 250_000;
        // Derived magnitude bounds and proportional residuals are
        // already consequences. Reduce only the original comparisons.
        for i in 0..original {
            if total < 1024 || self.cx.len() >= cap {
                break;
            }
            let (atom, sym) = &self.atoms[i];
            let sym = *sym;
            let mut room = 1024;
            let rule = powers::reduce(atom, products, bounds, &mut room).or_else(|| {
                Polynomial::expand(atom, products, aliases, &mut room)
                    .and_then(|p| p.reduce(atom.lower, atom.strict, bounds, &mut room))
            });
            total -= 1024 - room;
            work.charge(1025 - room)?;
            if let Some(rule) = rule
                && let Ok(test) = self.reduced(&rule)
            {
                let eq = self
                    .cx
                    .cmp(CmpOpExt::Eq, sym, test)
                    .map_err(super::unsupported)?;
                self.roots.push(eq);
            }
        }
        Ok(())
    }
}
