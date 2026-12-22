//! Try to refute an unbounded problem before limiting the witness search.
//! Every assertion remains in the relaxation. Each product is initially
//! an independent column. A refutation of this larger set of solutions
//! also refutes the original formula.

use super::super::linear;
use super::{
    Atom, BinOp, Context, Definition, Error, Expr, Form, HashMap, Number, Plan, Rc, Trial, Width,
    Work,
};

#[path = "order.rs"]
mod order;
#[path = "real.rs"]
pub(super) mod real;

struct Relaxation<const REAL: bool = false> {
    cx: Context,
    roots: Vec<Expr>,
    atoms: Vec<(Atom, Expr)>,
    keys: HashMap<Atom, Expr>,
}

fn plane(x: &Form, y: &Form, a: Number, b: Number) -> Result<Form, Error> {
    Form::sum(
        &[
            x.scaled(b)?,
            y.scaled(a)?,
            Form::constant(a.times(b)?.negate()?),
        ],
        false,
    )
}

impl<const REAL: bool> Relaxation<REAL> {
    fn new(cx: &Context, ps: &[Expr], active: &[(&Atom, Expr)]) -> Result<Self, Error> {
        let mut words = Context::new();
        let roots = words.import(cx, ps)?;
        let mut this = Self {
            cx: words,
            roots,
            atoms: Vec::new(),
            keys: HashMap::new(),
        };
        for &(a, sym) in active {
            let k = cx
                .symbol_key(cx.symbol_id(sym)?.expect("comparison"))
                .expect("key");
            let e = this.cx.find_symbol(k).expect("live comparison");
            this.atoms.push((a.clone(), e));
            this.keys.insert(a.clone(), e);
        }
        Ok(this)
    }

    fn le(&mut self, a: &Form, b: &Form) -> Result<Expr, Error> {
        let f = Form::sum(&[a.clone(), b.clone()], true)?;
        if f.row.is_empty() {
            return self.cx.bool(f.offset.num <= 0);
        }
        let atom = f.atom(false, REAL)?;
        if let Some(&v) = self.keys.get(&atom) {
            return Ok(v);
        }
        if let Some(&v) = self.keys.get(&atom.opposite(REAL)?) {
            return self.cx.not(v);
        }
        let e = self.cx.fresh_symbol(Width::W1)?;
        self.atoms.push((atom.clone(), e));
        self.keys.insert(atom, e);
        Ok(e)
    }

    fn equal(&mut self, a: &Form, b: &Form) -> Result<Expr, Error> {
        let ab = self.le(a, b)?;
        let ba = self.le(b, a)?;
        self.cx.bin(BinOp::And, ab, ba)
    }

    fn imply(&mut self, guard: Expr, conclusion: Expr) -> Result<(), Error> {
        let no = self.cx.not(guard)?;
        self.roots.push(self.cx.bin(BinOp::Or, no, conclusion)?);
        Ok(())
    }
}

impl Relaxation<false> {
    /// For signed factors a,b >= 1, (a-1)(b-1) >= 0. For a fixed
    /// factor, in particular -1, 0, or 1, the product is linear.
    fn signs(&mut self, x: &Form, y: &Form, p: &Form) -> Result<(), Error> {
        let one = Form::constant(Number::ONE);
        let minus = Form::constant(Number::MINUS_ONE);
        if x == y {
            for bound in [x.clone(), x.scaled(Number::MINUS_ONE)?] {
                let lo = self.le(&bound, p)?;
                self.roots.push(lo);
            }
        }
        for (u, v) in [(x, y), (y, x)] {
            for val in [Number::ZERO, Number::ONE, Number::MINUS_ONE] {
                let fixed = self.equal(u, &Form::constant(val))?;
                let product = self.equal(p, &v.scaled(val)?)?;
                self.imply(fixed, product)?;
            }
            if x == y {
                break;
            }
        }
        for a in [Number::ONE, Number::MINUS_ONE] {
            let lhs = x.scaled(a)?;
            let pos = self.le(&one, &lhs)?;
            for b in [Number::ONE, Number::MINUS_ONE] {
                let rhs = y.scaled(b)?;
                let pos2 = self.le(&one, &rhs)?;
                let guard = self.cx.bin(BinOp::And, pos, pos2)?;
                let min = Form::sum(&[lhs.clone(), rhs, minus.clone()], false)?;
                let signed = p.scaled(a.times(b)?)?;
                let cut = self.le(&min, &signed)?;
                self.imply(guard, cut)?;
            }
        }
        Ok(())
    }
}

impl<const REAL: bool> Relaxation<REAL> {
    /// Both domains satisfy p - (a*y + b*x - a*b) = (x-a)*(y-b).
    /// The signs of these differences determine the correct side
    /// of the plane. Both guards for a violated bound hold at (a,b).
    fn separate(
        &mut self,
        x: &Form,
        y: &Form,
        p: &Form,
        a: Number,
        b: Number,
        lower: bool,
    ) -> Result<(), Error> {
        let plane = plane(x, y, a, b)?;
        let cut = if lower {
            self.le(&plane, p)?
        } else {
            self.le(p, &plane)?
        };
        let u = Form::constant(a);
        let v = Form::constant(b);
        for above in [true, false] {
            let left = if above {
                self.le(&u, x)?
            } else {
                self.le(x, &u)?
            };
            let right = if above == lower {
                self.le(&v, y)?
            } else {
                self.le(y, &v)?
            };
            let guard = self.cx.bin(BinOp::And, left, right)?;
            self.imply(guard, cut)?;
        }
        Ok(())
    }

    fn solve(
        &mut self,
        n: usize,
        work: &mut Work<'_>,
        cap: usize,
        conflicts: u64,
    ) -> Result<Trial, super::Unknown> {
        let active: Vec<_> = self.atoms.iter().map(|(a, e)| (a, *e)).collect();
        let solution = linear::solve(
            &mut self.cx,
            &self.roots,
            &active,
            n,
            if REAL {
                linear::Domain::Real
            } else {
                linear::Domain::Integer
            },
            linear::Input::Relaxation,
            work,
            cap,
            conflicts,
        )?;
        Ok(match solution {
            None => Trial::Infeasible,
            Some((values, bools)) => Trial::Point(values, bools),
        })
    }
}

pub(super) fn attempt(
    cx: &Context,
    query: &super::Query<'_>,
    work: &mut Work<'_>,
    limits: &crate::prove::Config,
) -> Option<Trial> {
    let (plan, bounds) = (&query.plan, &query.bounds);
    let n = bounds.len();
    let mut r = Relaxation::<false>::new(cx, query.roots, &query.active).ok()?;
    let cap = limits.max_nodes;
    let conflicts = (limits.max_conflicts / 4).min(4096);
    // Quotient identities and positive products often benefit from
    // ordering consecutive multiples. Give other problems cheaper
    // separation rounds before introducing the extra comparisons.
    let multiples_at = if !query.divisions.is_empty() || query.nonnegative_inputs() {
        1
    } else {
        4
    };
    for pass in 0..12 {
        if r.cx.len() > cap || work.expired() {
            return None;
        }
        let trial = r.solve(n, work, cap, conflicts).ok()?;
        let Trial::Point(values, _) = &trial else {
            return Some(trial);
        };
        let eval = |f: &Form| super::evaluate(&f.row, values).ok()?.plus(f.offset).ok();
        let mut valid = true;
        for (v, d) in plan {
            let Definition::Product(pair) = d else {
                continue;
            };
            work.charge(1 + pair.0.row.len() + pair.1.row.len()).ok()?;
            let a = eval(&pair.0)?;
            let b = eval(&pair.1)?;
            let correct = a.times(b).ok()?;
            let observed = values[*v];
            if observed == correct && pass > 0 {
                continue;
            }
            valid &= observed == correct;
            let p = Form {
                row: Rc::from([(*v as u32, Number::ONE)]),
                offset: Number::ZERO,
            };
            if pass == 0 {
                r.signs(&pair.0, &pair.1, &p).ok()?;
            } else {
                r.separate(&pair.0, &pair.1, &p, a, b, observed < correct)
                    .ok()?;
            }
            if r.cx.len() > cap {
                return None;
            }
        }
        if pass == 0 && !valid && query.divisions.len() >= 2 {
            r.reciprocal(query.divisions, work)?;
            r.reduce_products(plan, query.divisions, work)?;
        }
        if pass == 1 && !valid {
            r.order(plan, bounds, work)?;
        }
        if !valid && pass == multiples_at {
            r.multiples(plan, work)?;
        }
        if valid {
            return Some(trial);
        }
    }
    None
}
