//! A polynomial modulo a symbolic divisor. For nonzero d, two
//! dividends congruent modulo d have the same Euclidean remainder.
//! Treat any unsupported expression as an independent variable.
//! Every consequence returned here is conditional on d being nonzero.
use super::{Expr, Form, HashMap, Products, Rc};
use std::collections::BTreeMap;

type Polynomial = BTreeMap<Vec<u32>, i128>;

#[derive(Clone)]
struct Residue {
    divisor: u32,
    zero: Expr,
    polynomial: Rc<Polynomial>,
    representative: Form,
}

#[derive(Default)]
pub(super) struct Residues {
    rows: Vec<(u32, Residue)>,
    keys: HashMap<(u32, Rc<Polynomial>), u32>,
}

fn add(p: &mut Polynomial, monomial: Vec<u32>, coefficient: i128) -> Option<()> {
    if coefficient == 0 {
        return Some(());
    }
    let n = coefficient.checked_add(p.get(&monomial).copied().unwrap_or(0))?;
    if n == 0 {
        p.remove(&monomial);
    } else {
        p.insert(monomial, n);
    }
    (p.len() <= 64).then_some(())
}

impl Residues {
    pub(super) fn forget(&mut self, n: usize) {
        while self.rows.last().is_some_and(|(v, _)| *v as usize > n) {
            let (v, r) = self.rows.pop().expect("last");
            let key = (r.divisor, r.polynomial);
            if self.keys.get(&key) == Some(&v) {
                self.keys.remove(&key);
            }
        }
    }

    fn lookup(&self, v: u32) -> Option<&Residue> {
        let i = self.rows.binary_search_by_key(&v, |(k, _)| *k).ok()?;
        Some(&self.rows[i].1)
    }
}

struct Builder<'a> {
    products: &'a Products,
    divisor: u32,
    room: usize,
}

impl Builder<'_> {
    fn form(&mut self, f: &Form, depth: usize) -> Option<Polynomial> {
        if depth > 16 {
            return None;
        }
        self.room = self.room.checked_sub(f.row.len() + 1)?;
        let mut p = Polynomial::new();
        add(&mut p, Vec::new(), f.offset.num)?;
        for &(v, c) in f.row.iter() {
            if v == self.divisor {
                continue;
            }
            if let Some(r) = self.products.residues.lookup(v)
                && r.divisor == self.divisor
            {
                self.room = self.room.checked_sub(r.polynomial.len())?;
                for (m, &k) in r.polynomial.iter() {
                    add(&mut p, m.clone(), c.num.checked_mul(k)?)?;
                }
            } else if let Ok(i) = self.products.rows.binary_search_by_key(&v, |(j, _)| *j) {
                let a = self.products.rows[i].1.clone();
                let x = self.form(&a.0, depth + 1)?;
                let y = self.form(&a.1, depth + 1)?;
                self.room = self.room.checked_sub(x.len() * y.len())?;
                for (m, &u) in &x {
                    for (n, &v) in &y {
                        if m.len() + n.len() > 8 {
                            return None;
                        }
                        let mut term = m.clone();
                        term.extend(n);
                        term.sort_unstable();
                        add(&mut p, term, c.num.checked_mul(u)?.checked_mul(v)?)?;
                    }
                }
            } else {
                add(&mut p, vec![v], c.num)?;
            }
        }
        Some(p)
    }
}

impl Products {
    pub(in crate::smtlib::import::arithmetic) fn division(
        &mut self,
        n: &Form,
        d: &Form,
        q: &Form,
        r: &Form,
        zero: Expr,
    ) -> Option<Form> {
        self.divisions.push(super::Division {
            n: n.clone(),
            d: d.clone(),
            q: q.variable()?,
            r: r.variable()?,
        });
        let divisor = d.variable()? as u32;
        let v = r.variable()? as u32;
        let polynomial = Rc::new(
            Builder {
                products: self,
                divisor,
                room: 4096,
            }
            .form(n, 0)?,
        );
        let representative = *self
            .residues
            .keys
            .entry((divisor, polynomial.clone()))
            .or_insert(v);
        let old = self
            .residues
            .lookup(representative)
            .map(|p| p.representative.clone());
        self.residues.rows.push((
            v,
            Residue {
                divisor,
                zero,
                polynomial,
                representative: r.clone(),
            },
        ));
        old
    }

    /// The false arm of ite(d = 0, t, r) is selected whenever the
    /// above conditional congruence applies. The true arm is irrelevant.
    pub(in crate::smtlib::import::arithmetic) fn guarded(
        &mut self,
        guard: Expr,
        f: &Form,
        result: &Form,
    ) {
        if let Some(v) = f.variable()
            && let Some(alias) = self.residues.lookup(v as u32)
            && alias.zero == guard
            && let Some(col) = result.variable()
        {
            self.residues.rows.push((col as u32, alias.clone()));
        }
    }
}
