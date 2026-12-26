//! Mixed integer and real arithmetic. The same affine expression can
//! have either sort. Track syntactic sorts independently of coefficients
//! and impose integrality only on integer variables, including floors.

use super::linear::Domain;
use super::{
    Atom, Error, Expr, Form, HashMap, Mark, Number, Sort, State, Sx, Theory, Val, evaluate, gcd,
};

#[derive(Default)]
pub(super) struct Mixed {
    pub(super) real_terms: Vec<bool>,
    pub(super) integers: Vec<bool>,
    floors: HashMap<Form, u32>,
}

impl Mixed {
    pub(super) fn forget(&mut self, mark: Mark) {
        self.integers.truncate(mark.variables);
        self.real_terms.truncate(mark.terms);
        if self.floors.len() > mark.floors {
            self.floors.retain(|_, id| (*id as usize) < mark.terms);
        }
    }

    pub(super) fn floors(&self) -> usize {
        self.floors.len()
    }

    /// Clearing denominators is optional. When it fits, an affine form
    /// over integer variables lies on an exact grid even if its syntactic
    /// sort is Real. Rounding bounds on that grid can expose an impossible
    /// equality without branching along an unbounded line of solutions.
    pub(super) fn integer_bound(&self, f: &Form, strict: bool) -> Option<Atom> {
        let scale = f.row.iter().try_fold(1i128, |d, &(v, c)| {
            if !self.integers[v as usize - 1] {
                return None;
            }
            (d / gcd(d, c.den)).checked_mul(c.den)
        })?;
        if scale == 1 {
            f.atom(strict, false).ok()
        } else {
            f.scaled(Number::integer(scale))
                .ok()?
                .atom(strict, false)
                .ok()
        }
    }

    pub(super) fn domain(&self, active: &[(&Atom, Expr)]) -> Domain<'_> {
        if self.integers.iter().all(|&b| !b) {
            Domain::Real
        } else if active.iter().all(|(a, _)| {
            !a.strict
                && a.bound.den == 1
                && a.row
                    .iter()
                    .all(|&(i, c)| self.integers[i as usize - 1] && c.den == 1)
        }) {
            Domain::Integer
        } else {
            Domain::Mixed(&self.integers)
        }
    }

    pub(super) fn integral(&self, values: &[Number]) -> bool {
        values.len() == self.integers.len() + 1
            && self
                .integers
                .iter()
                .zip(&values[1..])
                .all(|(&int, n)| !int || n.den == 1)
    }
}

impl Theory {
    pub(in crate::smtlib::import) fn numeric_sort(&self, sort: Sort) -> bool {
        match sort {
            Sort::Real => self.real,
            Sort::Int => !self.real || self.mixed.is_some(),
            _ => false,
        }
    }

    pub(in crate::smtlib::import) fn accepts(&self, id: u32, sort: Sort) -> bool {
        self.numeric_sort(sort) && (sort == Sort::Real || !self.real_term(id))
    }

    pub(super) fn real_term(&self, id: u32) -> bool {
        self.mixed
            .as_ref()
            .map_or(self.real, |m| m.real_terms[id as usize])
    }

    pub(super) fn is_real(&self, v: Val) -> bool {
        matches!(v, Val::Arithmetic(id) if self.real_term(id))
    }

    pub(super) fn promote(&mut self, v: Val) -> Result<Val, Error> {
        if let Val::Arithmetic(id) = v
            && self.mixed.is_some()
            && !self.real_term(id)
        {
            self.save(self.terms[id as usize].clone(), true)
        } else {
            Ok(v)
        }
    }
}

impl<'s> State<'_, 's> {
    pub(in crate::smtlib::import) fn promote_parameter(
        &mut self,
        v: Val,
        sort: Sort,
    ) -> Result<Val, Error> {
        if let (Sort::Term(sort), Val::Term(t)) = (sort, v) {
            return Ok(Val::Term(self.parts().coerce(t, sort)?));
        }
        if sort == Sort::Real
            && let Some(t) = &mut self.env.arithmetic
        {
            return t.promote(v);
        }
        Ok(v)
    }

    /// The graph of floor is q <= x < q+1, with q integral. The strict
    /// upper bound matters at negative integers as well as positive ones.
    fn floor_term(&mut self, f: &Form) -> Result<Val, Error> {
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        if self.model.is_some() || f.row.is_empty() {
            let value = evaluate(&f.row, &t.values)?.plus(f.offset)?;
            return t.save(Form::constant(Number::integer(value.floor())), false);
        }
        let m = t.mixed.as_ref().expect("mixed");
        if let Some(&v) = m.floors.get(f) {
            return Ok(Val::Arithmetic(v));
        }
        if f.offset.den == 1
            && f.row
                .iter()
                .all(|&(i, a)| a.den == 1 && m.integers[i as usize - 1])
        {
            return t.save(f.clone(), false);
        }
        let Val::Arithmetic(id) = t.fresh(None, false)? else {
            unreachable!()
        };
        let mut delta = Form::sum(&[f.clone(), t.terms[id as usize].clone()], true)?;
        let lo = self.arithmetic_atom(&delta.scaled(Number::MINUS_ONE)?, false)?;
        delta.offset = delta.offset.plus(Number::MINUS_ONE)?;
        let hi = self.arithmetic_atom(&delta, true)?;
        self.env.out.assertions.extend([lo, hi]);
        self.env
            .arithmetic
            .as_mut()
            .expect("arithmetic")
            .mixed
            .as_mut()
            .expect("mixed")
            .floors
            .insert(f.clone(), id);
        Ok(Val::Arithmetic(id))
    }

    pub(super) fn convert_number(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let &[(_, Val::Arithmetic(i))] = args else {
            return Err(sx.err(id, "expected a single numeric term"));
        };
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        if op == "to_real" {
            if t.real_term(i) {
                return Err(sx.err(id, "to_real requires an integer term"));
            }
            return t.promote(Val::Arithmetic(i));
        }
        let f = t.terms[i as usize].clone();
        let q = self.floor_term(&f)?;
        if op == "to_int" {
            Ok(q)
        } else {
            // The definition already forces q <= x.
            self.apply_arithmetic(sx, id, "<=", &[args[0], (id, q)])
        }
    }
}
