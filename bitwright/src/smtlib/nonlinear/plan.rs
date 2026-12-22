//! Eliminate definitions forced by the top-level conjunction. Assign each
//! product the largest input column it uses. An equation for input i can
//! depend only on columns of smaller rank, so expanding the resulting
//! definitions cannot introduce a cycle. Keep the equations in the query.
use super::{Expr, Factors, Form, IdSet, Literal, Number, Problem, Products, Rc, Unknown, Work};

#[derive(Clone, Default)]
pub(super) enum Definition {
    #[default]
    Input,
    Sum(Form),
    Product(Rc<Factors>),
}
pub(super) type Plan = Vec<(usize, Definition)>;

impl Products {
    pub(super) fn plan(
        &self,
        p: &Problem<'_>,
        roots: &[Expr],
        live: &[bool],
        work: &mut Work<'_>,
    ) -> Result<Plan, Unknown> {
        let mut rank: Vec<_> = (0..live.len()).collect();
        let mut defs = vec![Definition::Input; live.len()];
        for (i, key) in &self.rows {
            if !live[*i as usize] {
                continue;
            }
            work.charge(1 + key.0.row.len() + key.1.row.len())?;
            let k = *i as usize;
            rank[k] = key
                .0
                .row
                .iter()
                .chain(key.1.row.iter())
                .map(|&(v, _)| rank[v as usize])
                .max()
                .expect("nonconstant");
            defs[k] = Definition::Product(key.clone());
        }
        let mut seen = IdSet::default();
        let mut todo: Vec<_> = roots.iter().map(|e| Literal(e.index(), true)).collect();
        while let Some(l) = todo.pop() {
            work.step()?;
            if !seen.insert(u64::from(l.0) * 2 + u64::from(l.1)) {
                continue;
            }
            if let Some(eq) = p.equation(l) {
                work.charge(eq.row.len())?;
                let Some(&(v, c)) = eq.row.iter().max_by_key(|(i, _)| rank[*i as usize]) else {
                    continue;
                };
                let k = v as usize;
                if !matches!(defs[k], Definition::Input)
                    || !matches!(c, Number::ONE | Number::MINUS_ONE)
                    || !eq.row.iter().all(|&(i, _)| i == v || rank[i as usize] < k)
                {
                    continue;
                }
                let mut row = Vec::new();
                for &(i, a) in eq.row.iter() {
                    if i != v {
                        row.push((i, a));
                    }
                }
                if let Ok(offset) = eq.bound.negate()
                    && let Ok(f) = (Form {
                        row: row.into(),
                        offset,
                    })
                    .scaled(if c == Number::ONE {
                        Number::MINUS_ONE
                    } else {
                        Number::ONE
                    })
                {
                    defs[k] = Definition::Sum(f);
                }
            } else if let Some(kids) = p.split(l, true) {
                todo.extend(kids);
            }
        }
        let mut plan: Plan = defs
            .into_iter()
            .enumerate()
            .filter(|(i, _)| live[*i])
            .collect();
        plan.sort_unstable_by_key(|(i, d)| (rank[*i], matches!(d, Definition::Product(_)), *i));
        Ok(plan)
    }
}
