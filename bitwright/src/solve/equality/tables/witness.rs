//! After choosing table entries, check whether *any* interpretation of
//! the remaining free symbols can satisfy each clause. Different clauses
//! can use different interpretations here. This relaxation suffices for
//! refutation and avoids enumerating a product of unrelated witnesses.

use super::{Call, Mask, NONE, Result, Test, Var, Work, search::Plan};
use std::collections::BTreeSet;

pub(super) struct Program {
    inputs: Vec<Var>,
    steps: Vec<(Var, Call)>,
    test: Test,
}

pub(super) fn compile(
    terms: &[Option<Call>],
    clauses: &[Vec<Test>],
    k: usize,
    work: &mut Work<'_, '_>,
) -> Result<Vec<Vec<Program>>> {
    let mut groups = Vec::new();
    for clause in clauses {
        let mut programs = Vec::new();
        for &test in clause {
            let mut steps = Vec::new();
            let mut inputs = Vec::new();
            // The DAG order lets us close one cone without recursion.
            let mut need = BTreeSet::from([test.x, test.y]);
            while let Some(v) = need.pop_last() {
                work.reserve(1)?;
                if let Some(call) = terms[v] {
                    steps.push((v, call));
                    for a in call.args {
                        if a != NONE {
                            need.insert(a);
                        }
                    }
                } else if v >= k {
                    inputs.push(v);
                }
            }
            steps.reverse();
            programs.push(Program {
                inputs,
                steps,
                test,
            });
        }
        groups.push(programs);
    }
    Ok(groups)
}

impl Plan {
    /// A missing definition in the selected table leaves the clause
    /// possible. Ignore a literal only after exhausting *all* assignments
    /// to the free inputs of both terms, preserving repeated occurrences.
    pub(super) fn impossible(&self, m: &[Mask], work: &mut Work<'_, '_>) -> Result<bool> {
        let k = self.size;
        work.charge(m.len())?;
        let mut values: Vec<_> = (0..m.len()).collect();
        'clause: for group in &self.witnesses {
            for p in group {
                let Some(count) = k.checked_pow(p.inputs.len() as u32) else {
                    continue 'clause;
                };
                if count > 4096 {
                    continue 'clause;
                }
                'assignment: for mut code in 0..count {
                    work.charge(p.inputs.len() + p.steps.len() + 1)?;
                    for &v in &p.inputs {
                        values[v] = code % k;
                        code /= k;
                        if m[self.alias[v]] & (1 << values[v]) == 0 {
                            continue 'assignment;
                        }
                    }
                    for &(v, call) in &p.steps {
                        let [x, y, z] = call.args;
                        let mut idx = values[x];
                        if y != NONE {
                            idx = idx * k + values[y];
                        }
                        if z != NONE {
                            idx = idx * k + values[z];
                        }
                        let mask = m[self.cells[call.table][idx]];
                        if !mask.is_power_of_two() {
                            continue 'clause;
                        }
                        values[v] = mask.trailing_zeros() as usize;
                    }
                    let Test { x, y, equal } = p.test;
                    if (values[x] == values[y]) == equal {
                        continue 'clause;
                    }
                }
            }
            return Ok(true);
        }
        Ok(false)
    }
}
