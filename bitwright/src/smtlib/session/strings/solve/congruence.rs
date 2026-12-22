//! Enforced equalities can contradict a disequality even when neither
//! side has a concrete value. Only use facts taken from forced literals.

use super::*;

fn root(parents: &mut [Id], mut i: Id) -> Id {
    while i != parents[i] {
        parents[i] = parents[parents[i]];
        i = parents[i];
    }
    i
}

fn join(parents: &mut [Id], a: Id, b: Id) -> bool {
    let a = root(parents, a);
    let b = root(parents, b);
    parents[a.max(b)] = a.min(b);
    a != b
}

impl Facts {
    pub(super) fn consistent(
        &self,
        t: &Terms,
        roots: &[Id],
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        if !self.units.iter().any(|&(i, yes)| yes && t[i].op == Op::Eq) {
            return Ok(true);
        }
        let order = t.order(roots, work)?;
        let mut parents = (0..t.nodes.len()).collect::<Vec<_>>();
        let mut polarity = [None, None];
        for &(i, yes) in &self.units {
            work.spend(1)?;
            if let Some(first) = polarity[yes as usize].replace(i) {
                join(&mut parents, i, first);
            }
            if yes && t[i].op == Op::Eq {
                let args = &t[i].args;
                for &j in &args[1..] {
                    work.spend(1)?;
                    join(&mut parents, args[0], j);
                }
            }
        }
        // Earlier uses may acquire new equal arguments from later nodes.
        // Missing a union only leaves a possible refutation to other passes.
        for _ in 0..4 {
            let mut signatures = HashMap::new();
            let mut changed = false;
            for &i in &order {
                let n = &t[i];
                if n.args.is_empty() {
                    continue;
                }
                work.spend(n.args.len() + 1)?;
                let a = n
                    .args
                    .iter()
                    .map(|&j| root(&mut parents, j))
                    .collect::<Vec<_>>();
                // Only applications have signatures. Compare the operation
                // itself before merging in case a future form has parameters.
                let key = (std::mem::discriminant(&n.op), n.sort, a);
                if let Some(other) = signatures.insert(key, i)
                    && n.op == t[other].op
                {
                    changed |= join(&mut parents, i, other);
                }
            }
            if !changed {
                break;
            }
        }
        if let [Some(a), Some(b)] = polarity
            && root(&mut parents, a) == root(&mut parents, b)
        {
            return Ok(false);
        }
        let mut values = HashMap::new();
        for i in order {
            work.spend(1)?;
            if let Some(v) = t.known(i)
                && t[i].sort != Sort::Reg
                && let Some(other) = values.insert(root(&mut parents, i), v)
                && !v.equivalent(other, work)?
            {
                return Ok(false);
            }
        }
        for &(i, yes) in &self.units {
            let a = &t[i].args;
            work.spend(a.len() + 1)?;
            let mut args = a.iter().map(|&j| root(&mut parents, j));
            match (&t[i].op, yes) {
                (Op::Eq, false) => {
                    let first = args.next();
                    if args.all(|j| Some(j) == first) {
                        return Ok(false);
                    }
                }
                (Op::Distinct, true) => {
                    let mut seen = std::collections::HashSet::new();
                    if args.any(|j| !seen.insert(j)) {
                        return Ok(false);
                    }
                }
                _ => {}
            }
        }
        Ok(true)
    }
}
