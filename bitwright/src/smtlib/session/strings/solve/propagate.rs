//! Propagate constants along asserted equalities before expanding a
//! word equation. The expression graph is acyclic, but equalities can
//! introduce cycles. A node is queued only when its value becomes known.
use super::*;

struct Watch {
    count: usize,
    users: Vec<Id>,
    equal: Vec<Id>,
}

impl Facts {
    pub(super) fn propagate(
        &mut self,
        terms: &Terms,
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        let mut pairs = Vec::new();
        let mut roots = Vec::new();
        for &(id, pos) in &self.units {
            if !pos || terms[id].op != Op::Eq {
                continue;
            }
            for pair in terms[id].args.windows(2) {
                let (x, y) = (pair[0], pair[1]);
                if terms[x].sort == Sort::Reg {
                    continue;
                }
                pairs.push((x, y));
                roots.extend([x, y]);
            }
        }
        if pairs.is_empty() {
            return Ok(true);
        }
        let mut watch: Vec<_> = terms
            .nodes
            .iter()
            .map(|n| Watch {
                count: n.args.len(),
                users: vec![],
                equal: vec![],
            })
            .collect();
        let mut ready = Vec::new();
        let mut values = vec![None; terms.nodes.len()];
        for (x, y) in pairs {
            watch[x].equal.push(y);
            watch[y].equal.push(x);
        }
        for id in terms.order(&roots, work)? {
            let n = &terms[id];
            match &n.op {
                Op::Var(i) => {
                    if let Some(v) = &self.fixed[*i] {
                        ready.push((id, v.clone()));
                    }
                }
                Op::Const(v) => ready.push((id, v.clone())),
                _ => {
                    for &arg in n.args.iter() {
                        watch[arg].users.push(id);
                    }
                }
            }
        }
        while let Some((id, v)) = ready.pop() {
            work.spend(1)?;
            if let Some(old) = &values[id] {
                if !v.equivalent(old, work)? {
                    return Ok(false);
                }
                continue;
            }
            if let Op::Var(i) = terms[id].op
                && !self.set(i, &v)
            {
                return Ok(false);
            }
            // Only propagate unique preimages. For example, to_code = -1
            // also admits the empty word and every multi-character word.
            match (&terms[id].op, &v) {
                (Op::ToCode, Value::Int(code)) if *code != -1 => {
                    if !(0..=0x2ffff).contains(code) {
                        return Ok(false);
                    }
                    ready.push((terms[id].args[0], Value::Str(Word::from([*code as u32]))));
                }
                (Op::FromCode, Value::Str(w)) if !w.is_empty() => {
                    if w.len() != 1 {
                        return Ok(false);
                    }
                    ready.push((terms[id].args[0], Value::Int(w[0] as i128)));
                }
                (Op::FromInt, Value::Str(w)) if !w.is_empty() => {
                    let k = value::apply(&Op::ToInt, &[&v], work)?;
                    // Re-evaluating the parent checks the decimal spelling
                    // and rejects leading zeroes or non-digits.
                    ready.push((terms[id].args[0], k));
                }
                (Op::ToInt, Value::Int(k)) if *k < -1 => return Ok(false),
                (Op::Len, Value::Int(k)) if *k < 0 => return Ok(false),
                (Op::Len, Value::Int(0)) => {
                    ready.push((terms[id].args[0], Value::Str(Word::from([]))));
                }
                _ => {}
            }
            for &next in &watch[id].equal {
                if let Some(old) = &values[next] {
                    if !v.equivalent(old, work)? {
                        return Ok(false);
                    }
                } else {
                    ready.push((next, v.clone()));
                }
            }
            values[id] = Some(v);
            for parent in std::mem::take(&mut watch[id].users) {
                watch[parent].count -= 1;
                if watch[parent].count == 0 {
                    let n = &terms[parent];
                    work.spend(n.args.len())?;
                    let args = n
                        .args
                        .iter()
                        .map(|&a| values[a].as_ref().unwrap())
                        .collect::<Vec<_>>();
                    ready.push((parent, value::apply(&n.op, &args, work)?));
                }
            }
        }
        Ok(true)
    }
}
