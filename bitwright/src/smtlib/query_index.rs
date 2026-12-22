//! Filter stored function rows during one get-value command. A differing
//! constant input limb proves that the whole tuple cannot match. A match
//! here is only a candidate, and retains the ordinary typed equality test.

use std::collections::HashMap;

use super::{AppFunction, Env, Val};
use crate::{BitVec, Context, Expr};

pub(in crate::smtlib) struct Rows(HashMap<String, Group>);

struct Group {
    all: Vec<usize>,
    column: Option<Column>,
}

struct Column {
    arg: usize,
    limb: usize,
    entries: HashMap<BitVec, Vec<usize>>,
}

// Floating-point NaNs may compare equal despite distinct representations.
fn parts<'a>(env: &'a Env, v: &'a Val) -> &'a [Expr] {
    match v {
        Val::Bv(x) | Val::Bool(x) => std::slice::from_ref(x),
        Val::Wide(i) => &env.wides[*i as usize].limbs,
        _ => &[],
    }
}

impl Column {
    fn key(&self, cx: &Context, env: &Env, args: &[Val]) -> Option<BitVec> {
        let part = parts(env, args.get(self.arg)?).get(self.limb)?;
        cx.const_val(part.index())
    }

    fn build(cx: &Context, env: &Env, rows: &[usize]) -> Option<Self> {
        // A small sample favors a discriminating limb over a leading flag
        // or tag. It only chooses the column. Every row must have a literal
        // in that column, or we fall back to the full interpretation.
        const SAMPLE: usize = 8;
        let first = &env.apps[*rows.first()?].args;
        let limit = rows.len().min(SAMPLE);
        let mut best = None;
        let mut score = 1;
        'args: for (arg, value) in first.iter().enumerate() {
            'columns: for (limb, &x) in parts(env, value).iter().enumerate() {
                if cx.const_val(x.index()).is_none() {
                    continue;
                }
                let mut seen = [x; SAMPLE];
                let mut count = 1;
                for &k in &rows[1..limit] {
                    let part = *parts(env, env.apps[k].args.get(arg)?).get(limb)?;
                    if seen[..count].contains(&part) {
                        continue;
                    }
                    if cx.const_val(part.index()).is_none() {
                        continue 'columns;
                    }
                    seen[count] = part;
                    count += 1;
                }
                if count > score {
                    score = count;
                    best = Some((arg, limb));
                    if count == limit {
                        break 'args;
                    }
                }
            }
        }
        let (arg, limb) = best?;
        let mut index = Self {
            arg,
            limb,
            entries: HashMap::new(),
        };
        for &k in rows {
            let key = index.key(cx, env, &env.apps[k].args)?;
            index.entries.entry(key).or_default().push(k);
        }
        Some(index)
    }
}

impl Rows {
    pub(super) fn build(cx: &Context, env: &Env) -> Self {
        let mut groups: HashMap<&str, Vec<usize>> = HashMap::new();
        for (k, app) in env.apps.iter().enumerate() {
            if let AppFunction::Declared(name) = &app.function {
                groups.entry(name).or_default().push(k);
            }
        }
        Self(
            groups
                .into_iter()
                .map(|(name, all)| {
                    let column = Column::build(cx, env, &all);
                    (name.to_owned(), Group { all, column })
                })
                .collect(),
        )
    }

    pub(super) fn candidates(&self, cx: &Context, env: &Env, name: &str, args: &[Val]) -> &[usize] {
        let Some(group) = self.0.get(name) else {
            return &[];
        };
        if let Some(column) = &group.column
            && let Some(key) = column.key(cx, env, args)
        {
            return column.entries.get(&key).map_or(&[], Vec::as_slice);
        }
        &group.all
    }
}
