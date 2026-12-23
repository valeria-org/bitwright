//! Total interpretations of ground function calls. A row is keyed by
//! canonical ground values. The unobserved part of every function uses
//! the result sort's fixed inhabitant, also used by get-value.

use super::*;

type Entry<'a> = (&'a Vec<Id>, &'a Id);

impl Model {
    pub(super) fn atom(&mut self, ty: Sort, ordinal: u64) -> Result<Id, Error> {
        self.intern(Ground::Atom { ty, ordinal })
    }

    pub(in super::super) fn named_atom(&self, ty: Sort, name: &str) -> Option<Id> {
        let ordinal = name
            .strip_prefix("@bw!")?
            .split_once('!')?
            .1
            .parse::<u64>()
            .ok()?;
        if name != format!("@bw!{ty}!{ordinal}") {
            return None;
        }
        self.index.get(&Ground::Atom { ty, ordinal }).copied()
    }

    fn guard(
        &self,
        t: &Theory,
        params: &[String],
        args: &[Id],
        out: &mut String,
    ) -> Result<(), Error> {
        if params.len() > 1 {
            out.push_str("(and ");
        }
        for (j, (name, &v)) in params.iter().zip(args).enumerate() {
            if j != 0 {
                out.push(' ');
            }
            let _ = write!(out, "(= {name} ");
            self.print(t, v, out)?;
            out.push(')');
        }
        if params.len() > 1 {
            out.push(')');
        }
        Ok(())
    }

    // Balance long tables so their printed syntax remains shallow. Guards
    // are disjoint because each ground argument tuple has just one row.
    fn body(
        &self,
        t: &Theory,
        params: &[String],
        rows: &[Entry<'_>],
        default: Id,
        out: &mut String,
    ) -> Result<(), Error> {
        if rows.len() > 16 {
            let (first, rest) = rows.split_at(rows.len() / 2);
            out.push_str("(ite (or");
            for &(args, _) in first {
                out.push(' ');
                self.guard(t, params, args, out)?;
            }
            out.push_str(") ");
            self.body(t, params, first, default, out)?;
            out.push(' ');
            self.body(t, params, rest, default, out)?;
            out.push(')');
        } else {
            for &(args, &value) in rows {
                out.push_str("(ite ");
                self.guard(t, params, args, out)?;
                out.push(' ');
                self.print(t, value, out)?;
                out.push(' ');
            }
            self.print(t, default, out)?;
            out.extend(std::iter::repeat_n(')', rows.len()));
        }
        Ok(())
    }

    pub(super) fn print_functions(&self, t: &Theory, out: &mut String) -> Result<(), Error> {
        let mut names = Vec::new();
        let mut next = 0usize;
        for (sig, entries) in t.functions.iter().zip(&self.tables) {
            let _ = write!(out, "\n  (define-fun {} (", Symbol(&sig.name));
            for (i, &ty) in sig.params.iter().enumerate() {
                // In particular, never hide a constructor appearing in
                // the body of this definition behind a parameter name.
                while i == names.len() {
                    let name = format!("x!{next}");
                    next += 1;
                    if !t.symbols.contains_key(&name) && !t.types.contains_key(&name) {
                        names.push(name);
                    }
                }
                if i != 0 {
                    out.push(' ');
                }
                let _ = write!(out, "({} {})", names[i], Symbol(&t.sorts[ty].name));
            }
            let _ = write!(out, ") {} ", Symbol(&t.sorts[sig.result].name));
            let default = self.defaults[sig.result];
            let rows = entries
                .iter()
                .filter(|&(_, &v)| v != default)
                .collect::<Vec<_>>();
            self.body(t, &names[..sig.params.len()], &rows, default, out)?;
            out.push(')');
        }
        Ok(())
    }
}
