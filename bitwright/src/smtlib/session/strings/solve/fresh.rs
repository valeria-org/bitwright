//! Try distinct characters absent from all string constants. Only
//! replaying a candidate on the original assertions can establish SAT.
use super::*;

const ALPHABET: usize = 0x30000;

fn unused(t: &Terms, count: usize, work: &mut Work<'_>) -> Result<Vec<u32>, Unknown> {
    let strings = || {
        t.nodes.iter().filter_map(|n| match &n.op {
            Op::Const(Value::Str(s)) => Some(s),
            _ => None,
        })
    };
    work.spend(t.nodes.len() * 2)?;
    let mut total = 0;
    for s in strings() {
        total += s.len();
        if total > 2 * ALPHABET {
            return Ok(Vec::new());
        }
    }
    // With m literal positions, at most m candidate characters can be
    // occupied. Scan every literal or skip the probe altogether.
    let limit = (total + count).min(ALPHABET);
    work.spend(2 * total + count)?;
    let mut used = vec![0u64; limit.div_ceil(64)];
    for s in strings() {
        for &c in s.iter() {
            let i = c as usize;
            if i < limit {
                used[i / 64] |= 1u64 << (i % 64);
            }
        }
    }
    Ok((0..limit)
        .filter(|i| used[i / 64] & (1u64 << (i % 64)) == 0)
        .take(count)
        .map(|i| i as u32)
        .collect())
}

impl Problem<'_, '_> {
    pub(super) fn fresh(&mut self, free: &[usize]) -> Result<bool, Unknown> {
        if !(2..=16).contains(&free.len()) {
            return Ok(false);
        }
        let slots: Vec<_> = free
            .iter()
            .filter_map(|&i| match &self.model[i] {
                Value::Str(w) => Some((i, w.clone())),
                _ => None,
            })
            .collect();
        if slots.len() < 2 {
            return Ok(false);
        }
        let codes = unused(self.terms, slots.len(), self.work)?;
        if codes.len() != slots.len() {
            return Ok(false);
        }

        // A failed word search can still leave useful lengths in its
        // model. Also try one letter each and increasing lengths.
        let lengths = [
            vec![1; slots.len()],
            slots.iter().map(|(_, w)| w.len().max(1)).collect(),
            (1..=slots.len()).collect(),
        ];
        for (j, lens) in lengths.iter().enumerate() {
            if lengths[..j].contains(lens) || lens.iter().any(|&n| n > 4096) {
                continue;
            }
            for ((&(i, _), &c), &n) in slots.iter().zip(&codes).zip(lens) {
                self.work.spend(n)?;
                self.model[i] = Value::Str(vec![c; n].into());
            }
            if self.check()? {
                return Ok(true);
            }
        }
        for (i, w) in slots {
            self.model[i] = Value::Str(w);
        }
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn escaped_surrogates_are_individual_characters() {
        let mut t = Terms::default();
        let mut work = Work::new(u64::MAX, None);
        t.constant(Value::Str((0..=0xd800).collect::<Vec<_>>().into()));
        t.constant(Value::Str(Word::from([0xd802, 0xd803, 0x2ffff])));
        assert_eq!(unused(&t, 2, &mut work).unwrap(), [0xd801, 0xd804]);
        t.constant(Value::Str((0xd801..0x30000).collect::<Vec<_>>().into()));
        assert!(unused(&t, 2, &mut work).unwrap().is_empty());
    }
}
