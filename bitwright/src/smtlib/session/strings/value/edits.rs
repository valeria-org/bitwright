//! Equal-width first replacements can keep both the original word and a
//! sorted list of all matches, including overlaps. Only matches touching
//! the edit need to be reconsidered. All other operations can still use
//! the exact same contiguous character slice as an ordinary string.
use super::{Arc, Unknown, Work, matches};
use std::hash::{Hash, Hasher};
use std::ops::{Deref, Range};
use std::sync::OnceLock;

// Keep the representation bounded on dense matches and long edit chains.
const MAX_MATCHES: usize = 8192;
const MAX_PIECES: usize = 512;

#[derive(Clone, Debug)]
pub(in crate::smtlib) struct Word(Repr);

#[derive(Clone, Debug)]
enum Repr {
    Plain(Arc<[u32]>),
    Edited(Arc<Edited>),
}

#[derive(Debug)]
struct Edited {
    len: usize,
    pieces: Vec<Piece>,
    needle: Arc<[u32]>,
    starts: Vec<usize>,
    flat: OnceLock<Vec<u32>>,
}

// Pieces partition the word. Each extends from at up to the start of
// the next piece (or the word's end), drawing from data[offset..].
#[derive(Clone, Debug)]
struct Piece {
    at: usize,
    offset: usize,
    data: Arc<[u32]>,
}

fn visit(pieces: &[Piece], r: Range<usize>, mut emit: impl FnMut(&[u32])) {
    if r.is_empty() {
        return;
    }
    let mut i = pieces.partition_point(|p| p.at <= r.start) - 1;
    let mut pos = r.start;
    while pos < r.end {
        let p = &pieces[i];
        let end = pieces.get(i + 1).map_or(r.end, |q| q.at.min(r.end));
        let offset = p.offset + pos - p.at;
        emit(&p.data[offset..offset + end - pos]);
        pos = end;
        i += 1;
    }
}

fn collect_matches(hay: &[u32], needle: &[u32], offset: usize) -> Option<Vec<usize>> {
    let mut starts = Vec::new();
    matches(hay, needle, true, |at| {
        starts.push(offset + at);
        starts.len() <= MAX_MATCHES
    });
    (starts.len() <= MAX_MATCHES).then_some(starts)
}

impl Word {
    pub(in super::super) fn edited(&self) -> bool {
        matches!(self.0, Repr::Edited(_))
    }
    pub(in super::super) fn len(&self) -> usize {
        match &self.0 {
            Repr::Plain(s) => s.len(),
            Repr::Edited(e) => e.len,
        }
    }

    pub(in super::super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn visit(&self, r: Range<usize>, mut emit: impl FnMut(&[u32])) {
        match &self.0 {
            Repr::Plain(s) => emit(&s[r]),
            Repr::Edited(e) => visit(&e.pieces, r, emit),
        }
    }

    pub(super) fn slice(&self, r: Range<usize>) -> Self {
        if r == (0..self.len()) {
            return self.clone();
        }
        let mut out = Vec::with_capacity(r.len());
        self.visit(r, |s| out.extend_from_slice(s));
        out.into()
    }

    // An exact shortcut for model replay. A different layout is not proof
    // of inequality and always falls back to comparing character codes.
    pub(super) fn shared(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Repr::Plain(a), Repr::Plain(b)) => Arc::ptr_eq(a, b),
            (Repr::Edited(a), Repr::Edited(b)) => {
                Arc::ptr_eq(a, b)
                    || a.len == b.len
                        && a.pieces.len() == b.pieces.len()
                        && a.pieces.iter().zip(&b.pieces).all(|(p, q)| {
                            p.at == q.at && p.offset == q.offset && Arc::ptr_eq(&p.data, &q.data)
                        })
            }
            _ => false,
        }
    }

    pub(super) fn cost(&self) -> usize {
        match &self.0 {
            Repr::Plain(_) => 1,
            Repr::Edited(e) => e.pieces.len(),
        }
    }

    pub(super) fn index(&self, pattern: &Self, start: usize) -> Option<i128> {
        let (Repr::Edited(e), Repr::Plain(needle)) = (&self.0, &pattern.0) else {
            return None;
        };
        if !Arc::ptr_eq(needle, &e.needle) {
            return None;
        }
        let i = e.starts.partition_point(|&p| p < start);
        Some(e.starts.get(i).map_or(-1, |&p| p as i128))
    }

    pub(super) fn replace_first(
        &self,
        pattern: &Self,
        with: &Self,
        work: &mut Work<'_>,
    ) -> Result<Option<Self>, Unknown> {
        let (Repr::Plain(needle), Repr::Plain(replacement)) = (&pattern.0, &with.0) else {
            return Ok(None);
        };
        let n = needle.len();
        if n == 0 || n != replacement.len() || n > self.len() {
            return Ok(None);
        }
        let base;
        let found;
        let (old, starts) = match &self.0 {
            Repr::Plain(s) => {
                work.spend(s.len() + n)?;
                let Some(v) = collect_matches(s, needle, 0) else {
                    return Ok(None);
                };
                found = v;
                base = [Piece {
                    at: 0,
                    offset: 0,
                    data: s.clone(),
                }];
                (&base[..], &found)
            }
            Repr::Edited(e) if Arc::ptr_eq(&e.needle, needle) => {
                work.spend(e.pieces.len() + e.starts.len())?;
                (&e.pieces[..], &e.starts)
            }
            _ => return Ok(None),
        };
        let Some(&at) = starts.first() else {
            return Ok(Some(self.clone()));
        };
        let end = at + n;
        let len = self.len();
        let mut pieces = old[..old.partition_point(|p| p.at < at)].to_vec();
        pieces.push(Piece {
            at,
            offset: 0,
            data: replacement.clone(),
        });
        if end < len {
            let j = old.partition_point(|p| p.at <= end) - 1;
            let p = &old[j];
            pieces.push(Piece {
                at: end,
                offset: p.offset + end - p.at,
                data: p.data.clone(),
            });
            pieces.extend_from_slice(&old[j + 1..]);
        }
        if pieces.len() > MAX_PIECES {
            return Ok(None);
        }
        // A match is affected iff its start is in [at-(n-1), end).
        // There was no earlier match. Starts >= end are unchanged.
        let left = at.saturating_sub(n - 1);
        let right = (end + n - 1).min(len);
        work.spend(right - left + n)?;
        let mut window = Vec::with_capacity(right - left);
        visit(&pieces, left..right, |s| window.extend_from_slice(s));
        let Some(mut updated) = collect_matches(&window, needle, left) else {
            return Ok(None);
        };
        let tail = &starts[starts.partition_point(|&p| p < end)..];
        if updated.len() + tail.len() > MAX_MATCHES {
            return Ok(None);
        }
        updated.extend_from_slice(tail);
        Ok(Some(Self(Repr::Edited(Arc::new(Edited {
            len,
            pieces,
            needle: needle.clone(),
            starts: updated,
            flat: OnceLock::new(),
        })))))
    }
}

impl Deref for Word {
    type Target = [u32];
    fn deref(&self) -> &[u32] {
        match &self.0 {
            Repr::Plain(s) => s,
            Repr::Edited(e) => e.flat.get_or_init(|| {
                let mut out = Vec::with_capacity(e.len);
                visit(&e.pieces, 0..e.len, |s| out.extend_from_slice(s));
                out
            }),
        }
    }
}

impl AsRef<[u32]> for Word {
    fn as_ref(&self) -> &[u32] {
        self
    }
}
impl PartialEq for Word {
    fn eq(&self, other: &Self) -> bool {
        self.shared(other) || self.len() == other.len() && self.as_ref() == other.as_ref()
    }
}
impl Eq for Word {}
impl Hash for Word {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_ref().hash(state)
    }
}
impl From<Vec<u32>> for Word {
    fn from(s: Vec<u32>) -> Self {
        Self(Repr::Plain(s.into()))
    }
}
impl<const N: usize> From<[u32; N]> for Word {
    fn from(s: [u32; N]) -> Self {
        Self(Repr::Plain(s.into()))
    }
}
impl FromIterator<u32> for Word {
    fn from_iter<I: IntoIterator<Item = u32>>(s: I) -> Self {
        Self(Repr::Plain(s.into_iter().collect()))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Op, Value, apply, quote};
    use super::*;

    fn bits(i: u32, n: usize) -> Word {
        (0..n).map(|p| i >> p & 1).collect()
    }

    #[test]
    fn exact_overlaps_at_both_sides_of_each_edit() {
        let mut work = Work::new(u64::MAX, None);
        for n in 1..=3 {
            for p in 0..1 << n {
                let pattern = bits(p, n);
                for r in 0..1 << n {
                    let replacement = bits(r, n);
                    for i in 0..128 {
                        let mut word = bits(i, 7);
                        let mut expected = word.to_vec();
                        for _ in 0..3 {
                            if let Some(at) =
                                expected.windows(n).position(|s| s == pattern.as_ref())
                            {
                                expected[at..at + n].copy_from_slice(&replacement);
                            }
                            word = word
                                .replace_first(&pattern, &replacement, &mut work)
                                .unwrap()
                                .unwrap();
                            if let Repr::Edited(e) = &word.0 {
                                let starts: Vec<_> = expected
                                    .windows(n)
                                    .enumerate()
                                    .filter_map(|(j, s)| (s == pattern.as_ref()).then_some(j))
                                    .collect();
                                assert_eq!(e.starts, starts);
                            }
                            assert_eq!(word.as_ref(), expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn readback_and_replay_do_not_flatten_edits() {
        use Value::{Int, Str};
        let mut chars = vec![97; 8192];
        chars[50..54].copy_from_slice(&[0x2ffff; 4]);
        let base = Str(Word::from(chars.clone()));
        let pattern = Str(Word::from([0x2ffff; 2]));
        let replacement = Str(Word::from([0xd800, 92]));
        let args = [&base, &pattern, &replacement];
        assert!(apply(&Op::Replace, &args, &mut Work::new(1, None)).is_err());
        let mut work = Work::new(u64::MAX, None);
        let value = apply(&Op::Replace, &args, &mut work).unwrap();
        let other = apply(&Op::Replace, &args, &mut work).unwrap();
        chars[50..52].copy_from_slice(replacement.word());
        let mut small = Work::new(128, None);
        assert!(value.equivalent(&other, &mut small).unwrap());
        assert_eq!(value.text().unwrap(), quote(&chars));
        assert_eq!(apply(&Op::Len, &[&value], &mut small).unwrap(), Int(8192));
        assert_eq!(
            apply(&Op::Substr, &[&value, &Int(49), &Int(5)], &mut small)
                .unwrap()
                .word(),
            &chars[49..54]
        );
        for (start, ans) in [(-1, -1), (0, 52), (52, 52), (53, -1), (8193, -1)] {
            assert_eq!(
                apply(&Op::Index, &[&value, &pattern, &Int(start)], &mut small).unwrap(),
                Int(ans)
            );
        }
        let Repr::Edited(e) = &value.string().0 else {
            panic!("expected shared edit")
        };
        assert!(e.flat.get().is_none());
        assert_eq!(value, Str(Word::from(chars)));
    }
}
