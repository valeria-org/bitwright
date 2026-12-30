//! Many short lists in one vector: what follows from each literal ([`Solver::bins`] and
//! [`Solver::longs`]). A list that outgrows its place moves to the end with twice the room, so
//! building a formula's lists allocates only as the one vector grows, and a solver is dropped
//! or cloned as a few vectors are. The order within a list is that of a vector of its own.
//!
//! [`Solver::bins`]: super::Solver
//! [`Solver::longs`]: super::Solver

/// The room of a list's first place.
const FIRST: u32 = 4;

#[derive(Copy, Clone, Default)]
struct Place {
    at: u32,
    len: u32,
    room: u32,
}

/// Lists, by number. The places left behind by lists that moved are at most as large as those
/// in use.
#[derive(Clone)]
pub(super) struct Lists<T> {
    items: Vec<T>,
    places: Vec<Place>,
}

impl<T> Default for Lists<T> {
    fn default() -> Self {
        Lists {
            items: Vec::new(),
            places: Vec::new(),
        }
    }
}

impl<T: Copy> Lists<T> {
    /// `n` more lists, empty.
    pub(super) fn add(&mut self, n: usize) {
        self.places.resize(self.places.len() + n, Place::default());
    }

    /// Expects `n` more items.
    pub(super) fn reserve(&mut self, n: usize) {
        self.items.reserve(n);
    }

    /// The number of lists.
    pub(super) fn count(&self) -> usize {
        self.places.len()
    }

    pub(super) fn of(&self, list: usize) -> &[T] {
        &self.items[self.range(list)]
    }

    pub(super) fn of_mut(&mut self, list: usize) -> &mut [T] {
        let range = self.range(list);
        &mut self.items[range]
    }

    /// Where the list is in [`items`](Self::items). It stays there while other lists grow.
    pub(super) fn range(&self, list: usize) -> core::ops::Range<usize> {
        let p = self.places[list];
        p.at as usize..p.at as usize + p.len as usize
    }

    /// The items of every list, by [`range`](Self::range).
    pub(super) fn items(&mut self) -> &mut [T] {
        &mut self.items
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &[T]> + Clone {
        (0..self.places.len()).map(|i| self.of(i))
    }

    #[inline]
    pub(super) fn push(&mut self, list: usize, x: T) {
        let p = self.places[list];
        if p.len == p.room {
            self.grow(list, x);
        }
        let p = &mut self.places[list];
        self.items[p.at as usize + p.len as usize] = x;
        p.len += 1;
    }

    /// More room for a full list, filled with copies of `x`.
    #[cold]
    fn grow(&mut self, list: usize, x: T) {
        let p = &mut self.places[list];
        let from = p.at as usize..p.at as usize + p.len as usize;
        p.room = (p.room * 2).max(FIRST);
        if from.end != self.items.len() {
            p.at = u32::try_from(self.items.len()).expect("fewer than 2^32 watches");
            self.items.extend_from_within(from);
        }
        self.items.resize(p.at as usize + p.room as usize, x);
    }

    /// Leaves the first `len` items.
    pub(super) fn truncate(&mut self, list: usize, len: usize) {
        let p = &mut self.places[list];
        p.len = p.len.min(len as u32);
    }

    /// Leaves the items `keep` is true of.
    pub(super) fn retain(&mut self, list: usize, mut keep: impl FnMut(&mut T) -> bool) {
        let mut out = 0;
        let items = self.of_mut(list);
        for i in 0..items.len() {
            if keep(&mut items[i]) {
                items[out] = items[i];
                out += 1;
            }
        }
        self.truncate(list, out);
    }

    /// Takes out the item at `at`; the last one takes its place.
    pub(super) fn swap_remove(&mut self, list: usize, at: usize) {
        let items = self.of_mut(list);
        let last = items.len() - 1;
        items[at] = items[last];
        self.truncate(list, last);
    }

    /// Empties every list.
    pub(super) fn clear(&mut self) {
        self.items.clear();
        self.places.fill(Place::default());
    }
}

#[cfg(test)]
mod tests {
    use super::Lists;

    /// Against vectors, by every operation, in an order that makes lists move past each other.
    #[test]
    fn lists_are_vectors() {
        let mut lists = Lists::default();
        let mut vecs: Vec<Vec<u32>> = vec![Vec::new(); 9];
        lists.add(4);
        lists.add(5);
        let mut state = 7u64;
        let mut next = |n: usize| {
            state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(11);
            (state >> 33) as usize % n
        };
        for step in 0..20_000u32 {
            let i = next(9);
            match next(40) {
                0 => {
                    let n = next(12);
                    lists.truncate(i, n);
                    vecs[i].truncate(n);
                }
                1 => {
                    lists.retain(i, |x| {
                        *x += 1;
                        *x % 3 != 0
                    });
                    vecs[i].retain_mut(|x| {
                        *x += 1;
                        *x % 3 != 0
                    });
                }
                2 if !vecs[i].is_empty() => {
                    let at = next(vecs[i].len());
                    lists.swap_remove(i, at);
                    vecs[i].swap_remove(at);
                }
                3 if next(40) == 0 => {
                    lists.clear();
                    vecs.iter_mut().for_each(Vec::clear);
                }
                _ => {
                    lists.push(i, step);
                    vecs[i].push(step);
                }
            }
            assert!(lists.iter().eq(vecs.iter().map(Vec::as_slice)));
        }
        assert!(lists.items.len() < 16 * 20_000);
    }
}
