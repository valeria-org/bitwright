//! A compact per-node cache for the linear and xor passes' forms: a constant and terms, each an
//! atom with a coefficient (a mask, for xor). A `BitVec` takes 72 bytes whatever its width, so a
//! form of width up to 64 keeps its constant and coefficients as words, the terms in one arena
//! (16 bytes a term instead of 80); a wider form is kept whole. A read rebuilds the same form.
//! And the sums over a pass's cap on terms, each with all of its terms ([`Whole`]).

use super::{Fin, Stop};
use crate::engine::budget::{Counter, Meter};
use crate::hash::IdMap;
use crate::{BitVec, Width};

/// A form's parts: its constant, its terms in order, and its finality.
pub(crate) trait Parts: Clone {
    fn parts(&self) -> (&BitVec, &[(u32, BitVec)], Fin);
    fn from_parts(konst: BitVec, terms: Vec<(u32, BitVec)>, fin: Fin) -> Self;
}

enum Entry<F> {
    /// Width up to 64; the terms are `arena[start..start + len]`.
    Narrow {
        konst: u64,
        start: usize,
        len: u32,
        width: Width,
        fin: Fin,
    },
    Wide(Box<F>),
}

/// Forms per node.
pub(crate) struct FormCache<F> {
    map: IdMap<u32, Entry<F>>,
    arena: Vec<(u32, u64)>,
}

impl<F> Default for FormCache<F> {
    fn default() -> Self {
        FormCache {
            map: IdMap::default(),
            arena: Vec::new(),
        }
    }
}

impl<F: Parts> FormCache<F> {
    pub(super) fn term_count(&self, i: u32) -> usize {
        match self.map.get(&i) {
            Some(Entry::Narrow { len, .. }) => *len as usize,
            Some(Entry::Wide(form)) => form.parts().1.len(),
            None => 0,
        }
    }

    pub(super) fn contains(&self, i: u32) -> bool {
        self.map.contains_key(&i)
    }

    pub(super) fn insert(&mut self, i: u32, f: F) {
        let (konst, terms, fin) = f.parts();
        let width = konst.width();
        let e = if width.bits() <= 64 {
            let start = self.arena.len();
            self.arena
                .extend(terms.iter().map(|(a, c)| (*a, c.limbs()[0])));
            Entry::Narrow {
                konst: konst.limbs()[0],
                start,
                len: terms.len() as u32,
                width,
                fin,
            }
        } else {
            Entry::Wide(Box::new(f))
        };
        self.map.insert(i, e);
    }

    /// The form of node `i`, if cached.
    pub(super) fn get(&self, i: u32) -> Option<F> {
        Some(match self.map.get(&i)? {
            &Entry::Narrow {
                konst,
                start,
                len,
                width,
                fin,
            } => {
                let v = |x: u64| BitVec::from_canonical_u64(width, x);
                let terms = self.arena[start..start + len as usize]
                    .iter()
                    .map(|&(a, c)| (a, v(c)))
                    .collect();
                F::from_parts(v(konst), terms, fin)
            }
            Entry::Wide(f) => (**f).clone(),
        })
    }
}

/// The terms of a cached form, as it keeps them.
enum Terms<'a> {
    Narrow(&'a [(u32, u64)], Width),
    Wide(&'a [(u32, BitVec)]),
}

impl Terms<'_> {
    fn len(&self) -> usize {
        match self {
            Terms::Narrow(t, _) => t.len(),
            Terms::Wide(t) => t.len(),
        }
    }

    fn atom(&self, k: usize) -> u32 {
        match self {
            Terms::Narrow(t, _) => t[k].0,
            Terms::Wide(t) => t[k].0,
        }
    }

    fn get(&self, k: usize) -> (u32, BitVec) {
        match self {
            Terms::Narrow(t, w) => (t[k].0, BitVec::from_canonical_u64(*w, t[k].1)),
            Terms::Wide(t) => t[k],
        }
    }

    /// Whether `atom` is among the terms (they are sorted by atom).
    fn has(&self, atom: u32) -> bool {
        let (mut lo, mut hi) = (0, self.len());
        while lo < hi {
            let mid = (lo + hi) / 2;
            match self.atom(mid).cmp(&atom) {
                std::cmp::Ordering::Equal => return true,
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
            }
        }
        false
    }
}

impl<F: Parts> FormCache<F> {
    /// The parts of the form of node `i`, if cached, read where they are kept.
    fn parts_of(&self, i: u32) -> Option<(BitVec, Terms<'_>, Fin)> {
        Some(match self.map.get(&i)? {
            &Entry::Narrow {
                konst,
                start,
                len,
                width,
                fin,
            } => (
                BitVec::from_canonical_u64(width, konst),
                Terms::Narrow(&self.arena[start..start + len as usize], width),
                fin,
            ),
            Entry::Wide(f) => {
                let (konst, terms, fin) = f.parts();
                (*konst, Terms::Wide(terms), fin)
            }
        })
    }
}

/// How a pass's forms add up.
pub(crate) trait Sum: Parts {
    /// The coefficient of an atom two summands give the coefficients `a` and `b`.
    fn join(a: &BitVec, b: &BitVec) -> BitVec;
    /// The coefficient of an atom with the coefficient `inner` in a sum that has the
    /// coefficient `outer` (the constant of that sum is scaled the same way).
    fn scale(outer: &BitVec, inner: &BitVec) -> BitVec;
}

/// The most terms of a whole form.
pub(crate) const MAX_WHOLE_TERMS: usize = 1024;

/// The sums over a pass's cap on terms. Such a sum is an atom of the forms over it, which keeps
/// every node's form small, and so a term over it cannot meet a term inside it. Each one keeps
/// its *whole* form here: its terms with the sums over the cap among their atoms taken apart in
/// turn, up to [`MAX_WHOLE_TERMS`] terms (a larger one keeps none, and is an atom and no more).
/// A sum of two forms looks into these for terms that meet out of sight, and only then is
/// taken apart: a sum in which nothing meets costs what it did.
///
/// Reads are billed before expanding a vector or searching its entries.
pub(crate) struct Whole<F> {
    forms: FormCache<F>,
    /// The sums over the cap in which terms met: the pass writes these out again.
    met: IdMap<u32, ()>,
}

impl<F> Default for Whole<F> {
    fn default() -> Self {
        Whole {
            forms: FormCache::default(),
            met: IdMap::default(),
        }
    }
}

impl<F: Sum> Whole<F> {
    /// The atoms of `form` that have a whole form.
    fn over(&self, form: &F) -> Vec<u32> {
        if self.forms.map.is_empty() {
            return Vec::new();
        }
        let atoms = form.parts().1.iter().map(|t| t.0);
        atoms.filter(|&a| self.forms.contains(a)).collect()
    }

    /// `form` with every sum over the cap among its atoms taken apart (one level is all: a
    /// whole form has none), and whether two of the terms that gives were of one atom; `None`
    /// when it is over [`MAX_WHOLE_TERMS`] terms, or twice that before they are put together.
    fn expand(
        &self,
        form: &F,
        read: &mut impl FnMut(usize) -> Result<(), Stop>,
    ) -> Result<Option<(F, bool)>, Stop> {
        let (konst, terms, fin) = form.parts();
        let (mut konst, mut fin) = (*konst, fin);
        read(terms.len())?;
        let mut all: Vec<(u32, BitVec)> = Vec::with_capacity(terms.len());
        for &(a, k) in terms {
            let Some((c, inside, f)) = self.forms.parts_of(a) else {
                all.push((a, k));
                continue;
            };
            if all.len() + inside.len() > 2 * MAX_WHOLE_TERMS {
                return Ok(None);
            }
            read(inside.len())?;
            konst = F::join(&konst, &F::scale(&k, &c));
            all.extend((0..inside.len()).map(|j| {
                let (x, c) = inside.get(j);
                (x, F::scale(&k, &c))
            }));
            fin = fin.and(f);
        }
        all.sort_unstable_by_key(|t| t.0);
        let mut met = false;
        let mut out: Vec<(u32, BitVec)> = Vec::with_capacity(all.len());
        for (a, k) in all {
            match out.last_mut() {
                Some(last) if last.0 == a => {
                    last.1 = F::join(&last.1, &k);
                    met = true;
                }
                _ => out.push((a, k)),
            }
        }
        out.retain(|t| !t.1.is_zero());
        Ok((out.len() <= MAX_WHOLE_TERMS).then(|| (F::from_parts(konst, out, fin), met)))
    }

    /// `form` with every sum over the cap among its atoms taken apart, whether or not terms
    /// meet in it; `None` when it has none (or taken apart is over [`MAX_WHOLE_TERMS`] terms).
    pub(super) fn apart(
        &self,
        form: &F,
        read: &mut impl FnMut(usize) -> Result<(), Stop>,
    ) -> Result<Option<F>, Stop> {
        if self.over(form).is_empty() {
            return Ok(None);
        }
        Ok(self.expand(form, read)?.map(|(whole, _)| whole))
    }

    /// `sum`, the sum of the forms `a` and `b`, taken apart where terms meet in it out of
    /// sight: a term of one operand is inside a sum over the cap that is an atom of the other,
    /// or two such sums, one of each operand, have a term of one atom. `None` when none does
    /// (or the sum taken apart is over [`MAX_WHOLE_TERMS`] terms): `sum` is the form then.
    pub(super) fn meeting(
        &self,
        a: &F,
        b: &F,
        sum: &F,
        read: &mut impl FnMut(usize) -> Result<(), Stop>,
    ) -> Result<Option<F>, Stop> {
        let (oa, ob) = (self.over(a), self.over(b));
        if oa.is_empty() && ob.is_empty() {
            return Ok(None);
        }
        // A search reads about as many terms as the whole form's length has bits.
        let mut inside = |over: &[u32], other: &F| -> Result<bool, Stop> {
            for &o in over {
                let (_, terms, _) = self.forms.parts_of(o).expect("it has a whole form");
                let cost = terms.len().max(1).ilog2() as usize + 1;
                for t in other.parts().1 {
                    read(cost)?;
                    if terms.has(t.0) {
                        return Ok(true);
                    }
                }
            }
            Ok(false)
        };
        let distinct = match (oa.first(), ob.first()) {
            (Some(a), Some(b)) => a != b || oa.len() > 1 || ob.len() > 1,
            _ => false,
        };
        let may = distinct || inside(&oa, b)? || inside(&ob, a)?;
        if !may {
            return Ok(None);
        }
        Ok(self
            .expand(sum, read)?
            .and_then(|(whole, met)| met.then_some(whole)))
    }

    /// Keeps the whole form of `i`, a sum over the cap whose form is `form`, unless it is over
    /// [`MAX_WHOLE_TERMS`] terms; terms `met` in `form`, or meet as it is taken apart.
    pub(super) fn keep(
        &mut self,
        i: u32,
        form: F,
        met: bool,
        read: &mut impl FnMut(usize) -> Result<(), Stop>,
    ) -> Result<(), Stop> {
        let (whole, met) = if self.over(&form).is_empty() {
            read(form.parts().1.len())?;
            (form, met)
        } else {
            match self.expand(&form, read)? {
                Some((whole, inside)) => (whole, met || inside),
                None => return Ok(()),
            }
        };
        self.forms.insert(i, whole);
        if met {
            self.met.insert(i, ());
        }
        Ok(())
    }

    /// The whole form of `i`, when `i` is a sum over the cap in which terms met.
    pub(super) fn met(
        &self,
        i: u32,
        read: impl FnOnce(usize) -> Result<(), Stop>,
    ) -> Result<Option<F>, Stop> {
        if !self.met.contains_key(&i) {
            return Ok(None);
        }
        read(self.forms.term_count(i))?;
        Ok(self.forms.get(i))
    }
}

/// Batches term reads while retaining unused credit across nodes in a pass.
#[derive(Default)]
pub(super) struct TermWork {
    credit: usize,
}

impl TermWork {
    pub(super) fn charge(
        &mut self,
        meter: &mut Meter<'_>,
        terms: usize,
        batch: usize,
    ) -> Result<(), Stop> {
        if terms <= self.credit {
            self.credit -= terms;
            return Ok(());
        }
        let needed = terms - self.credit;
        let units = needed.div_ceil(batch);
        meter.charge(Counter::PassWork, units as u64)?;
        self.credit = units * batch - needed;
        Ok(())
    }
}

/// A pass's forms for a call: the cache of the forms of nodes, and the whole forms of the
/// sums that are kept beyond the cap on terms.
pub(crate) struct Forms<F> {
    /// The linear pass's forms, per node.
    pub(crate) cache: FormCache<F>,
    /// The linear pass's sums over its cap on terms, whole (see `pass::forms::Whole`).
    pub(crate) whole: Whole<F>,
    pub(super) term_work: TermWork,
}

impl<F> Default for Forms<F> {
    fn default() -> Self {
        Forms {
            cache: Default::default(),
            whole: Default::default(),
            term_work: Default::default(),
        }
    }
}
