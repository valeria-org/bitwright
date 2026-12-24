//! Clauses of three or more literals, one after another in one vector: a two-word header (the
//! length, then flags and glue), then the literals. A clause is named by the place of its
//! header, so a visit costs one jump. (Binary clauses live in the watch lists alone.)

use super::Lit;

/// The place of a clause's header.
pub(super) type Cref = u32;

/// No clause: what a propagation that ignores none is given.
pub(super) const NO_CLAUSE: Cref = u32::MAX;

pub(super) const HEADER: usize = 2;
const LEARNT: u32 = 1;
pub(super) const GARBAGE: u32 = 2;
const TRIED: u32 = 4;
const MOVED: u32 = 8;
const USED_SHIFT: u32 = 4;
const USED_MASK: u32 = 3 << USED_SHIFT;
const GLUE_SHIFT: u32 = 8;

#[derive(Clone, Default)]
pub(super) struct Arena {
    pub(super) words: Vec<Lit>,
    /// Words of deleted clauses and of the cut ends of shortened ones.
    pub(super) wasted: usize,
}

impl Arena {
    pub(super) fn push(&mut self, lits: &[Lit], learnt: bool, glue: u32) -> Cref {
        let at = self.words.len() as Cref;
        self.words.reserve(HEADER + lits.len());
        self.words.push(Lit(lits.len() as u32));
        self.words
            .push(Lit((u32::from(learnt) * LEARNT) | (glue << GLUE_SHIFT)));
        self.words.extend_from_slice(lits);
        at
    }

    pub(super) fn len(&self, c: Cref) -> usize {
        self.words[c as usize].0 as usize
    }

    fn meta(&self, c: Cref) -> u32 {
        self.words[c as usize + 1].0
    }

    fn meta_mut(&mut self, c: Cref) -> &mut u32 {
        &mut self.words[c as usize + 1].0
    }

    pub(super) fn lits(&self, c: Cref) -> &[Lit] {
        let s = c as usize + HEADER;
        &self.words[s..s + self.len(c)]
    }

    pub(super) fn lits_mut(&mut self, c: Cref) -> &mut [Lit] {
        let s = c as usize + HEADER;
        let len = self.len(c);
        &mut self.words[s..s + len]
    }

    pub(super) fn is_learnt(&self, c: Cref) -> bool {
        self.meta(c) & LEARNT != 0
    }

    pub(super) fn is_garbage(&self, c: Cref) -> bool {
        self.meta(c) & GARBAGE != 0
    }

    /// Marks a clause deleted: propagation drops its watches as it meets them, and
    /// [`collect`](super::Solver::collect) takes back its space.
    pub(super) fn delete(&mut self, c: Cref) {
        debug_assert!(!self.is_garbage(c));
        self.wasted += HEADER + self.len(c);
        *self.meta_mut(c) |= GARBAGE;
    }

    /// Shortens a clause to its first `len` literals.
    pub(super) fn truncate(&mut self, c: Cref, len: usize) {
        self.wasted += self.len(c) - len;
        self.words[c as usize] = Lit(len as u32);
        let glue = self.glue(c).min(len as u32 - 1);
        if self.is_learnt(c) {
            self.set_glue(c, glue);
        }
    }

    pub(super) fn glue(&self, c: Cref) -> u32 {
        self.meta(c) >> GLUE_SHIFT
    }

    pub(super) fn set_glue(&mut self, c: Cref, glue: u32) {
        let m = self.meta_mut(c);
        *m = (*m & ((1 << GLUE_SHIFT) - 1)) | (glue << GLUE_SHIFT);
    }

    /// How many reductions the clause outlives without being used again (0 to 3).
    pub(super) fn used(&self, c: Cref) -> u32 {
        (self.meta(c) & USED_MASK) >> USED_SHIFT
    }

    pub(super) fn set_used(&mut self, c: Cref, used: u32) {
        let m = self.meta_mut(c);
        *m = (*m & !USED_MASK) | (used << USED_SHIFT);
    }

    /// Whether vivification has tried the clause since it was last changed.
    pub(super) fn tried(&self, c: Cref) -> bool {
        self.meta(c) & TRIED != 0
    }

    pub(super) fn set_tried(&mut self, c: Cref, tried: bool) {
        let m = self.meta_mut(c);
        *m = (*m & !TRIED) | (u32::from(tried) * TRIED);
    }

    /// An irredundant clause from now on.
    pub(super) fn keep(&mut self, c: Cref) {
        *self.meta_mut(c) &= ((1 << GLUE_SHIFT) - 1) & !LEARNT;
    }

    /// Copies a live clause to `to` once: its place there (`None` for a deleted clause).
    pub(super) fn move_to(&mut self, c: Cref, to: &mut Vec<Lit>) -> Option<Cref> {
        let meta = self.meta(c);
        if meta & GARBAGE != 0 {
            return None;
        }
        if meta & MOVED != 0 {
            return Some(self.words[c as usize].0);
        }
        let at = to.len() as Cref;
        let c = c as usize;
        let len = self.words[c].0 as usize;
        to.extend_from_slice(&self.words[c..c + HEADER + len]);
        self.words[c].0 = at;
        self.words[c + 1].0 |= MOVED;
        Some(at)
    }
}
