//! Unit propagation: two watched literals with blockers for clauses of three or more
//! literals, and plain implication lists for binary ones.

use super::arena::{Cref, GARBAGE, HEADER, NO_CLAUSE};
use super::{Assigned, Conflict, Lit, ORDERED, Reason, Solver, Value, Watch};

/// The value of a variable that makes `l` true.
fn truth(l: Lit) -> [Value; 2] {
    if l.is_neg() {
        [Value::False, Value::True]
    } else {
        [Value::True, Value::False]
    }
}

impl Solver {
    pub(super) fn assign(&mut self, l: Lit, reason: Reason) {
        let v = l.var() as usize;
        self.values[v] = truth(l);
        self.vars[v] = Assigned {
            level: self.trail_lim.len() as u32,
            reason,
            at: self.trail.len() as u32,
        };
        self.trail.push(l);
    }

    /// Unit propagation from `qhead`: the conflicting clause, if any.
    pub(super) fn propagate(&mut self) -> Option<Conflict> {
        self.propagate_until(u64::MAX)
    }

    /// Complete each literal's watch list before pausing, leaving the remaining trail queued.
    pub(super) fn propagate_until(&mut self, stop: u64) -> Option<Conflict> {
        let before = self.propagations;
        let room = stop.saturating_sub(before);
        let (conflict, done) = self.unit_propagation::<false>(room, NO_CLAUSE);
        self.propagations += done;
        conflict
    }

    /// Propagation of an inprocessing step, as if the clause `ignore` were not there. It is
    /// charged through [`ticks`](Self::ticks), not as propagations of the search.
    pub(super) fn probe(&mut self, ignore: Cref) -> Option<Conflict> {
        self.unit_propagation::<true>(u64::MAX, ignore).0
    }

    /// The conflict and the number of literals propagated, at most `room`.
    fn unit_propagation<const PROBE: bool>(
        &mut self,
        room: u64,
        ignore: Cref,
    ) -> (Option<Conflict>, u64) {
        let level = self.trail_lim.len() as u32;
        // On a mixed trail an implied literal is of the highest level of the false ones.
        let mixed = self.mixed != ORDERED;
        let mut lower = false;
        let opening = self.pace.opening.is_some();
        let Solver {
            arena,
            bins,
            longs,
            values,
            vars,
            trail,
            ..
        } = self;
        let words = &mut arena.words[..];
        let values = &mut values[..];
        let vars = &mut vars[..];
        let start = self.qhead;
        let end = usize::try_from(room).map_or(usize::MAX, |r| start.saturating_add(r));
        let mut at = start;
        let mut ticks = 0u64;
        let mut conflict = None;
        while at < trail.len() && at < end {
            let p = trail[at];
            at += 1;
            let false_lit = !p;
            let p_level = if mixed {
                vars[p.var() as usize].level
            } else {
                level
            };
            lower |= p_level < level;
            // Binary clauses with ¬p: the other literal holds.
            let bins = bins.of(p.0 as usize);
            for b in bins {
                let q = b.lit();
                let v = q.var() as usize;
                match values[v][usize::from(q.is_neg())] {
                    Value::True => {}
                    Value::Unset => {
                        values[v] = truth(q);
                        vars[v] = Assigned {
                            level: p_level,
                            reason: Reason::binary(b.seen_from(false_lit)),
                            at: trail.len() as u32,
                        };
                        trail.push(q);
                    }
                    Value::False => {
                        conflict = Some(Conflict::Binary(q, b.seen_from(false_lit)));
                        break;
                    }
                }
            }
            // About one cache line of the lists per tick, and one per clause visited.
            ticks += 1 + (bins.len() as u64 >> 4);
            if conflict.is_some() {
                break;
            }
            // (No watch comes into this list meanwhile, so it stays in its place: a new watch
            // is of a literal that is not false, and this list's is.)
            let list = longs.range(p.0 as usize);
            ticks += list.len() as u64 >> 3;
            let mut out = list.start;
            let mut i = list.start;
            while i < list.end {
                let ws = longs.items();
                let w = ws[i];
                i += 1;
                if values.as_flattened()[w.blocker.0 as usize] == Value::True {
                    ws[out] = w;
                    out += 1;
                    continue;
                }
                ticks += 1;
                let [len, meta, rest @ ..] = &mut words[w.clause as usize..] else {
                    unreachable!("a clause has a header")
                };
                if meta.0 & GARBAGE != 0 {
                    continue;
                }
                if PROBE && w.clause == ignore {
                    ws[out] = w;
                    out += 1;
                    continue;
                }
                // Put the falsified watch second. The first is the implied literal if the
                // search for a replacement fails.
                let [a, b, others @ ..] = &mut rest[..len.0 as usize] else {
                    unreachable!("two watches")
                };
                // Each live watch belongs to the first two slots. Cancel the known literal
                // to recover the other without branching.
                debug_assert!(*a == false_lit || *b == false_lit);
                let first = Lit(a.0 ^ b.0 ^ false_lit.0);
                *a = first;
                *b = false_lit;
                let kept = Watch {
                    clause: w.clause,
                    blocker: first,
                };
                let flat = values.as_flattened();
                let value = flat[first.0 as usize];
                if value != Value::True {
                    if let Some(new) = others
                        .iter_mut()
                        .find(|l| flat[l.0 as usize] != Value::False)
                    {
                        if !opening && flat[new.0 as usize] == Value::True {
                            // The clause holds: watch where it is, blocked by what holds.
                            // (The opening watches what holds: more moves, and other orders.)
                            ws[out] = Watch {
                                clause: w.clause,
                                blocker: *new,
                            };
                            out += 1;
                            continue;
                        }
                        core::mem::swap(b, new);
                        longs.push((!*b).0 as usize, kept);
                        continue;
                    }
                    if value == Value::False {
                        conflict = Some(Conflict::Clause(w.clause));
                        ws[out] = kept;
                        out += 1;
                        break;
                    }
                    let v = first.var() as usize;
                    let its_level = if p_level == level {
                        level
                    } else {
                        (others.iter())
                            .fold(p_level, |max, l| max.max(vars[l.var() as usize].level))
                    };
                    values[v] = truth(first);
                    vars[v] = Assigned {
                        level: its_level,
                        reason: Reason::clause(w.clause),
                        at: trail.len() as u32,
                    };
                    trail.push(first);
                }
                ws[out] = kept;
                out += 1;
            }
            // Keep the unexamined suffix, including watches after any that were moved to a
            // different list.
            if out < i {
                longs.items().copy_within(i..list.end, out);
                longs.truncate(p.0 as usize, list.len() - (i - out));
            }
            if conflict.is_some() {
                break;
            }
        }
        let done = (at - start) as u64;
        self.qhead = if conflict.is_some() {
            self.trail.len()
        } else {
            at
        };
        self.ticks += ticks;
        if lower {
            self.mixed = self.mixed.min(level);
        }
        (conflict, done)
    }
}

/// The clause a literal is false or implied by, but for the literal itself.
pub(super) fn others(words: &[Lit], c: Cref) -> core::ops::Range<usize> {
    let s = c as usize + HEADER;
    s..s + words[c as usize].0 as usize
}
