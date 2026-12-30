//! Algebraic normal form ([`Config::algebra_work`](super::Config::algebra_work)): a circuit
//! decided as a polynomial over GF(2).
//!
//! Every function of the circuit's inputs is exactly one polynomial over GF(2) in which no
//! input is squared (`x² = x`): its algebraic normal form, an xor of monomials, each a
//! conjunction of inputs. A conjunction of two nodes is the product of their polynomials, a
//! complement adds 1, and an exclusive or adds the two. Because the form is unique, a goal
//! holds at every input exactly when its polynomial is the constant 1, and holds wherever
//! the constraints do exactly when the product of the constraints' polynomials and the
//! goal's complement is the zero polynomial. No search is involved, and none of its
//! weakness: clause learning refutes a parity one resolution step at a time, so an equality
//! that holds by the linearity of xor over products (carry-less multiplication, the
//! arithmetic of GF(2ⁿ), CRCs and mask shares) costs a search exponentially many conflicts in
//! its width and this a number of monomials linear in the circuit.
//!
//! A polynomial that is not zero also names a counterexample: at the inputs of one of its
//! monomials of least degree and no others, that monomial is 1 and every other is 0 (none is
//! a subset of it), so the polynomial is 1 there.
//!
//! The form of an arbitrary circuit is exponential in its inputs (the carry out of an
//! `n`-bit addition has `2ⁿ − 1` monomials), so the work is bounded: each product of two
//! monomials is one unit, and a circuit that needs more than the allowance is left to the
//! search, undecided. Deterministic: the same circuit takes the same work.
//!
//! The graph is read by its structure where that saves products. The gates the graph builds
//! for `a ⊕ b` add the operands' polynomials, with no product, and two conjunctions that
//! cannot both hold (one reads a literal and the other its complement, as the two arms of a
//! multiplexer do) add up, with no product of the two.

use hashbrown::HashTable;
use hashbrown::hash_table::Entry;

use super::Alarm;
use super::aig::{Aig, L};
use crate::hash::IdSet;

/// A monomial: an index into [`Ring::monomials`]. Index 0 is the empty monomial, the
/// constant 1.
type Mono = u32;

/// A polynomial: its monomials, in increasing order, each once. A part of [`Ring::terms`].
#[derive(Copy, Clone)]
struct Poly {
    at: usize,
    len: usize,
    /// Part of another polynomial (which has one term more, the constant), made anew by every
    /// [`Ring::not`]. The square of a polynomial that is kept costs no products, and that of
    /// one made twice does: this keeps the work the same however the terms are stored.
    part: bool,
}

impl Poly {
    const ZERO: Poly = Poly {
        at: 0,
        len: 0,
        part: false,
    };

    fn range(self) -> core::ops::Range<usize> {
        self.at..self.at + self.len
    }

    fn is(self, other: Poly) -> bool {
        self.range() == other.range() && !self.part && !other.part
    }
}

/// The most monomials of a product: a circuit with a node over it is left to the search. The
/// polynomials of the carries of an addition double at every bit, so this stops them a few
/// thousand products in, where the allowance alone would be spent whole.
const MAX_TERMS: usize = 4096;

/// Why the polynomials are not computed to the end.
enum Over {
    /// The allowance was spent, or a polynomial is over [`MAX_TERMS`].
    Work,
    Deadline,
}

/// The hash of a monomial's inputs, half of which the table keeps: it is private to one
/// decision and its order is never read, so the function need only be fast.
fn hash(inputs: &[u32]) -> u32 {
    let mix = |h: u64, v: u64| (h.rotate_left(5) ^ v).wrapping_mul(MIX);
    let h = (inputs.iter()).fold(mix(0, inputs.len() as u64), |h, &v| mix(h, u64::from(v)));
    (h >> 32) as u32
}

const MIX: u64 = 0x9e37_79b9_7f4a_7c15;

/// The hash the table goes by (its top bits as much as its lowest).
fn spread(hash: u32) -> u64 {
    u64::from(hash).wrapping_mul(MIX)
}

/// What the decision found.
pub(super) enum Verdict {
    /// The goal holds wherever the constraints do.
    Valid,
    /// The constraints hold and the goal does not where exactly these nodes, inputs of the
    /// graph, are 1.
    Fails(Vec<u32>),
    /// Not decided within the allowance.
    Unknown,
    /// Not decided before the deadline.
    Deadline,
}

/// Statistics from the prover's algebraic normal form check.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Algebra {
    /// Whether the circuit was read as polynomials.
    pub ran: bool,
    /// Whether that decided the question.
    pub decided: bool,
    /// Products of two monomials formed: the work, of
    /// [`Config::algebra_work`](super::Config::algebra_work).
    pub products: u64,
    /// Distinct monomials met.
    pub monomials: u64,
}

/// The polynomials of a graph's nodes, over its inputs.
struct Ring<'g> {
    g: &'g Aig,
    /// Flat arena holding all monomial input variable lists without per-monomial heap boxes.
    pool: Vec<u32>,
    /// `(offset, len)` into [`pool`](Self::pool) for each monomial (`0` is the empty constant `1`).
    spans: Vec<(u32, u32)>,
    /// The monomials, by their inputs: each with its hash.
    index: HashTable<(u32, Mono)>,
    /// The inputs of the monomial being formed.
    scratch: Vec<u32>,
    /// The monomials of every polynomial, one after another.
    terms: Vec<Mono>,
    /// By node: the place of its polynomial in `polys` and one more, once it was needed.
    place: Vec<u32>,
    polys: Vec<Poly>,
    /// The products being summed.
    products_of: Vec<Mono>,
    /// Products left.
    left: u64,
    products: u64,
    alarm: Alarm<'g>,
}

/// How a gate's polynomial is computed from those of other nodes.
enum Shape {
    /// `x ∧ y`.
    And(L, L),
    /// `u ⊕ v`.
    Xor(L, L),
    /// `¬(p ∨ q)` for two conjunctions `p = c ∧ t` and `q = ¬c ∧ e` that exclude each other:
    /// `1 ⊕ e ⊕ c·(t ⊕ e)`.
    NotMux(L, L, L),
}

impl<'g> Ring<'g> {
    fn new(g: &'g Aig, allowance: u64, alarm: Alarm<'g>) -> Ring<'g> {
        let mut index = HashTable::new();
        let one = hash(&[]);
        index.insert_unique(spread(one), (one, 0), |m| spread(m.0));
        Ring {
            g,
            pool: Vec::new(),
            spans: vec![(0, 0)],
            index,
            scratch: Vec::new(),
            terms: Vec::new(),
            place: vec![0; g.len()],
            polys: Vec::new(),
            products_of: Vec::new(),
            left: allowance,
            products: 0,
            alarm,
        }
    }

    #[inline]
    fn mono_slice(&self, m: Mono) -> &[u32] {
        let (off, len) = self.spans[m as usize];
        &self.pool[off as usize..(off + len) as usize]
    }

    fn intern(&mut self, xs: &[u32]) -> Mono {
        let (spans, pool) = (&self.spans, &self.pool);
        let h = hash(xs);
        let known = |&(its, m): &(u32, Mono)| {
            let (off, len) = spans[m as usize];
            its == h && &pool[off as usize..(off + len) as usize] == xs
        };
        let m = match self.index.entry(spread(h), known, |m| spread(m.0)) {
            Entry::Occupied(m) => return m.get().1,
            Entry::Vacant(at) => at.insert((h, spans.len() as Mono)).get().1,
        };
        let off = self.pool.len() as u32;
        self.pool.extend_from_slice(xs);
        self.spans.push((off, xs.len() as u32));
        m
    }

    fn shape(&self, n: usize) -> Shape {
        let (x, y) = self.g.gate(n).expect("a gate");
        if x & 1 == 1
            && y & 1 == 1
            && let (Some((p0, p1)), Some((q0, q1))) = (
                self.g.gate((x >> 1) as usize),
                self.g.gate((y >> 1) as usize),
            )
        {
            // ¬(p0 ∧ p1) ∧ ¬(¬p0 ∧ ¬p1): the operands differ.
            if (q0, q1) == (p0 ^ 1, p1 ^ 1) || (q0, q1) == (p1 ^ 1, p0 ^ 1) {
                return Shape::Xor(p0, p1);
            }
            for (c, t) in [(p0, p1), (p1, p0)] {
                for (d, e) in [(q0, q1), (q1, q0)] {
                    if d == c ^ 1 {
                        return Shape::NotMux(c, t, e);
                    }
                }
            }
        }
        Shape::And(x, y)
    }

    /// The polynomial of the terms from `at` on.
    fn since(&self, at: usize) -> Poly {
        Poly {
            at,
            len: self.terms.len() - at,
            part: false,
        }
    }

    /// `p ⊕ q`.
    fn add(&mut self, p: Poly, q: Poly) -> Poly {
        let at = self.terms.len();
        self.terms.resize(at + p.len + q.len, 0);
        let (old, out) = self.terms.split_at_mut(at);
        let (p, q) = (&old[p.range()], &old[q.range()]);
        let (mut i, mut j, mut len) = (0, 0, 0);
        while i < p.len() && j < q.len() {
            let (a, b) = (p[i], q[j]);
            // (Which is less is as good as random. Equal terms cancel: the place is reused.)
            out[len] = a.min(b);
            len += usize::from(a != b);
            i += usize::from(a <= b);
            j += usize::from(b <= a);
        }
        for rest in [&p[i..], &q[j..]] {
            out[len..len + rest.len()].copy_from_slice(rest);
            len += rest.len();
        }
        self.terms.truncate(at + len);
        self.since(at)
    }

    /// `p ⊕ 1`.
    fn not(&mut self, p: Poly) -> Poly {
        // (The constant is the least monomial.)
        if self.terms[p.range()].first() == Some(&0) {
            return Poly {
                at: p.at + 1,
                len: p.len - 1,
                part: true,
            };
        }
        let at = self.terms.len();
        self.terms.push(0);
        self.terms.extend_from_within(p.range());
        self.since(at)
    }

    fn is_one(&self, p: Poly) -> bool {
        self.terms[p.range()] == [0]
    }

    /// The monomial `a · b`: the union of their inputs.
    fn join(&mut self, a: Mono, b: Mono) -> Mono {
        if a == 0 || a == b {
            return b;
        }
        if b == 0 {
            return a;
        }
        let (ao, al) = self.spans[a as usize];
        let (bo, bl) = self.spans[b as usize];
        let mut u = core::mem::take(&mut self.scratch);
        u.clear();
        let x = &self.pool[ao as usize..(ao + al) as usize];
        let y = &self.pool[bo as usize..(bo + bl) as usize];
        let (mut i, mut j) = (0, 0);
        while i < x.len() && j < y.len() {
            match x[i].cmp(&y[j]) {
                core::cmp::Ordering::Less => {
                    u.push(x[i]);
                    i += 1;
                }
                core::cmp::Ordering::Greater => {
                    u.push(y[j]);
                    j += 1;
                }
                core::cmp::Ordering::Equal => {
                    u.push(x[i]);
                    i += 1;
                    j += 1;
                }
            }
        }
        u.extend_from_slice(&x[i..]);
        u.extend_from_slice(&y[j..]);
        let m = self.intern(&u);
        self.scratch = u;
        m
    }

    /// `p · q`.
    fn mul(&mut self, p: Poly, q: Poly) -> Result<Poly, Over> {
        if p.len == 0 || q.len == 0 {
            return Ok(Poly::ZERO);
        }
        if self.is_one(p) {
            return Ok(q);
        }
        if self.is_one(q) || p.is(q) {
            return Ok(p);
        }
        let cost = p.len as u64 * q.len as u64;
        if cost > self.left {
            self.left = 0;
            return Err(Over::Work);
        }
        self.left -= cost;
        self.products += cost;
        let mut out = core::mem::take(&mut self.products_of);
        out.clear();
        out.reserve(p.len * q.len);
        for i in p.range() {
            if self.alarm.rings(q.len as u64) {
                return Err(Over::Deadline);
            }
            let a = self.terms[i];
            for j in q.range() {
                let b = self.terms[j];
                out.push(self.join(a, b));
            }
        }
        // Over GF(2) a monomial formed an even number of times is gone.
        out.sort_unstable();
        let at = self.terms.len();
        for &m in &out {
            if self.terms.len() > at && self.terms.last() == Some(&m) {
                self.terms.pop();
            } else {
                self.terms.push(m);
            }
        }
        self.products_of = out;
        let sum = self.since(at);
        if sum.len > MAX_TERMS {
            self.left = 0;
            return Err(Over::Work);
        }
        Ok(sum)
    }

    /// The polynomial of a literal whose node's is known.
    fn lit(&mut self, l: L) -> Poly {
        let place = self.place[(l >> 1) as usize] as usize;
        let p = self.polys[place
            .checked_sub(1)
            .expect("the node's polynomial is first")];
        if l & 1 == 1 { self.not(p) } else { p }
    }

    /// Keeps `p` as the polynomial of node `n`, and no other of the terms from `mark` on.
    fn keep(&mut self, n: u32, mark: usize, p: Poly) {
        let mut kept = p;
        if p.at >= mark {
            self.terms.copy_within(p.range(), mark);
            self.terms.truncate(mark + p.len);
            kept = self.since(mark);
        } else {
            self.terms.truncate(mark);
            if p.part {
                self.terms.extend_from_within(p.range());
                kept = self.since(mark);
            }
        }
        self.polys.push(kept);
        self.place[n as usize] = self.polys.len() as u32;
    }

    /// The polynomial of the literal `l`.
    fn poly(&mut self, l: L) -> Result<Poly, Over> {
        let mut stack = vec![(l >> 1, false)];
        while let Some((n, expanded)) = stack.pop() {
            let i = n as usize;
            if self.place[i] != 0 {
                continue;
            }
            if self.alarm.rings(1) {
                return Err(Over::Deadline);
            }
            let mark = self.terms.len();
            if n == 0 {
                self.keep(n, mark, Poly::ZERO);
                continue;
            }
            if self.g.is_input(i) {
                let m = self.intern(&[n]);
                self.terms.push(m);
                self.keep(n, mark, self.since(mark));
                continue;
            }
            let shape = self.shape(i);
            if !expanded {
                stack.push((n, true));
                let needs: &[L] = match &shape {
                    Shape::And(x, y) | Shape::Xor(x, y) => &[*x, *y],
                    Shape::NotMux(c, t, e) => &[*c, *t, *e],
                };
                for &x in needs {
                    if self.place[(x >> 1) as usize] == 0 {
                        stack.push((x >> 1, false));
                    }
                }
                continue;
            }
            let p = match shape {
                Shape::And(x, y) => {
                    let (x, y) = (self.lit(x), self.lit(y));
                    self.mul(x, y)?
                }
                Shape::Xor(u, v) => {
                    let (u, v) = (self.lit(u), self.lit(v));
                    self.add(u, v)
                }
                Shape::NotMux(c, t, e) => {
                    let (c, t, e) = (self.lit(c), self.lit(t), self.lit(e));
                    let differ = self.add(t, e);
                    let gated = self.mul(c, differ)?;
                    let picked = self.add(e, gated);
                    self.not(picked)
                }
            };
            self.keep(n, mark, p);
        }
        Ok(self.lit(l))
    }

    /// The inputs of a monomial of least degree of `p`, which is not zero: `p` is 1 where
    /// exactly they are.
    fn witness(&self, p: Poly) -> Vec<u32> {
        let least = self.terms[p.range()]
            .iter()
            .min_by_key(|&&m| (self.spans[m as usize].1, m))
            .expect("a polynomial that is not zero");
        self.mono_slice(*least).to_vec()
    }
}

/// The literals whose conjunction `goal` is: its operands, through the gates it reads
/// uncomplemented.
fn conjuncts(g: &Aig, goal: L) -> Vec<L> {
    let mut out = Vec::new();
    let mut seen: IdSet<u32> = IdSet::default();
    let mut stack = vec![goal];
    while let Some(l) = stack.pop() {
        match g.gate((l >> 1) as usize) {
            Some((x, y)) if l & 1 == 0 => {
                if seen.insert(l >> 1) {
                    stack.push(y);
                    stack.push(x);
                }
            }
            _ => out.push(l),
        }
    }
    out
}

/// Whether `goal` holds wherever every one of `constraints` does, decided by the polynomials
/// of the graph within `allowance` products of monomials, before `alarm` rings.
pub(super) fn decide(
    g: &Aig,
    goal: L,
    constraints: &[L],
    allowance: u64,
    alarm: Alarm<'_>,
) -> (Verdict, Algebra) {
    let mut ring = Ring::new(g, allowance, alarm);
    let verdict = (|| -> Result<Verdict, Over> {
        // Check each goal conjunct first so non-GF(2) constraints never abort a pure-GF(2)
        // unconditionally valid goal; for non-trivial conjuncts, multiply constraints
        // incrementally and stop as soon as the product vanishes.
        for c in conjuncts(g, goal) {
            let mut fails = ring.poly(c ^ 1)?;
            if fails.len == 0 {
                continue;
            }
            for &con in constraints {
                let pc = ring.poly(con)?;
                fails = ring.mul(fails, pc)?;
                if fails.len == 0 {
                    break;
                }
            }
            if fails.len != 0 {
                return Ok(Verdict::Fails(ring.witness(fails)));
            }
        }
        Ok(Verdict::Valid)
    })()
    .unwrap_or_else(|over| match over {
        Over::Work => Verdict::Unknown,
        Over::Deadline => Verdict::Deadline,
    });
    let stats = Algebra {
        ran: true,
        decided: matches!(verdict, Verdict::Valid | Verdict::Fails(_)),
        products: ring.products,
        monomials: ring.spans.len() as u64 - 1,
    };
    (verdict, stats)
}
