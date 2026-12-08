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

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;

use super::aig::{Aig, L};

/// A monomial: an index into [`Ring::monomials`]. Index 0 is the empty monomial, the
/// constant 1.
type Mono = u32;

/// A polynomial: its monomials, in increasing order, each once.
type Poly = Rc<[Mono]>;

/// The most monomials of a product: a circuit with a node over it is left to the search. The
/// polynomials of the carries of an addition double at every bit, so this stops them a few
/// thousand products in, where the allowance alone would be spent whole.
const MAX_TERMS: usize = 4096;

/// The allowance was spent, or a polynomial is over [`MAX_TERMS`].
struct Over;

/// The hash of a monomial's inputs: the table is private to one decision and its order is
/// never read, so the function need only be fast.
#[derive(Default)]
struct Mix(u64);

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u64(&mut self, v: u64) {
        self.0 = (self.0.rotate_left(5) ^ v).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    fn write_usize(&mut self, v: usize) {
        self.write_u64(v as u64);
    }

    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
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
    /// Hash buckets from hashed input list to monomial id.
    index: HashMap<u64, Vec<Mono>, BuildHasherDefault<Mix>>,
    /// The inputs of the monomial being formed.
    scratch: Vec<u32>,
    /// The polynomial of each node whose polynomial was needed.
    polys: HashMap<u32, Poly>,
    /// Products left.
    left: u64,
    products: u64,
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
    fn new(g: &'g Aig, allowance: u64) -> Ring<'g> {
        let mut index: HashMap<u64, Vec<Mono>, BuildHasherDefault<Mix>> = HashMap::default();
        index.insert(Self::hash_slice(&[]), vec![0]);
        Ring {
            g,
            pool: Vec::new(),
            spans: vec![(0, 0)],
            index,
            scratch: Vec::new(),
            polys: HashMap::new(),
            left: allowance,
            products: 0,
        }
    }

    #[inline]
    fn hash_slice(xs: &[u32]) -> u64 {
        let mut h = Mix(0);
        h.write_u64(xs.len() as u64);
        for &v in xs {
            h.write_u64(u64::from(v));
        }
        h.finish()
    }

    #[inline]
    fn mono_slice(&self, m: Mono) -> &[u32] {
        let (off, len) = self.spans[m as usize];
        &self.pool[off as usize..(off + len) as usize]
    }

    fn intern(&mut self, xs: &[u32]) -> Mono {
        let h = Self::hash_slice(xs);
        if let Some(bucket) = self.index.get(&h) {
            for &m in bucket {
                if self.mono_slice(m) == xs {
                    return m;
                }
            }
        }
        let m = self.spans.len() as Mono;
        let off = self.pool.len() as u32;
        self.pool.extend_from_slice(xs);
        self.spans.push((off, xs.len() as u32));
        self.index.entry(h).or_default().push(m);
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

    /// `p ⊕ q`.
    fn add(p: &[Mono], q: &[Mono]) -> Poly {
        let mut out = Vec::with_capacity(p.len() + q.len());
        let (mut i, mut j) = (0, 0);
        while i < p.len() && j < q.len() {
            match p[i].cmp(&q[j]) {
                core::cmp::Ordering::Less => {
                    out.push(p[i]);
                    i += 1;
                }
                core::cmp::Ordering::Greater => {
                    out.push(q[j]);
                    j += 1;
                }
                core::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&p[i..]);
        out.extend_from_slice(&q[j..]);
        out.into()
    }

    /// `p ⊕ 1`.
    fn not(p: &[Mono]) -> Poly {
        Self::add(p, &[0])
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
    fn mul(&mut self, p: &Poly, q: &Poly) -> Result<Poly, Over> {
        if p.is_empty() || q.is_empty() {
            return Ok(Rc::from([]));
        }
        if **p == [0] {
            return Ok(q.clone());
        }
        if **q == [0] || Rc::ptr_eq(p, q) {
            return Ok(p.clone());
        }
        let cost = p.len() as u64 * q.len() as u64;
        if cost > self.left {
            self.left = 0;
            return Err(Over);
        }
        self.left -= cost;
        self.products += cost;
        let mut out = Vec::with_capacity(p.len() * q.len());
        for &a in p.iter() {
            for &b in q.iter() {
                out.push(self.join(a, b));
            }
        }
        // Over GF(2) a monomial formed an even number of times is gone.
        out.sort_unstable();
        let mut sum: Vec<Mono> = Vec::with_capacity(out.len());
        for m in out {
            if sum.last() == Some(&m) {
                sum.pop();
            } else {
                sum.push(m);
            }
        }
        if sum.len() > MAX_TERMS {
            self.left = 0;
            return Err(Over);
        }
        Ok(sum.into())
    }

    /// The polynomial of a literal whose node's is known.
    fn lit(&self, l: L) -> Poly {
        let p = self
            .polys
            .get(&(l >> 1))
            .expect("the node's polynomial is computed first");
        if l & 1 == 1 { Self::not(p) } else { p.clone() }
    }

    /// The polynomial of the literal `l`.
    fn poly(&mut self, l: L) -> Result<Poly, Over> {
        let mut stack = vec![(l >> 1, false)];
        while let Some((n, expanded)) = stack.pop() {
            let i = n as usize;
            if self.polys.contains_key(&n) {
                continue;
            }
            if n == 0 {
                self.polys.insert(n, Rc::from([]));
                continue;
            }
            if self.g.is_input(i) {
                let m = self.intern(&[n]);
                self.polys.insert(n, Rc::from([m]));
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
                    if !self.polys.contains_key(&(x >> 1)) {
                        stack.push((x >> 1, false));
                    }
                }
                continue;
            }
            let p = match shape {
                Shape::And(x, y) => {
                    let (x, y) = (self.lit(x), self.lit(y));
                    self.mul(&x, &y)?
                }
                Shape::Xor(u, v) => Self::add(&self.lit(u), &self.lit(v)),
                Shape::NotMux(c, t, e) => {
                    let (c, t, e) = (self.lit(c), self.lit(t), self.lit(e));
                    let gated = self.mul(&c, &Self::add(&t, &e))?;
                    Self::not(&Self::add(&e, &gated))
                }
            };
            self.polys.insert(n, p);
        }
        Ok(self.lit(l))
    }

    /// The inputs of a monomial of least degree of `p`, which is not zero: `p` is 1 where
    /// exactly they are.
    fn witness(&self, p: &[Mono]) -> Vec<u32> {
        let least = p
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
    let mut seen = std::collections::HashSet::new();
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
/// of the graph within `allowance` products of monomials.
pub(super) fn decide(g: &Aig, goal: L, constraints: &[L], allowance: u64) -> (Verdict, Algebra) {
    let mut ring = Ring::new(g, allowance);
    let verdict = (|| -> Result<Verdict, Over> {
        // Check each goal conjunct first so non-GF(2) constraints never abort a pure-GF(2)
        // unconditionally valid goal; for non-trivial conjuncts, multiply constraints
        // incrementally and stop as soon as the product vanishes.
        for c in conjuncts(g, goal) {
            let mut fails = ring.poly(c ^ 1)?;
            if fails.is_empty() {
                continue;
            }
            for &con in constraints {
                let pc = ring.poly(con)?;
                fails = ring.mul(&fails, &pc)?;
                if fails.is_empty() {
                    break;
                }
            }
            if !fails.is_empty() {
                return Ok(Verdict::Fails(ring.witness(&fails)));
            }
        }
        Ok(Verdict::Valid)
    })()
    .unwrap_or(Verdict::Unknown);
    let stats = Algebra {
        ran: true,
        decided: !matches!(verdict, Verdict::Unknown),
        products: ring.products,
        monomials: ring.spans.len() as u64 - 1,
    };
    (verdict, stats)
}
