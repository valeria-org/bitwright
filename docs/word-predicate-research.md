# Word predicates and their proof boundaries

Bitwright 0.35.0 can prove a predicate even when the underlying words
differ. The [design](design.md#82-word-level-predicates) describes when
each shortcut applies. The [measurements](word-predicates.md) separate
proof coverage from simplification quality and runtime. A failed algebraic
check leaves the ordinary solver path available.

## Implemented reductions

### Equal zero sets

At width 8, `x+4*y == 12` and `x+4*y+64*(x&z) == 12` are equivalent.
Either equality forces the two low bits of x to zero, so the extra term
vanishes. Changing both targets to 10 breaks the equivalence at
`x=10, y=0, z=2`.

The [linear MBA checker](../bitwright/src/engine/pass/linear_mba/zero_set.rs)
uses Boolean truth tables for linear mixed Boolean-arithmetic expressions,
as in [SiMBA](https://arxiv.org/pdf/2209.06335#page=3). It aligns atoms by
node identity and subtracts each comparison's operands. Each table row
sets every atom to zero or all ones. For table f, the negated word is the sum of
`2^j f[row_j]` over columns j. Strip common powers of two and handle constant
predicates separately. For two remaining tables with the same effective
width n and the same set of even rows, choose an odd row p. Let m be
the minimum trailing zero count among even entries of f, counting zero
as n. The checker requires both congruences below.

```text
D[r] = f[p]*g[r] - g[p]*f[r]
D[r] = 0 modulo 2^n       on even rows
D[r] = 0 modulo 2^(n-m)   on odd rows
```

The even rows force the same m for g. In either solution an odd row before
column m would set an uncancellable bit. Thus every weighted D vanishes,
and both odd pivots are invertible. This proof survives correlated inputs.

The check targets scaled mixed sums at widths 2–64 with at most five distinct
atoms across the predicates. Nonuniform masked operations can remain opaque atoms. With up to
three atoms the checker can also emit a single Boolean word test,
such as `3*x+11*y-14*(x&y) == 32` becoming `(x^y) == 96` at width 8.

### Polynomial premises and translated squares

[Elimination](../bitwright/src/engine/pass/poly/eliminate.rs) combines two
same-width equality premises. For `6*x == p` and `10*x == q`, multiplying
the original rows by five and three proves `5*p == 3*q`. Cancelling two
after subtraction could lose a bit. The helper requires an exact match
up to sign with the difference from a disequality or strict comparison.
It records all three clause indices. Certificate mode bypasses this
shortcut. See [PolySAT, Lemma 5](https://arxiv.org/pdf/2406.04696#page=7)
and [Song, Fu and Zhang, Definition 9](https://arxiv.org/pdf/2402.16314#page=7).

The [quadratic pass](../bitwright/src/engine/pass/compares/word/quadratic.rs)
handles selected one- and two-word forms. It checks the translated constant
and reduces the observed width when removing a common power of two. At
width 64, `x*x - 6*x == -9` fixes the low 32 bits of x to 3. A high slice
does not preserve modular arithmetic. [Robelle et al., Lemma 2.4](https://arxiv.org/pdf/2102.01626#page=6)
give related background on translating and scaling polynomial roots.

### Low bits, counts and shifts

* [Trailing zeros](../bitwright/src/engine/pass/compares/valuation.rs) measure
  the first differing bit of two words via `ctz(x^y)`. A common translation
  or odd multiplier preserves that position. Rotation can move it. The
  identity `ctz(x*y) = min(W, ctz(x)+ctz(y))` assumes the sum cannot wrap
  before clipping. At widths one and two, adding two counts of zero words
  may wrap, so the count checker needs an independently safe bound. It also
  preserves a shared zero prefix across several words. For example,
  `ctz((x+z*y)|y) = ctz(x|y)`, since y must vanish modulo each power of
  two tested on either side.
* [Population counts](../bitwright/src/engine/pass/compares/counts.rs)
  pair positions in `popcnt(T(x)&y) == popcnt(x&Tᵀ(y))` by reversing a
  partial permutation with the same controls. Equal counts imply even
  XOR parity. They do not imply inclusion. With full counts and at least
  two bits for count arithmetic, balance detects the absence of carries
  or borrows. At width one, adding two ones carries but both sides of
  the count equality wrap to zero. For background
  on weights along carry paths, see [Heuberger, Krenn and Kropf](https://arxiv.org/pdf/1404.7458#page=11).
* [Masked rotations](../bitwright/src/engine/pass/shuffle.rs) use
  `rotr(x,s) & (y >>u s) == (x&y) >>u s`. Preserve the shift's count
  even if the rotation count is reduced modulo W. At s ≥ W the logical
  shift yields zero under [SMT-LIB semantics](https://smt-lib.org/theories-FixedSizeBitVectors.shtml).
  [Rivest's Theorem 1.1](https://people.csail.mit.edu/rivest/pubs/Riv11e.prepub.pdf#page=1)
  covers XORs of an odd number of fixed rotations at power-of-two widths.

[Order comparisons](../bitwright/src/engine/pass/compares/modular.rs)
also account for the two wrap flags when translating both operands.
[Remainder rules](../bitwright/src/engine/pass/mod.rs) reduce
`udiv(urem(x,d),d)` to zero when d is provably nonzero. A result relying
on that assumption must record the dependency.

### Reproduce the word-predicate examples

Run these commands with this build's `bitwright` on PATH. The default preset
includes the shuffle pass used by the masked rotation example.

| Command | Expected result |
| --- | --- |
| `bitwright simplify --width 8 '(x+4*y == 12) == (x+4*y+64*(x&z) == 12)'` | `1:1` |
| `bitwright simplify --width 8 '3*x+11*y-14*(x&y) == 32'` | `x ^ y == 96` |
| `bitwright simplify --width 64 'x*x-6*x == -9'` | `trunc<32>(x) == 3` |
| `bitwright simplify --width 64 'x*x-2*x*y+y*y-6*x+6*y+9 == 0'` | `trunc<32>(x) - 3 == trunc<32>(y)` |
| `bitwright simplify --width 64 'x*x+x*y+y*y-12*x-15*y+63 == 0'` | `concat(trunc<32>(y), trunc<32>(x)) == 0x600000003` |
| `bitwright simplify --width 64 'ctz(x*y)==umin(64,ctz(x)+ctz(y))'` | `1:1` |
| `bitwright simplify --width 64 'popcnt(rotl(x,s)&y)==popcnt(x&rotr(y,s))'` | `1:1` |
| `bitwright simplify --width 64 'rotr(x,s) & (y >>u s)'` | `(x & y) >>u s` |
| `bitwright simplify --width 8 'udiv(urem(x,d),d)'` | `udiv(urem(x, d), d)` |
| `bitwright simplify --width 8 --assume 'd!=0' 'udiv(urem(x,d),d)'` | `0:8    # relies on 0` |
| `bitwright simplify --width 8 --assume 'd==0' 'udiv(urem(x,d),d)'` | `-1:8    # relies on 0` |

The last two results record their dependency on assumption 0. When the
divisor is zero, unsigned division returns the all-ones word. In command-line
expressions, use the numeric width in `umin`. A bare `W` names a symbol.

The polynomial contradiction check runs during solving. This query should
return `unsat` even with the circuit limited to one gate.

```sh
bitwright solve - --gates 1 <<'SMT'
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const p (_ BitVec 64))
(declare-const q (_ BitVec 64))
(assert (= (bvmul (_ bv6 64) x) p))
(assert (= (bvmul (_ bv10 64) x) q))
(assert (distinct (bvmul (_ bv5 64) p) (bvmul (_ bv3 64) q)))
(check-sat)
SMT
```

## Deferred work and acceptance tests

| Extension | Required check |
| --- | --- |
| One-way zero-set implication | Handle unequal effective widths. `F=0` implies `6*F=0`, but `F=2^(W−1)` disproves the converse. Retain the changed-coefficient controls at 32 and 64 bits. Test any wider implementation on the 127-bit group. |
| Per-column masked zero sets | Track nonuniform masks as in [Skees](https://arxiv.org/pdf/2406.10016#page=2). At width 2, `x&1` and `-x` agree at both corners but differ at x=2. Replay any abstract counterexample on the original operands. |
| Several simultaneous input differences | For polynomial maps, check low-bit injectivity and full column rank over GF(2) at every input parity. Include singular maps and rotations as controls. [Anashin, Theorem 6.6](https://arxiv.org/pdf/cs/0612038#page=24) covers square maps under differentiability hypotheses. |
| General Boolean combinations of shifts | Test wrapped bits and sign fill independently at counts 0, W−1, W and W+1, including non-power-of-two widths. |
| Independent word certificates | Bind the typed roots, assumptions, widths and final rewrite. Reject changed premises and masks. For all-width rules, check a width-independent invariant as in [Bhat et al.](https://grosser.science/pub/10.1145/3763148/). |
| Longer modular eliminations | Skip unhelpful rows without losing the work bound or leaf identity. Recheck cores with distractors and strict-order goals. The trial can stop at an unsupported row before reaching a useful pair. |
| Partial quotient and remainder fields | Require an injective joint observation. Include negative divisors, signed minimum, zero divisors, truncated quotient collisions and discarded signs. |
| Wider rotation sums and count balances | Prove invertibility at the actual width, preserve variable count correlations and distinguish a wrapped count from a full count. Give a counterexample for each disproved generalization. A budget or shape rejection is inconclusive. |
| Repeated shared roots | Cost the retained words even when a previous single-output rewrite is cached. Reuse a rejection only if the sibling outputs still make the same nodes live. Replay both input orders under identical fuel. |
| Projection and proof history | Check narrow even-leading quadratic inversions with retained products. Measure learned search skips under symbol renaming and require model replay or a checked proof for any new decision. |

For regression coverage, run the [word](../bitwright/tests/word_predicates.rs),
[valuation](../bitwright/tests/valuation.rs) and [count](../bitwright/tests/count_pairing.rs)
tests alongside the module tests. Measure matching and [nonmatching
inputs](../compare/examples/word_controls.rs) separately, including repeated
runs with a shared intermediate retained by another output.
