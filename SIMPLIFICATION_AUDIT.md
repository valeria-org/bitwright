# Further solver and simplifier audit

This audit covers Bitwright 0.32.43 at [`293b576`](https://github.com/valeria-org/bitwright/tree/293b5760ceb20549dfb02f9f496bc2b887282d32). The most consequential failures involve results that outlive the facts used to derive them. The algebraic opportunities below have independently checkable identities. Their examples also exercise how the standard and deobfuscation passes fit together.

The 0.32.43 changelog records fixes to MBA proof caching, assumption refresh and array model reuse. We followed those changes into cross-context rewrite memory, assumptions shared by forks and the two APIs for reading an array model. The scaled-multiplier and PEXT work in 0.32.40 also suggested checking what happens when those operators sit beneath a comparison. The extension finding follows the earlier change that wired the mixer into word-level proof evaluation. [Recent fixes](https://github.com/valeria-org/bitwright/blob/v0.32.43/CHANGELOG.md#L3) · [Arithmetic and PEXT changes](https://github.com/valeria-org/bitwright/blob/v0.32.43/CHANGELOG.md#L20) · [Mixer integration](https://github.com/valeria-org/bitwright/blob/v0.32.43/CHANGELOG.md#L318)

## Correctness findings

### 1. A remembered rewrite can turn a satisfiable predicate into false

With `Engine::standard()`, use one default `Remembered` across two contexts. In the first, declare the 32-bit symbol `x` to be zero using `declare_known`. Simplify `(((x + 1) * 3) ^ 85) == 37115` using `run_remembering`. The false result is correct in that context, and one entry is saved. In a fresh context with an unconstrained `x`, run the same predicate through the same memory.

| At `x = 12345` | Result |
|---|---|
| Original predicate | True |
| Fresh simplification, `x == 12345` | True |
| Remembered simplification, `0:1` | **False** |

The memory bypasses runs with explicit assumptions or hooks. Symbol declarations also affect simplification, and none of the four recall samples distinguishes this predicate from false. The smallest repair is to bypass learning and recall when the context has declarations. Test both direct and serialized reuse. The existing crate-version check will discard old serialized entries when the fix ships in a new version. [Memory admission](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/remember.rs#L301) · [Recall checks](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/remember.rs#L394) · [Serialized version check](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/remember.rs#L245)

### 2. Sibling contexts can prove a false claim using contradictory facts

In a parent context, assume the one-bit symbol `x` is true, then fork. Declare `x = 0` in the parent and `x = 1` in the child. Refresh the original assumptions in the parent, where they are indeed infeasible. Pass them to `analyze_small_domain` in the child. It reports infeasibility. Rebuilding the same assumption in the child returns the constant one.

This also produces a false proof with the default prover. Create a 16-bit `y` and the predicate `!x | (y*y != 0x5a90)` before the fork. Under the refreshed assumptions, `valid_under` in the child returns **Proved**. The allowed assignment `x=1, y=0x1234` refutes the claim because `0x1234² mod 65536 = 0x5a90`.

Both branches advanced their declaration revision by one. The refresh fast path therefore accepts facts propagated in the other branch. Give distinct declaration states distinct identities and retain the original constraint IDs when replaying the seeds. Test both traversal orders, including returning to the first branch. [Assumption refresh](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/facts/constraint.rs#L492)

### 3. A host extension can be proved to have the wrong semantics

Register a host `ExtOp` named `mixer.round`, revision 2, that takes two 64-bit arguments and returns a 64-bit zero. For a one-bit symbol `b`, let `r = mixer.round(zext<64>(b), 3)`. The public evaluator returns false for `r != 0` at both possible inputs. Nevertheless, the default `prove::valid` returns **Proved**. The domain analyzer reports `{18, 27}` for an expression whose only possible value is zero.

The word evaluator selects the built-in mixer formula by the registered name. A host can legally register different semantics under the same name and declare a different revision. Gate every mixer specialization on the identity of the built-in implementation or an explicit semantic contract. Otherwise use the registered evaluator or decline the fast path. Exercise both the genuine built-in and a distinct revision in the same regression. [Extension contract](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/ext.rs#L185) · [Word evaluator dispatch](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/prove/sample_words.rs#L612) · [Mixer recognition](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/prove/mixer.rs#L2808)

### 4. Two projections of the same model return different array contents

Declare eight-bit `x = 7` and build an array whose default element is `x`. After a default solver reports `Sat` on an empty assertion set, `array_value(a).get(0)` returns **0**, while `value(select(a, 0))` returns **7**. The first path fills an absent scalar binding with zero. The second respects the declaration. Share the scalar model-completion logic across both APIs. A regression should compare both projections for default cells and for a stored symbolic value. [Array model query](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/solve.rs#L1641) · [Scalar model completion](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/solve.rs#L4572)

### 5. A redundant true assertion makes array value enumeration fail

Let `A` be a symbolic array with eight-bit indices and one-bit cells. Enumerating `A[0]` with a limit of two yields both possible values. Add the assertion `true` and repeat with the default solver. It returns an unsupported-array evaluation error. Disabling Hensel inversion gives the exact set `{0, 1}` again.

A nonempty list of predicates activates scalar inversion before enumeration checks whether the target or assertions contain arrays. Compute that eligibility once, before scalar fast paths, and route the query through the existing array-aware fallback. Test an array in the target, an array in an assertion, and a scalar-only control. [Enumeration dispatch](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/solve.rs#L1724) · [Existing array guard](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/solve.rs#L1783) · [Scalar evaluator](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/invert/hensel.rs#L1926)

## Generalized simplifications

### Cancel a common multiplier at the width it preserves

At 32 bits the default simplifier leaves both products in `12*x == 12*y`. The exact result is `trunc<30>(x) == trunc<30>(y)`. For a nonzero common factor `k` at width `w`, let `t` be its number of trailing zeros. Dividing by `2^t` leaves an odd factor, which is invertible modulo `2^(w−t)`. The same reasoning handles disequality and symbolic factors with an **exactly known** trailing-zero count. For `k = 0`, equality is always true. A lower bound on the trailing zeros alone cannot justify cancellation.

The comparison pass already computes how many bits a product loses, and the inversion pass already cancels odd factors. Connect these in the rewrite that emits the comparison. Checked by exhaustive enumeration of all 299,008 triples `(x,y,k)` across widths 4, 5 and 6. Z3 also proved the constant-factor identity for 4, 12 and 24 at widths 8, 32 and 64. [Product comparison](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/pass/compares.rs#L2145) · [Existing cancellation](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/invert/mod.rs#L1569)

### Compare selected bits without packing them

`pext(x,m) <u pext(y,m)` stays as two parallel bit extracts even with the default deobfuscator. It equals `(x & m) <u (y & m)` for any common mask, including zero. The highest selected bit on which the operands differ decides the order in both representations. This also covers unsigned non-strict comparisons, equality, disequality, and the zero test `pext(x,m) == 0`. Keep signed comparisons separate because packing can move the sign bit. Consider shared uses before replacing PEXTs that are needed elsewhere.

The bitwise pass already recognizes a common PEXT mask. Reuse that recognition when simplifying comparisons. All unsigned ordering outcomes were checked for every mask and operand pair at widths 4, 5 and 6, plus a width-8 Z3 check. [Common-mask handling](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/pass/bitwise.rs#L2486) · [Comparison dispatch](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/pass/compares.rs#L2251)

### Recognize signed and unsigned high-product corrections

At width 32, `smulhi(x,y) + (y & (x >>s 31)) + (x & (y >>s 31))` survives as a three-term sum. It equals the single node `umulhi(x,y)`. Each sign mask contributes the other operand exactly when its corresponding operand is negative. Expanding the signed product as `(x − 2^w·sx)(y − 2^w·sy)` gives both this identity and its subtraction counterpart. Recognize the terms in the linear pass, irrespective of sum order. Keep the two operand-to-sign-mask pairings intact.

Both directions were checked against independent integer multiplication on every operand pair at widths 3, 5 and 8, including each signed minimum. [Linear product handling](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/pass/linear.rs#L698) · [Existing widened-product rules](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/rules/corpus/core.bwr#L476)

### Simplify arithmetic at an observed low bit

Both the standard and deobfuscation engines retain two additions in `((x + z) ^ (y + z)) & 1` at widths 8, 32, 64, 128 and 512. The expression is just `(x ^ y) & 1`. The equality form `((x + z) & 1) == ((y + z) & 1)` already cancels the shared addend. At bit zero, addition and subtraction are XOR, so the two occurrences of `z` cancel in the value-producing form too.

Reuse the bounded low-bit linear representation under a one-bit observation. Collect XOR and addition terms modulo two, cancel duplicates, then apply the normal cost check once to the whole region. Z3 rejected a counterexample at widths 1, 2, 4, 8, 32, 64, 128 and 512. The one-bit condition matters. With `x=0, y=1, z=1`, masking with 3 gives 3 before cancellation and 1 after. [Narrowing admission](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/pass/casts.rs#L14) · [Existing low-bit linear form](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/pass/bitwise.rs#L1300)

### Recognize a zero unsigned quotient as an ordering predicate

The default engine keeps `udiv(x,y) == 0` at five reachable DAG nodes for eight-bit words. Its equivalent `x <u y` has three. For positive `y` this follows from integer division. At `y=0`, Bitwright defines the quotient as all ones, so both predicates are false. A related rule is `urem(x,y) != x` iff `y != 0 && y <=u x`. Together they reduce `(udiv(x,y)==0) | (urem(x,y)!=x)` from eight nodes to `y != 0` at three.

Fold these in comparison construction so the solver, compound predicates and the simplifier all see the same unsigned order. Both identities were checked on every one of the 87,380 input pairs across widths 1 through 8. [Comparison construction](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/expr/build.rs#L391)

### Propagate a symbolic mask relation into the selected arm

At width 8, `select((x & m) == m, x | m, x)` remains six nodes. The true branch says every bit set in `m` is already set in `x`, so both arms equal `x`. Similarly, `select((x & m) == 0, x + m, x | m)` remains eight nodes even though its result is `x | m` at three. The first equality implies containment, the second disjointness. Both express a relationship between two expressions even when neither has any known constant bits.

Track the operand pair in the branch facts and let bitwise absorption and carry-free addition consult it. Apply the relation within its guarded scope and retain its premise in any reported proof dependencies. Z3 proved the example identities at widths 1, 4, 8, 64 and 512. [Branch facts](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/pass/context.rs#L403) · [Guard application](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/engine/pass/context.rs#L1205)

### Use address relationships when simplifying array operations

Two stores to the same base and address agree everywhere except possibly at that address. Consequently `array_eq(store(A,i,x), store(A,i,y))` equals `x == y`. The current default engine keeps seven nodes at width 8, compared with three for the scalar equality. Sharing only the address is insufficient when the base arrays differ.

The read path has a related opportunity. `read(store(A,i+1,x),i)` can become `read(A,i)` because adding one changes every address at every supported index width, even across wraparound. It also shrinks from seven nodes to three. Apply cheap equality or disequality checks on indices before retaining a store beneath a read. The array identities were checked with Z3 at widths 1, 4, 8, 64 and 512. An additional 1,040 small-array solver checks agreed with an oracle that expanded each finite array into scalar cells. [Read over store](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/expr/build.rs#L1511) · [Array equality](https://github.com/valeria-org/bitwright/blob/v0.32.43/bitwright/src/expr/build.rs#L1538)

## Order of work

Fix the two false proofs and the remembered rewrite first. Each has a concrete counterexample and can invalidate downstream results. The two array API defects have small public regression cases and existing fallback logic to reuse. For expression reduction, the quotient comparison, common multiplier and same-address store rules have narrow preconditions and can simplify a predicate before a solver query. The branch facts and low-bit normalization reach more expressions and merit checks for scope, shared DAG cost and termination.

Verification used local release-source probes, finite enumeration and independent Z3 queries. DAG counts refer to the examples shown. They measure expression size. No general CI run or performance benchmark was part of this follow-up.

## Remediation in 0.32.44

Version 0.32.44 includes fixes for all five correctness defects and implementations of the seven simplification families above. Cross-context memory now discards the earlier serialized format, including entries written by an older build with the same crate version. The cache and low-bit regression tests are in [engine/tests.rs](bitwright/src/engine/tests.rs). The product and PEXT tests are in [engine/pass/tests.rs](bitwright/src/engine/pass/tests.rs). The division, branch and array-construction cases are in [guard_div_array_rules.rs](bitwright/tests/guard_div_array_rules.rs). The model, fork and extension cases are in [solve.rs](bitwright/src/solve.rs), [prove/tests.rs](bitwright/src/prove/tests.rs) and [prove/mixer.rs](bitwright/src/prove/mixer.rs).

Local verification passed 1,498 unit and integration tests and 137 documentation tests. The crate marked 72 additional tests as ignored. The test targets also compiled without default features. The repaired array solver matched finite scalar-cell expansion on all 1,040 differential queries.
