# Solver work budgets across 0.32.37, 0.32.43 and 0.32.44

Version 0.32.45 addresses all six findings below. Its regression tests use the synthetic inputs and work limits described here. The downstream applications still need to measure their own end-to-end timings.

On the fixed code, all four 128-bit division and remainder operations stopped at exactly 16,384 gates under a 16,384-gate cap. The 256 independent floors required zero pair comparisons. The 16-, 32-, 64- and 128-select inputs consumed 584, 1,160, 2,312 and 4,616 pass-work units, and each stopped when given zero. The 1,024-level subtraction consumed one unit under a one-unit budget. The high-ID marks stayed sparse across phase reuse, and the 64-term XOR chain exhausted a 128-unit budget while forming its sums. These are deterministic resource measurements.

The six consumer reports identify real work or allocation costs in 0.32.44. The strongest direct evidence is a divider that exceeded its nominal gate cap before search, an interval calculation that examined 65,536 term pairs while recording 257 work units, and a coverage table whose allocation depends on the highest node ID. The consumer had no serialized expression or standalone reproducer available. The measurements below use synthetic algebraic expressions or isolated data structures. They establish the mechanisms and leave the contribution of each to the downstream timeouts open.

## 1. Word-algebra interval search loses its depth and undercounts pairs

**Present in 0.32.37, 0.32.43 and 0.32.44.** When both AND and XOR forms of a pair are available, `search` asks `range` about the whole operand. That calls `interval`, which starts the depth at zero again. Instrumenting 24 nested `(v ^ y) + (v & y)` forms produced **25 active search frames**, each with depth argument zero, despite `BOUND_DEPTH = 3`. Work grew linearly on that example. A separate sum of distinct `floor(xᵢ/2)` terms exposed the quadratic cost. With 64 terms it examined 4,096 pairs and charged 65 algebra units. With 256 terms it examined **65,536 pairs and charged 257**. The success counter limits recognized digit identities and does little for a scan in which no pair matches. [Depth reset](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/words/form.rs#L1204) · [Pair loop](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/words/form.rs#L1342)

The local allowance is checked between reads. Metering at the end of the cone cannot interrupt a single large read. The memo also discarded all 131,072 entries on one more insertion in a local probe. Re-reading a previously cached form then charged work again. Pass the depth through `range`, charge before pair scans and recursion, and return a conservative bound or decline when the allowance runs out. The nested form and the all-miss floor scan make deterministic regression tests. Cache eviction is a separate optimization whose priority depends on measured hit rates. [Memo eviction](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/words/form.rs#L1153) · [Per-read admission](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/words/write.rs#L711)

## 2. A single division can exceed the mini-prover’s circuit cap

**The divider already checked limits between word operations in 0.32.37. Respelling first shipped in 0.32.39 and is unchanged between 0.32.43 and 0.32.44.** Each restoring-divider iteration constructs a subtraction and conditional selection for a partial remainder. Its loop takes an AIG builder with no remaining-gate allowance. The surrounding blaster checks size between expressions. The respelling proof checks the finished circuit before invoking SAT. [Restoring division](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/prove/blast.rs#L915) · [Mini-prover admission](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/prove/respelled.rs#L743)

With three distinct variables, a 16,384-node cap and zero SAT conflicts, the public native blaster built **56,710** nodes for `(x /u y) == z` at width 64 and **228,102** at width 128 before reporting `TooLarge`. The 128-bit signed quotient and remainder probes built 215,013 and 215,010 nodes respectively. The standalone divider emitted identical gate counts in 0.32.37 and 0.32.44 for all four operations at widths 8, 16, 32, 64 and 128. Respelling introduced another path to that same cost. Its passes share a ceiling of 16 uncached candidate proofs per invocation, and each mini SAT search has conflict and propagation caps. The gap is the work to construct and evaluate the candidates outside the caller’s deterministic allowance. [Candidate limits](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/prove/respelled.rs#L37) · [Proof stages](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/prove/respelled.rs#L709)

A separate instrumented run hit the same counts **inside the respelling mini-prover**. The assumption was `z == udiv(x,y)` and the candidate was `z == udiv(x-urem(x,y),y)`. With simplify fuel zero, a caller AIG cap of one, and zero conflicts and propagations, the mini-prover built 56,710 nodes at width 64 and 228,102 at width 128, then returned the original expression. At width 16 it built 7,041 nodes. The following public API probe reproduces the unsigned 64- and 128-bit counts with the crate’s default features.

```rust
use bitwright::{Context, ParseOptions, Width};
use bitwright::prove::{Incremental, Limits};

fn main() -> Result<(), bitwright::Error> {
    for bits in [64, 128] {
        let mut cx = Context::new();
        let options = ParseOptions::width(Width::new(bits)?);
        let pred = cx.parse("udiv(x,y) == z", &options)?;
        let mut solver = Incremental::new(16_384);
        let result = solver.solve(&mut cx, &[pred], Limits::conflicts(0))?;
        println!("{bits} bits: {result:?}, {} nodes", solver.nodes());
    }
    Ok(())
}
```

Check or reserve circuit fuel while emitting each divider row and propagate exhaustion out of the word operation. Share a deterministic allowance across respelling’s enumeration, circuit building and proof attempts. The 16-candidate limit restarts for each invocation, and one question can invoke respelling on several units. Test peak gate counts at widths 64 and 128, tiny-fuel behavior, and preservation of the original predicate on exhaustion, including a zero divisor. [Repeated invocation](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/prove/mod.rs#L2297)

## 3. Guarded substitution revisits overlapping expression graphs

The push pass visits candidate selects, Boolean conjunctions and products. `put_with` can walk an entire arm and allocate temporary tables even when substitution produces the same expression. `max_new` counts newly interned nodes and the 512-site cap counts successful rewrites. Neither measures visits spent on failed attempts. Some paths have cheap exits, and single-use conjunction spines are already flattened. The overlap matters when many distinct guards cause the same or nested arms to be traversed. The issue exists in 0.32.37. Version 0.32.43 added a fast exit when the root has no candidate sites, and 0.32.44 extended the kinds of symbolic mask facts that can reach the same machinery. [Guard specialization](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/context.rs#L1023) · [Outer traversal](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/context.rs#L1363)

Build `xᵢ = select(gᵢ == 0, xᵢ₋₁, aᵢ)` from fresh eight-bit symbols. At 16, 32, 64 and 128 selects, the descendant visits inside `put_with` were **1,581, 6,237, 24,765 and 98,685**, respectively, in all three releases. The public 0.32.43 and 0.32.44 context-only engines completed with zero allowed new nodes and zero pass work after warming the arena. All four outputs were unchanged. This establishes quadratic growth without attributing work to `substitute_ids`, which can return early. Charge unsuccessful cone visits as they occur, and share cone membership between specializations where the expression is identical. Test this exact all-miss shape at tiny budgets. [Cone construction](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/context.rs#L1064)

## 4. Bit-position MBA classification spends work outside its counter

This module first shipped in 0.32.39 and is identical in 0.32.43 and 0.32.44. `core_constant` tries two classifications, may repeat both for each of four changes of variables, and may run another pair for masked sums. The local work counter is documented in evaluation and Möbius units. The engine converts that counter to `PassWork`, leaving the structural work invisible. Each trial builds a map of per-node records. Bitwise records can also allocate a vector indexed by bit position. [Trials](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/bitpos_mba.rs#L1064) · [Classifier](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/bitpos_mba.rs#L1670) · [Engine charge](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/linear_mba.rs#L3934)

The node limit has a separate gap. Build `xᵢ = yᵢ - xᵢ₋₁` from fresh 32-bit symbols. With `max_work=1`, `max_nodes=1` and `xorsum=false`, the public `mba::decide_linear_const` made **36, 132, 516 and 2,052 traversal-stack pops** in its classifiers in both 0.32.43 and 0.32.44 for 16, 64, 256 and 1,024 subtractions. All returned `None`. The limit checks the completed postorder list, so descending through nodes before the first leaf escapes the cap. A separate 32-addend case used 194 classifier pops and reported zero work. Count on discovery, budget candidate generation as well as classification, and preserve the ability to retry a budget-limited result. Use the one-node subtraction case as a regression. [Completed-node check](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/bitpos_mba.rs#L1692) · [Affine candidate traversal](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/bitpos_mba.rs#L1313)

## 5. Word-pass coverage allocates according to the highest node ID

**Present in all three releases.** `words::State::begin` calls `covered.clear()` without supplying the current arena length. With the default logical length of zero, touching high IDs initially uses sparse storage. Once 1,024 distinct sparse entries are present, the next insertion can promote to a dense stamp table sized to the highest ID. Using the release’s `Slots<()>` with 1,025 descending IDs near 2 million and 8 million allocated **8,000,000 and 32,000,000 bytes** of stamps. With `begin(arena_len)` both cases stayed sparse. A dense table can be reused across epochs. The first allocation and subsequent higher IDs are where this costs time and memory. [Phase initialization](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/words/mod.rs#L143) · [Storage promotion](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/mod.rs#L156)

Pass `cx.len()` into the word phase’s initialization and use `covered.begin(len)`. Test sparse, high-ID coverage and reuse in the next phase. The existing cone traversal charges work for visiting nodes. The extra cost here is allocating and initializing stamp storage for nodes outside the visited cone. [Cone traversal and marking](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/words/mod.rs#L634) · [Phase entry](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/mod.rs#L2282)

## 6. XOR forms have variable cost per unit of pass work

The XOR pass charges one unit when it expands a recognized node. Cached forms can require reconstructing or cloning the entire term vector, and merging two forms reads their terms. Regular forms cap at 64 terms and retained whole forms at 1,024. Whole-form lookups have an additional charge in groups of 64 term reads. The ordinary merge costs and the per-lookup rounding are underrepresented. Known-bit queries made during OR disjointness checks can also debit the separate fact budget. [Base charge](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/xor.rs#L164) · [Term merge and charge](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/xor.rs#L287) · [Cached forms](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/forms.rs#L67)

I instrumented the released XOR code in isolated copies of 0.32.37 and 0.32.44. Each measurement used fresh 64-bit symbols, the XOR phase alone, and one round. “Merge terms” counts both operands’ term counts on entry to `sum_of`. `PassWork` and `FactWork` are the whole phase’s reported counters.

| 64-symbol expression | Version | Expanded forms | Merge terms | PassWork | FactWork |
|---|---|---:|---:|---:|---:|
| Balanced XOR tree | Both | 63 | 384 | 638 | 0 |
| Left-associated XOR chain | Both | 63 | 2,079 | 2,333 | 0 |
| Chain built by `v = (v + 5) ^ xᵢ` | 0.32.37 | 63 | 126 | 508 | 0 |
| Same mixed chain | 0.32.44 | 127 | 126 | 572 | 188 |

The base form charge hides variation in merge cost, but other phase charges already capture some shape dependence. Both pure XOR graphs gave identical counters across versions. The mixed graph shows a version-specific increase. By 0.32.43 the traversal followed additions and subtractions with a constant operand and requested known bits there. Version 0.32.44 retains it. Before changing the global fuel schedule, measure term reads across nodes, preserve fractional charges for whole-form reads, and see which cached vectors can be borrowed. Use all three shapes as regression cases. [Constant arithmetic inside XOR](https://github.com/valeria-org/bitwright/blob/v0.32.44/bitwright/src/engine/pass/xor.rs#L228)
