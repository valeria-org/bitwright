"""Generate small SMT-LIB workloads with known answers and time complete CLI runs.

Run from the repository root. See compare/README.md for the two-build procedure.
"""

import argparse
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
import time


@dataclass
class Session:
    name: str
    logic: str
    body: list[str]
    answers: str = "s"

    def text(self):
        lines = [f"(set-logic {self.logic})", *self.body]
        checks = sum(line.startswith("(check-sat") for line in lines)
        if not checks:
            lines.append("(check-sat)")
            checks = 1
        assert checks == len(self.answers)
        return "\n".join(lines) + "\n"

    def expected(self):
        return ["sat" if x == "s" else "unsat" for x in self.answers]


def declarations(count, sort):
    return [f"(declare-const x{i} {sort})" for i in range(count)]


def bv(value, width=32):
    return f"(_ bv{value} {width})"


def sessions():
    n = 512
    words = declarations(n, "(_ BitVec 32)")
    growing = words.copy()
    for i in range(n):
        growing += [f"(assert (= x{i} {bv(i + 5)}))", "(check-sat)"]
    yield Session("append512", "QF_BV", growing, "s" * n)

    chain = [f"(assert (bvule x{i} x{i + 1}))" for i in range(n - 1)]
    scoped = words + chain + ["(check-sat)"]
    for i in range(12):
        # The added strict edge closes a cycle.
        scoped += ["(push 1)", f"(assert (bvult x511 x{i}))", "(check-sat)", "(pop 1)"]
    yield Session("scopes512", "QF_BV", scoped, "s" + "u" * 12)
    yield Session("repeat500", "QF_BV", words + chain + ["(check-sat)"] * 500, "s" * 500)

    signed = declarations(36, "(_ BitVec 256)")
    signed += [f"(assert (bvsle x{i} x{i + 1}))" for i in range(35)]
    signed.append("(assert (bvslt x35 x0))")
    yield Session("signed-cycle", "QF_BV", signed, "u")

    definitions = declarations(600, "(_ BitVec 32)")
    definitions += [
        f"(assert (= x{i + 1} (bvxor (bvadd x{i} {bv(i + 11)}) {bv(i + 350)})))"
        for i in range(599)
    ]
    definitions.append(f"(assert (= x0 {bv(1768)}))")
    yield Session("definitions600", "QF_BV", definitions)

    # No wrap is possible. Setting x_i = 2*i gives a packing.
    board = declarations(40, "(_ BitVec 8)")
    packing = board + [f"(assert (bvule x{i} #x50))" for i in range(40)]
    packing += [
        f"(assert (or (bvule (bvadd x{i} #x02) x{j}) (bvule (bvadd x{j} #x02) x{i})))"
        for i, j in combinations(range(40), 2)
    ]
    yield Session("packing40", "QF_BV", packing)

    # Row, column, and both diagonal projections of the 40-queens problem.
    board += [f"(assert (bvult x{i} #x28))" for i in range(40)]
    for op in [None, "bvadd", "bvsub"]:
        terms = [f"({op} x{i} {bv(i, 8)})" if op else f"x{i}" for i in range(40)]
        board.append("(assert (distinct " + " ".join(terms) + "))")
    yield Session("queens40", "QF_BV", board)

    # Ten choices of a distinct resource from nine resources.
    seats = declarations(90, "Bool")
    for row in range(10):
        names = [f"x{9 * row + j}" for j in range(9)]
        seats.append("(assert (or " + " ".join(names) + "))")
    for i, j in combinations(range(10), 2):
        for k in range(9):
            seats.append(f"(assert (or (not x{9*i+k}) (not x{9*j+k})))")
    yield Session("assignment10", "QF_BV", seats, "u")

    calls = declarations(128, "(_ BitVec 16)")
    calls.append("(declare-fun f ((_ BitVec 16)) (_ BitVec 16))")
    calls += [f"(assert (= (f x{i}) {bv(i % 15 + 1, 16)}))" for i in range(128)]
    yield Session("function128", "QF_UFBV", calls)

    # The read position differs from every write position.
    stores = declarations(129, "(_ BitVec 16)")
    stores.append("(declare-const a (Array (_ BitVec 16) (_ BitVec 16)))")
    term = "a"
    for i in range(128):
        stores.append(f"(assert (distinct x{i} x128))")
        term = f"(store {term} x{i} {bv(i, 16)})"
    stores.append(f"(assert (distinct (select {term} x128) (select a x128)))")
    yield Session("stores128", "QF_ABV", stores, "u")

    # Each pair of paths forces equality of the endpoints.
    diamonds = ["(declare-sort U 0)"] + declarations(97, "U")
    for i in range(0, 96, 3):
        diamonds.append(
            f"(assert (or (and (= x{i} x{i+1}) (= x{i+1} x{i+3}))"
            f" (and (= x{i} x{i+2}) (= x{i+2} x{i+3}))))"
        )
    diamonds.append("(assert (distinct x0 x96))")
    yield Session("diamonds32", "QF_UF", diamonds, "u")

    # Swapping stores at distinct indices leaves the same array.
    yield Session("swap", "QF_AX", [
        "(declare-sort Index 0)", "(declare-sort Elem 0)",
        "(declare-const a (Array Index Elem))",
        "(declare-const i Index)", "(declare-const j Index)",
        "(declare-const x Elem)", "(declare-const y Elem)",
        "(assert (distinct i j))",
        "(assert (distinct (store (store a i x) j y) (store (store a j y) i x)))",
    ], "u")

    # Integer separation and strict real bounds select different witnesses.
    steps = declarations(2048, "Int")
    steps += [f"(assert (< x{i} x{i+1}))" for i in range(2047)]
    steps.append("(assert (<= x2047 x0))")
    yield Session("integer-cycle", "QF_IDL", steps, "u")
    yield Session("open-interval", "QF_RDL", [
        "(declare-const x Real)", "(assert (< 0.0 x))",
        "(assert (< x (/ 1.0 1000.0)))", "(check-sat)",
        "(assert (>= x 0.001))", "(check-sat)",
    ], "su")

    yield Session("integrality", "QF_LIA", [
        "(declare-const x Int)", "(declare-const y Int)",
        "(assert (= (+ (* 2 x) (* 3 y)) 11))", "(assert (>= x 0))",
        "(assert (>= y 0))", "(assert (= (mod x 2) 0))", "(check-sat)",
        "(assert (> y 1))", "(check-sat)",
    ], "su")
    yield Session("strict-sum", "QF_LRA", [
        "(declare-const x Real)", "(declare-const y Real)",
        "(assert (> (+ x y) 4.0))", "(assert (< (* 2.0 x) 4.0))",
        "(check-sat)", "(assert (<= y 2.0))", "(check-sat)",
    ], "su")


def arithmetic_sessions():
    # The first assertion fixes x0 and each next equation forces xi = 1.
    # Only the temporary assumptions and the final conflict contradict this.
    n = 144
    for logic in ("QF_IDL", "QF_RDL", "QF_LIA", "QF_LRA"):
        tag = logic[3:].lower()
        linear = logic in ("QF_LIA", "QF_LRA")
        sort = "Real" if logic in ("QF_RDL", "QF_LRA") else "Int"
        base = declarations(n, sort) + ["(assert (= x0 1))"]
        for i in range(1, n):
            op, rhs = ("+", 2) if linear else ("-", 0)
            base.append(f"(assert (= ({op} x{i} x{i - 1}) {rhs}))")

        checks = ["(check-sat)"] * 150
        yield Session(f"{tag}-repeat", logic, base + checks, "s" * len(checks))
        conflict = base + [f"(assert (> x{n - 1} 2))"]
        yield Session(f"{tag}-conflict", logic, conflict + checks, "u" * len(checks))

        extend = base + ["(check-sat)"]
        scoped = base + ["(check-sat)"]
        for i in range(n):
            bound = f"(assert (<= x{i} {i + 1}))"
            extend += [bound, "(check-sat)"]
            scoped += ["(push 1)", bound, f"(check-sat-assuming ((> x{i} 0)))", "(pop 1)"]
        yield Session(f"{tag}-extend", logic, extend, "s" * (n + 1))
        yield Session(f"{tag}-scope", logic, scoped, "s" * (n + 1))

        alternate = base + ["(check-sat)"]
        for i in range(45):
            alternate += [f"(check-sat-assuming ((< x{i} 1)))", "(check-sat)"]
        yield Session(f"{tag}-alternate", logic, alternate, "s" + "us" * 45)


def function_chain(logic, sort, depth, name):
    # Requiring equal inputs forces equal outputs at every depth.
    # Otherwise the identity function satisfies the query.
    left, right = "x0", "x1"
    for _ in range(depth):
        left, right = f"(f {left})", f"(f {right})"
    body = [f"(declare-fun f ({sort}) {sort})", *declarations(2, sort),
            f"(assert (distinct {left} {right}))", "(check-sat)",
            "(check-sat-assuming ((= x0 x1)))", "(check-sat)"]
    return Session(name, logic, body, "sus")


def function_sessions():
    for logic in ("QF_UFIDL", "QF_UFLIA", "QF_UFLRA"):
        tag = logic[3:].lower()
        sort = "Real" if logic == "QF_UFLRA" else "Int"
        fn = f"(declare-fun f ({sort}) {sort})"
        base = [fn, *declarations(2, sort)]
        yield function_chain(logic, sort, 24, f"{tag}-chain")

        # A missing row can have any value. Completing the table forces f(x0) = x0+1.
        n = 48
        domain = " ".join(f"(= x0 {i})" for i in range(n))
        table = base + [f"(assert (or {domain}))", "(assert (distinct (f x0) (+ x0 1)))"]
        table += [f"(assert (= (f {i}) {i + 1}))" for i in range(n - 1)]
        table += ["(check-sat)", "(push 1)", f"(assert (= (f {n - 1}) {n}))",
                  "(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"{tag}-table", logic, table, "sus")

        # Check a fixed interpretation repeatedly, then recheck it after temporary aliases.
        repeat = [fn, *declarations(n, sort)]
        for i in range(n):
            repeat += [f"(assert (= x{i} {i}))", f"(assert (= (f x{i}) {n - i}))"]
        yield Session(f"{tag}-repeat", logic, repeat + ["(check-sat)"] * 60, "s" * 60)
        scoped = repeat + ["(check-sat)"]
        for i in range(n):
            scoped += ["(push 1)", f"(assert (= (f {i}) {n - i}))", "(check-sat)", "(pop 1)"]
        yield Session(f"{tag}-scope", logic, scoped, "s" * (n + 1))

        # Predicates can use Boolean and numeric arguments in the same tuple.
        pred = base + [
            f"(declare-fun p ({sort} Bool) Bool)",
            "(assert (p (+ x0 1) (< x0 x1)))", "(assert (not (p x1 true)))",
            "(check-sat)", "(check-sat-assuming ((= x1 (+ x0 1))))", "(check-sat)",
        ]
        yield Session(f"{tag}-predicate", logic, pred, "sus")


def array_sessions():
    arr = "(Array Int Int)"
    a = f"(declare-const a {arr})"

    # Reads from a long chain of writes at translated indices.
    writes = "a"
    for i in range(64):
        writes = f"(store {writes} (+ x0 {i}) {i + 1})"
    yield Session("array-stores64", "QF_ALIA", [
        a, *declarations(1, "Int"), f"(define-const b {arr} {writes})",
        "(assert (distinct (select b x0) 1))",
    ], "u")

    # The observed value depends on which write was last.
    base = [a, *declarations(3, "Int")]
    yield Session("array-alias", "QF_ALIA", [
        *base, "(assert (= (select (store (store a x0 1) x1 2) x2) 1))",
        "(check-sat)", "(check-sat-assuming ((= x1 x2)))",
        "(check-sat-assuming ((= x0 x2) (distinct x0 x1)))", "(check-sat)",
    ], "suss")

    # Only the modified index can distinguish these arrays.
    witness = [*base, f"(define-const b {arr} (store a x0 42))",
               "(assert (distinct (select b x1) (select a x1)))", "(check-sat)"]
    for i in range(1, 25):
        witness += ["(push 1)", f"(assert (= x1 (+ x0 {i})))", "(check-sat)",
                    "(pop 1)", "(check-sat)"]
    yield Session("array-witness", "QF_ALIA", witness, "s" + "us" * 24)

    # Choose one update per step. No update may change the observed cell.
    path = [*base, "(assert (distinct x0 x1))", "(assert (= (select a x0) 3))"]
    prev = "a"
    for i in range(20):
        nxt = f"a{i}"
        path += [f"(declare-const p{i} Bool)", f"(declare-const {nxt} {arr})",
                 f"(assert (= {nxt} (ite p{i} (store {prev} x1 {i}) {prev})))"]
        prev = nxt
    path += ["(check-sat)", f"(check-sat-assuming ((distinct (select {prev} x0) 3)))",
             "(check-sat)"]
    yield Session("array-choices", "QF_ALIA", path, "sus")

    repeat = [*base, f"(declare-const b {arr})", "(assert (= b (store a x0 7)))"]
    repeat += [f"(assert (= (select b (+ x0 {i})) {i + 7}))" for i in range(24)]
    yield Session("array-repeat", "QF_ALIA", repeat + ["(check-sat)"] * 40, "s" * 40)

    # Swaps at disjoint pairs of indices commute.
    def swap(name, source, i, j):
        updated = f"(store (store {source} {i} (select {source} {j})) {j} (select {source} {i}))"
        return f"(define-const {name} {arr} {updated})"

    commute = [a, *declarations(4, "Int"), swap("b", "a", "x0", "x1"),
               swap("c", "a", "x2", "x3"), swap("d", "b", "x2", "x3"),
               swap("e", "c", "x0", "x1"), "(assert (distinct d e))",
               "(check-sat)", "(check-sat-assuming ((distinct x0 x1 x2 x3)))", "(check-sat)"]
    yield Session("array-swaps", "QF_AUFLIA", commute, "sus")

    # An uninterpreted function respects equality of the whole array.
    yield Session("array-arg", "QF_AUFLIA", [
        *base, f"(declare-fun f ({arr}) Int)",
        "(assert (distinct (f a) (f (store a x0 x1))))", "(check-sat)",
        "(check-sat-assuming ((= (select a x0) x1)))", "(check-sat)",
    ], "sus")
    yield Session("array-result", "QF_AUFLIA", [
        *base, f"(declare-fun g (Int) {arr})",
        "(assert (= (select (g x0) x2) 1))", "(assert (= (select (g x1) x2) 2))",
        "(check-sat)", "(check-sat-assuming ((= x0 x1)))", "(check-sat)",
    ], "sus")


def mixed_sessions():
    nonintegral = [
        "(declare-const x Real)", "(declare-const i Int)",
        "(assert (< (- 1.0) x))", "(assert (< x 0.0))",
        "(assert (= i (to_int x)))",
    ]
    yield Session("mixed-floor", "QF_LIRA", [
        *nonintegral, "(check-sat)", "(push 1)", "(assert (>= i 0))",
        "(check-sat)", "(pop 1)", "(check-sat-assuming ((is_int x)))", "(check-sat)",
    ], "suus")
    yield Session("mixed-alternate", "QF_LIRA", [
        *nonintegral,
        *["(check-sat-assuming ((= i 0)))", "(check-sat)"] * 64,
    ], "us" * 64)
    yield Session("mixed-strict", "QF_LIRA", [
        "(declare-const r Real)", "(declare-const n Int)",
        "(assert (> r 0.0))", "(assert (< r 1.0))",
        "(assert (= (* 2 r) (to_real n)))", "(check-sat)",
        "(check-sat-assuming ((distinct n 1)))", "(check-sat)",
    ], "sus")
    yield Session("mixed-grid", "QF_LIRA", [
        *(f"(declare-const i{i} Int)" for i in range(32)),
        "(declare-const r Real)",
        *(f"(assert (= r (+ (/ (to_real i{i}) 3) {i}.0)))" for i in range(32)),
        "(check-sat-assuming ((= r 0.0)))",
        "(assert (= r 0.5))", "(check-sat)",
    ], "su")
    yield Session("mixed-projection", "QF_LIRA", [
        "(declare-const x Real)", "(declare-const y Real)",
        "(assert (is_int (- x y)))", "(check-sat)",
        "(assert (is_int (+ (* 2 (- x y)) (/ 1 3))))", "(check-sat)",
    ], "su")
    yield Session("mixed-functions", "QF_UFLIRA", [
        "(declare-fun f (Real) Int)", "(declare-fun g (Int) Real)",
        "(declare-const i Int)", "(declare-const x Real)",
        "(assert (= x (to_real i)))", "(assert (= i 4))",
        "(assert (= (g (f x)) (/ 3 2)))", "(check-sat)",
        "(check-sat-assuming ((is_int (g (f 4.0)))))", "(check-sat)",
    ], "sus")
    yield Session("mixed-predicate", "QF_UFLIRA", [
        "(declare-fun p (Int Real) Bool)", "(declare-const x Real)",
        "(assert (= x (- 3.25)))", "(assert (p (to_int x) x))",
        "(check-sat)", "(assert (not (p (- 4) (- (/ 13 4)))))", "(check-sat)",
    ], "su")


def capacity_sessions():
    for n in (16, 128, 512):
        # Each pair needs at least one unit. Every group of four pairs
        # can use at most four, so both members of a pair cannot be set.
        body = declarations(8 * n, "Int")
        for i in range(8 * n):
            body.extend([f"(assert (>= x{i} 0))", f"(assert (<= x{i} 1))"])
        for i in range(0, 8 * n, 2):
            body.append(f"(assert (>= (+ x{i} x{i+1}) 1))")
        for i in range(0, 8 * n, 8):
            row = " ".join(f"x{j}" for j in range(i, i + 8))
            body.append(f"(assert (<= (+ {row}) 4))")
        yield Session(f"capacity-{n}", "QF_LIA", [
            *body, "(check-sat)", "(push 1)", "(assert (= x0 1))",
            "(assert (= x1 1))", "(check-sat)", "(pop 1)", "(check-sat)",
        ], "sus")
    yield Session("capacity-shifted", "QF_LIA", [
        *declarations(3, "Int"),
        "(assert (and (>= x0 9) (<= x0 10) (>= x1 (- 4)) (<= x1 (- 3))))",
        "(assert (not (or (< x2 0) (> x2 1))))",
        "(assert (>= (+ (* 5 x0) (* (- 3) x1) (* 2 x2)) 62))",
        "(assert (<= (+ (* 2 x0) (* (- 4) x1) (* 3 x2)) 36))",
        "(check-sat)", "(check-sat-assuming ((= x2 1)))", "(check-sat)",
    ], "sus")


def scheduling_sessions():
    # Evenly spaced batches witness the loose horizon. Reducing the
    # last start by one removes one whole slot on every lane.
    for n, lanes in ((5, 2), (7, 2), (7, 3), (9, 3)):
        length = 4
        latest = (n - 1) // lanes * length
        body = declarations(n, "Int")
        for i in range(n):
            body.append(f"(assert (and (>= x{i} 0) (<= x{i} {latest})))")
            names = [f"lane_{i}_{k}" for k in range(lanes)]
            body.extend(f"(declare-const {name} Bool)" for name in names)
            body.append(f"(assert (or {' '.join(names)}))")
            for j in range(i):
                for k, name in enumerate(names):
                    body.append(f"(assert (or (not {name}) (not lane_{j}_{k}) "
                                f"(<= (+ x{i} {length}) x{j}) (<= (+ x{j} {length}) x{i})))")
        body.extend(["(check-sat)", "(push 1)"])
        body.extend(f"(assert (< x{i} {latest}))" for i in range(n))
        body.extend(["(check-sat)", "(pop 1)", "(check-sat)"])
        yield Session(f"lanes-{n}-{lanes}", "QF_IDL", body, "sus")

    # Each row and column occupies one unit at a time. Starting (i,j)
    # at (i+j) mod n fits in n units. A single row needs at least n.
    for n, real in ((3, False), (4, False), (4, True)):
        body = declarations(n * n, "Real" if real else "Int")
        for i in range(n * n):
            body.append(f"(assert (and (>= x{i} 0) (<= x{i} {n-1})))")
            for j in range(i):
                if i // n == j // n or i % n == j % n:
                    body.append(f"(assert (or (<= (+ x{i} 1) x{j}) (<= (+ x{j} 1) x{i})))")
        body.extend(["(check-sat)", "(push 1)"])
        body.extend(f"(assert (< x{i} {n-1}))" for i in range(n))
        body.extend(["(check-sat)", "(pop 1)", "(check-sat)"])
        yield Session(f"grid-{n}-{'real' if real else 'int'}", "QF_RDL" if real else "QF_IDL", body, "sus")


def memory_sessions():
    word = "(_ BitVec 32)"
    array = f"(Array {word} {word})"
    base = f"(declare-const a {array})"

    # Different orders produce the same array even when addresses
    # collide, because equal addresses receive equal data.
    for n in (6, 10, 14):
        body = [base, *declarations(n, word)]

        def write(order):
            out = "a"
            for i in order:
                out = f"(store {out} x{i} (bvxor x{i} {bv(123)}))"
            return out

        left, right = write(range(n)), write(reversed(range(n)))
        body.append(f"(assert (distinct {left} {right}))")
        yield Session(f"reverse-stores-{n}", "QF_ABV", body, "u")

    # The read can change only if its address is inside the written
    # interval. The test uses modular subtraction to include wraparound.
    for n in (8, 24, 48):
        body = [base, *declarations(2, word)]
        out = "a"
        for i in range(n):
            out = f"(store {out} (bvadd x0 {bv(i)}) {bv(i + 1)})"
        body += [f"(assert (distinct (select {out} x1) (select a x1)))", "(check-sat)",
                 "(push 1)", f"(assert (bvuge (bvsub x1 x0) {bv(n)}))",
                 "(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"read-outside-{n}", "QF_ABV", body, "sus")

    # Each pass places the maximum remaining element at the end.
    # An unsigned inversion in the final array is impossible.
    for n in (4, 5, 6):
        body = [base]
        state = "a"
        step = 0
        for end in reversed(range(1, n)):
            for i in range(end):
                x = f"(select {state} {bv(i)})"
                y = f"(select {state} {bv(i+1)})"
                swap = f"(store (store {state} {bv(i)} {y}) {bv(i+1)} {x})"
                step += 1
                body.append(f"(define-fun a{step} () {array} (ite (bvult {y} {x}) {swap} {state}))")
                state = f"a{step}"
        output = [f"(select {state} {bv(i)})" for i in range(n)]
        inversions = " ".join(f"(bvult {y} {x})" for x, y in zip(output, output[1:]))
        body.append(f"(assert (or {inversions}))")
        yield Session(f"order-{n}", "QF_ABV", body, "u")

    # Compare a complete lookup table with its weighted bit sum.
    for k in (4, 6, 7):
        index = f"(_ BitVec {k})"
        weights = [3 + 7 * i for i in range(k)]
        body = [f"(declare-const t (Array {index} {word}))", f"(declare-const x {index})"]
        out = "t"
        for j in range(1 << k):
            value = 5 + sum(w for i, w in enumerate(weights) if j & (1 << i))
            out = f"(store {out} {bv(j,k)} {bv(value)})"
        expected = bv(5)
        for i, w in enumerate(weights):
            bit = f"((_ zero_extend 31) ((_ extract {i} {i}) x))"
            expected = f"(bvadd {expected} (bvmul {bit} {bv(w)}))"
        body.append(f"(assert (distinct (select {out} x) {expected}))")
        yield Session(f"weighted-table-{k}", "QF_ABV", body, "u")


def closure_sessions():
    # The final check has to interpret all the intermediate results
    # after the equality assumption is removed.
    for logic, sort in [("QF_UFIDL", "Int"), ("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")]:
        yield function_chain(logic, sort, 96, f"{logic[3:].lower()}-chain-96")

    # A left projection on all named pairs also projects on any
    # pair drawn from those labels. The sort can contain other values.
    for n in (4, 6, 8):
        labels = [f"a{i}" for i in range(n)]
        body = ["(declare-sort U 0)", "(declare-fun f (U U) U)"]
        body += [f"(declare-const {x} U)" for x in [*labels, "x", "y"]]
        body.append(f"(assert (distinct {' '.join(labels)}))")

        def bound(term):
            choices = " ".join(f"(= {term} {v})" for v in labels)
            return f"(assert (or {choices}))"

        for i in labels:
            for j in labels:
                body += [bound(f"(f {i} {j})"), f"(assert (= (f {i} {j}) {i}))"]
        body += [bound("y"), "(assert (distinct (f x y) x))", "(check-sat)",
                 "(push 1)", bound("x"), "(check-sat)", "(assert (distinct x y))",
                 "(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"projection-{n}", "QF_UF", body, "suus")

    # A false leading argument may be folded to a zero extension.
    # A named Boolean circuit supplies the other application key.
    for n in (64, 128, 256):
        body = ["(declare-sort U 0)", "(declare-fun read (Bool U) U)",
                "(declare-const x U)", "(declare-const y U)", "(assert (= x y))",
                "(declare-const bit Bool)"]
        last = "bit"
        for i in range(n):
            body += [f"(declare-const d{i} Bool)",
                     f"(assert (= d{i} (ite (= x y) {last} (not {last}))))"]
            last = f"d{i}"
        body += [f"(assert (distinct (read false x) (read {last} y)))",
                 "(check-sat)", "(push 1)", "(assert (not bit))", "(check-sat)",
                 "(assert bit)", "(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"boolean-key-{n}", "QF_UF", body, "suus")

    # Guarded integer equalities expand to two conditional bounds.
    # Each choice increases the total by either one or three.
    for n in (16, 32, 48):
        body = declarations(n + 1, "Int") + ["(assert (= x0 0))"]
        for i in range(n):
            body += [f"(declare-const b{i} Bool)",
                     f"(assert (or b{i} (= x{i+1} (+ x{i} 1))))",
                     f"(assert (or (not b{i}) (= x{i+1} (+ x{i} 3))))"]
        body += [f"(assert (>= x{n} {3*n-2}))", "(check-sat)", "(push 1)",
                 "(assert (not b0))", "(assert (not b1))", "(check-sat)",
                 "(assert (not b2))", "(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"guarded-sum-{n}", "QF_LIA", body, "suus")


def discrete_sessions():
    # One component per pair. Every component uses five units in total.
    # An even split of x=3 and x=0 attains both bounds with equality.
    for n in (8, 12, 16):
        body = declarations(2 * n, "Int")
        for i in range(n):
            body.append(f"(assert (or (= x{i} 0) (= x{i} 3)))")
            body.append(f"(assert (= x{n+i} (- 5 x{i})))")
        left = " ".join(f"x{i}" for i in range(n))
        right = " ".join(f"x{i}" for i in range(n, 2 * n))
        body += [f"(assert (<= (+ {left}) {3*n//2}))",
                 f"(assert (<= (+ {right}) {7*n//2}))",
                 "(check-sat)", "(push 1)", f"(assert (< (+ {right}) {7*n//2}))",
                 "(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"inventory-{n}", "QF_LIA", body, "sus")

    # A packed integer w = u + base * v. The asserted bound on w0
    # forces its high part to 1, even for bases outside signed 64 bits.
    for bits in (32, 64, 80):
        base = 1 << bits
        n = 6
        body = []
        for i in range(n):
            for name, limit in (("u", base), ("v", 2), ("w", 2 * base)):
                body += [f"(declare-const {name}{i} Int)",
                         f"(assert (and (>= {name}{i} 0) (< {name}{i} {limit})))"]
            body.append(f"(assert (= w{i} (+ u{i} (* {base} v{i}))))")
            if i:
                body.append(f"(assert (or (< w{i-1} w{i}) (= w{i-1} w{i})))")
        body += [f"(assert (>= w0 {base}))", "(check-sat)", "(push 1)",
                 "(assert (= v0 0))", "(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"packing-{bits}", "QF_LIA", body, "sus")

    # n rows can each pick their own machine. Making one more row
    # mandatory forces two rows to use the same machine.
    for n in (5, 6, 7):
        body = [f"(declare-const load0_{j} Int)" for j in range(n)]
        loads = " ".join(f"load0_{j}" for j in range(n))
        body.append(f"(assert (= (+ {loads}) {n*(n+1)//2}))")
        for i in range(n + 1):
            names = [f"active{i}_{j}" for j in range(n)]
            body += [f"(declare-const {name} Bool)" for name in names]
            for j, name in enumerate(names):
                body.append(f"(assert (or (not {name}) (= load0_{j} {i+1})))")
                for k in range(i):
                    body.append(f"(assert (or (not {name}) (not active{k}_{j})))")
            if i == n:
                body += ["(check-sat)", "(push 1)"]
            body.append(f"(assert (or {' '.join(names)}))")
        body += ["(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"assignments-{n}", "QF_LIA", body, "sus")


def nonlinear_sessions():
    pair = ["(declare-const x Int)", "(declare-const y Int)"]
    yield Session("integer-area", "QF_NIA", [
        *pair, "(assert (and (> x 0) (< x y)))", "(assert (= (+ x y) 19))",
        "(assert (= (* x y) 84))", "(check-sat)",
        "(check-sat-assuming ((> x 7)))", "(check-sat)",
    ], "sus")
    yield Session("integer-squares", "QF_NIA", [
        "(declare-const x Int)", "(define-fun y () Int (- x 1000000000))",
        "(assert (<= (* y y) 1024))", "(check-sat-assuming ((= (* y y) 1024)))",
        "(check-sat-assuming ((= (* y y) 1023)))",
        "(check-sat-assuming ((< x 999999968)))", "(check-sat)",
    ], "suus")
    yield Session("integer-volume", "QF_NIA", [
        *pair, "(declare-const z Int)",
        "(assert (and (> x 0) (< x y) (< y z) (<= z 16)))",
        "(assert (= (* x y z) 336))", "(check-sat)",
        "(push 1)", "(assert (= (+ x y z) 21))", "(check-sat)",
        "(assert (distinct x 6))", "(check-sat)", "(pop 1)", "(check-sat)",
    ], "ssus")
    yield Session("integer-signed", "QF_NIA", [
        *pair, "(assert (and (>= x (- 32)) (<= x 31) (>= y (- 8)) (<= y 7)))",
        "(assert (= (* x y) 256))", "(check-sat)",
        "(check-sat-assuming ((>= x 0)))", "(check-sat-assuming ((= y (- 8))))",
    ], "sus")
    yield Session("integer-choice", "QF_NIA", [
        *pair, "(declare-const b Bool)", "(assert (or (= x (- 400)) (= x 700)))",
        "(assert (= y (ite b (- x 4) (+ x 2))))",
        "(check-sat-assuming ((= (* x y) 161600)))",
        "(check-sat-assuming ((= (* x y) 161601)))",
        "(check-sat-assuming ((= (* x y) 491400)))",
    ], "sus")
    yield Session("integer-zero", "QF_NIA", [
        *pair, "(assert (= (* x y) 0))",
        "(check-sat-assuming ((distinct x 0) (distinct y 0)))",
        "(check-sat-assuming ((> x 0)))", "(check-sat)",
    ], "uss")
    yield Session("integer-positive", "QF_NIA", [
        *pair, "(assert (and (> x 0) (> y 0)))",
        "(check-sat-assuming ((< (* x y) x)))",
        "(check-sat-assuming ((= (* x y) (+ x y))))", "(check-sat)",
    ], "uss")
    yield Session("integer-alternate", "QF_NIA", [
        *pair, "(assert (and (>= x 0) (<= x 24) (>= y 0) (<= y 24)))",
        "(assert (= (+ x y) 24))",
        *["(check-sat-assuming ((= (* x y) 144)))",
          "(check-sat-assuming ((= (* x y) 145)))"] * 32,
    ], "su" * 32)


def numeric_sessions():
    def fp(bits):
        return f"((_ to_fp 8 24) #x{bits:08x})"

    one, two = fp(0x3f800000), fp(0x40000000)
    for mode in ("RNE", "RTP", "RTN"):
        # The four additions incur at most one binary32 spacing apiece.
        # With |x| <= 1, each spacing is at most 2^-22. A final subtraction
        # of the rounded sums cannot produce a positive gap above 2^-18.
        body = declarations(3, "Float32")
        for i in range(3):
            body.append(f"(assert (fp.leq (fp.neg {one}) x{i} {one}))")
        lhs = f"(fp.add {mode} (fp.add {mode} x0 x1) x2)"
        rhs = f"(fp.add {mode} x0 (fp.add {mode} x1 x2))"
        body.append(f"(assert (fp.lt {fp(0x36800000)} (fp.sub {mode} {lhs} {rhs})))")
        yield Session(f"rounding-{mode}", "QF_FP", body, "u")

        # x=3.5, y=0 satisfies the first two lower bounds. Raising both
        # to 6 is impossible because the sum stays close to 2*x <= 8.
        body = declarations(2, "Float32")
        for i in range(2):
            body.append(f"(assert (fp.leq {fp(0xc0800000)} x{i} {fp(0x40800000)}))")
        for lower in (fp(0x40400000), fp(0x40c00000)):
            for op in ("add", "sub"):
                body.append(f"(assert (fp.leq {lower} (fp.{op} {mode} x0 x1)))")
            body.append("(check-sat)")
            if lower == fp(0x40400000):
                body.append("(push 1)")
        body += ["(pop 1)", "(check-sat)"]
        yield Session(f"linear-float-{mode}", "QF_FP", body, "sus")

        # The exact real minimum is 2. On [0.5,2] each rounding error
        # is below 2^-20, so a rounded result below 1.75 is impossible.
        body = declarations(1, "Float32")
        body += [f"(assert (fp.leq {fp(0x3f000000)} x0 {two}))",
                 f"(assert (fp.lt (fp.add {mode} x0 (fp.div {mode} {one} x0)) {fp(0x3fe00000)}))"]
        yield Session(f"reciprocal-{mode}", "QF_FP", body, "u")

    for n in (6, 18, 36):
        # x0 = 1.5 * 2^n, every divisor = 2.
        body = declarations(n + 1, "Float32")
        out = "x0"
        for i in range(1, n + 1):
            body.append(f"(assert (fp.lt {one} x{i}))")
            out = f"(fp.div RNE {out} x{i})"
        body.append(f"(assert (fp.eq {out} {fp(0x3fc00000)}))")
        yield Session(f"reductions-{n}", "QF_FP", body)

    for width in (513, 769, 1024):
        # A wrong truncation at 512 bits would merge the two addresses.
        word = f"(_ BitVec {width})"
        array = f"(Array {word} (_ BitVec 8))"
        low, high = bv(1, width), bv((1 << (width - 1)) + 1, width)
        body = [f"(declare-const a {array})",
                f"(assert (= (select a {low}) #x01))",
                f"(assert (= (select a {high}) #x02))", "(check-sat)", "(push 1)",
                f"(assert (= (select (store a {low} #x03) {high}) #x03))",
                "(check-sat)", "(pop 1)", "(check-sat)"]
        yield Session(f"wide-address-{width}", "QF_ABV", body, "sus")

        # Store the already selected value. Extensional equality forces
        # the two function results to agree at every index.
        body = [f"(declare-const a {array})", f"(declare-const k {word})",
                f"(declare-fun f ({array}) {array})",
                "(assert (distinct (f a) (f (store a k (select a k)))))"]
        yield Session(f"memory-function-{width}", "QF_AUFBV", body, "u")


def circuit_sessions():
    # A two-stage multiplexer can route by row first or column first.
    # Every port reads the same four arrays. One optional corrupted bit
    # distinguishes a genuine equivalence from a satisfiable mismatch.
    for n in (64, 96, 128):
        sort = "(Array (_ BitVec 8) (_ BitVec 16))"
        body = [f"(declare-const {name} {sort})" for name in "ABCD"]
        mismatch = []
        for i in range(n):
            a, b, c, d = (f"(select {name} {bv(i, 8)})" for name in "ABCD")
            p, q = f"p{i}", f"q{i}"
            body.extend([f"(declare-const {p} Bool)", f"(declare-const {q} Bool)"])
            left = f"(ite {p} (ite {q} {a} {b}) (ite {q} {c} {d}))"
            right = f"(ite {q} (ite {p} {a} {c}) (ite {p} {b} {d}))"
            mismatch.append(f"(distinct {left} {right})")

        def query(terms):
            return body + [f"(assert (or {' '.join(terms)}))"]

        yield Session(f"mux-equivalence-{n}", "QF_ABV", query(mismatch), "u")
        mismatch[-1] = f"(distinct {left} (bvxor {right} {bv(32768, 16)}))"
        yield Session(f"mux-mismatch-{n}", "QF_ABV", query(mismatch))

    # Each store must have a nonzero value. The four signatures of the
    # original cells are disjoint, so one bit cannot witness them all.
    for width in (16, 33, 64):
        sort = f"(Array (_ BitVec 1) (_ BitVec {width}))"
        base = [f"(declare-const source {sort})"]
        a, b = "(select source #b0)", "(select source #b1)"
        signatures = [
            f"(bvand {x} {y})"
            for x in (a, f"(bvnot {a})")
            for y in (b, f"(bvnot {b})")
        ]
        for alias in (False, True):
            body = list(base)
            current = "source"
            for i in range(24):
                value = signatures[i % len(signatures)]
                body.extend([
                    f"(declare-const at{i} (_ BitVec 1))",
                    f"(declare-const s{i} {sort})",
                    f"(assert (= s{i} (store {current} at{i} {value})))",
                    f"(assert (distinct (select s{i} at{i}) {bv(0, width)}))",
                ])
                current = f"s{i}"
                if alias and i % 6 == 0:
                    current = f"copy{i}"
                    body.extend([f"(declare-const {current} {sort})", f"(assert (= {current} s{i}))"])
            body.extend(["(check-sat)", "(push 1)", f"(assert (= {a} {b}))",
                         "(check-sat)", "(pop 1)", "(check-sat)"])
            kind = "alias" if alias else "direct"
            yield Session(f"payload-{kind}-{width}", "QF_ABV", body, "sus")



def string_sessions():
    """Word equations, regular languages, edits, conversions and code points."""
    x = "(declare-const x String)"
    y = "(declare-const y String)"
    for n in (2, 10, 36, 100):
        a = "a" * n
        yield Session(f"string-runs-{n}", "QF_S", [
            x, y,
            f'(assert (= (str.++ x "{a}") (str.++ "{a}" x)))',
            f'(assert (= (str.++ y "b" y y) (str.++ x "b" "{a}")))',
            "(check-sat)", "(push 1)", '(assert (str.contains y "b"))',
            "(check-sat)", "(pop 1)", "(check-sat)",
        ], "sus")
    for n in (1, 4, 12, 24):
        prefix = "a" * n
        yield Session(f"string-intersection-{n}", "QF_S", [
            x,
            f'(assert (str.in_re x (re.++ (str.to_re "{prefix}") re.all)))',
            '(assert (str.in_re x (re.++ re.all (str.to_re "b"))))',
            "(check-sat)", "(push 1)",
            '(assert (str.in_re x (re.* (re.range "a" "a"))))',
            "(check-sat)", "(pop 1)", "(check-sat)",
        ], "sus")
    for n in (3, 16, 65, 256):
        word = "a" * n + "b"
        yield Session(f"string-edits-{n}", "QF_SLIA", [
            x, y, f'(assert (= x "{word}"))',
            '(assert (= y (str.replace_all x "aa" "c")))',
            f'(assert (= (str.indexof y "b" 0) {(n+1)//2}))',
            "(check-sat)", "(push 1)",
            '(assert (= (str.substr y 0 1) "b"))',
            "(check-sat)", "(pop 1)", "(check-sat)",
        ], "sus")
    for n in (0, 34, 955, 128578):
        yield Session(f"string-code-{n}", "QF_SLIA", [
            x, f"(assert (= (str.to_code x) {n}))", "(check-sat)",
            "(push 1)", "(assert (distinct (str.len x) 1))",
            "(check-sat)", "(pop 1)",
            f"(assert (= x (str.from_code {n})))", "(check-sat)",
        ], "sus")
    for n in (7, 37, 251, 1009):
        yield Session(f"string-length-{n}", "QF_SLIA", [
            x, y, f"(assert (= (str.len x) {n}))",
            '(assert (= y (str.++ x "-" x)))', "(check-sat)", "(push 1)",
            f"(assert (<= (str.len y) {2*n}))",
            "(check-sat)", "(pop 1)", "(check-sat)",
        ], "sus")


def root_sessions():
    """Isolated algebraic roots, shared cube coordinates and projections."""
    xy = ["(declare-const x Real)", "(declare-const y Real)"]
    for degree in (3, 5, 7, 10):
        power = "(* " + " ".join(["x"] * degree) + ")"
        yield Session(f"nth-root-{degree}", "QF_NRA", [
            *xy, f"(assert (= {power} 2))", "(assert (< 1 x 2))",
            "(assert (= (* x y) 1))", "(check-sat)", "(push 1)",
            "(assert (<= x 1))", "(check-sat)", "(pop 1)", "(check-sat)",
        ], "sus")
    for a in (2, 3, 5, 7):
        # The cubic has a root strictly between -1 and 0 for a + 1 > 2.
        yield Session(f"middle-root-{a}", "QF_NRA", [
            *xy, f"(assert (= (* x x x) (+ (* {a + 1} x) 1)))",
            "(assert (< (- 1) x 0))", "(assert (= y (* x x)))", "(check-sat)",
            "(check-sat-assuming ((> x 0)))", "(check-sat)",
        ], "sus")
    for a, b in ((2, 3), (3, 5), (5, 7), (7, 11)):
        yield Session(f"paired-cubes-{a}-{b}", "QF_NRA", [
            *xy, f"(assert (= (* x x x) {a}))", f"(assert (= (* y y y) {b}))",
            "(assert (< 0 x y))", "(check-sat)", "(push 1)", "(assert (>= x y))",
            "(check-sat)", "(pop 1)", "(check-sat)",
        ], "sus")
        yield Session(f"dependent-cubes-{a}-{b}", "QF_NRA", [
            *xy, "(declare-const z Real)", f"(assert (= (* z z z) (- {a * b * 8})))",
            f"(assert (= (* x x x) {a}))", f"(assert (= (* y y y) {b}))",
            "(assert (= z (* (- 2) x y)))", "(assert (< z 0))", "(check-sat)",
            "(check-sat-assuming ((>= z 0)))", "(check-sat)",
        ], "sus")


def row_sessions():
    """Compare nested stores and distinguish equality of arrays from fp.eq."""
    for width in (1, 2, 8, 32):
        index = f"(_ BitVec {width})"
        for elem in ("Bool", "(_ BitVec 8)"):
            # Only address j changes. If i and j coincide, a already has
            # the row being stored and the asserted difference is impossible.
            row = f"(Array Bool {elem})"
            kind = "bits" if elem == "Bool" else "bytes"
            yield Session(f"update-{kind}-{width}", "ALL", [
                f"(declare-const a (Array {index} {row}))",
                f"(declare-const r {row})",
                f"(declare-const i {index})",
                f"(declare-const j {index})",
                "(assert (= (select a i) r))",
                "(assert (distinct a (store a j r)))",
                "(check-sat)", "(push 1)",
                "(assert (= i j))", "(check-sat)", "(pop 1)",
                "(check-sat)",
            ], "sus")
        for eb, sb in ((5, 11), (8, 24)):
            # Opposite signs of zero compare equal under fp.eq. The cells
            # are different floating-point values under array equality.
            fp = f"(_ FloatingPoint {eb} {sb})"
            yield Session(f"zero-rows-{eb}-{sb}-{width}", "ALL", [
                f"(declare-const a (Array {index} (Array Bool {fp})))",
                f"(declare-const i {index})",
                "(define-const r (Array Bool " + fp + ") (select a i))",
                f"(define-const x {fp} (select r false))",
                f"(define-const y {fp} (_ -zero {eb} {sb}))",
                f"(assert (= x (_ +zero {eb} {sb})))",
                "(assert (fp.eq x y))",
                "(check-sat)", "(push 1)",
                "(assert (= a (store a i (store r false y))))",
                "(check-sat)", "(pop 1)", "(check-sat)",
            ], "sus")


def rounded_sessions():
    """Signed halfway cases and products on short floating-point intervals."""
    for mode in ("RNE", "RNA", "RTP", "RTN", "RTZ"):
        for sign in (-1, 1):
            # Two and three bracket the exact magnitude. Select three
            # only on a tie away from zero or a directed step away.
            away = mode in ("RNA", "RTP" if sign == 1 else "RTN")
            value = (3 if away else 2) * sign
            half = "(/ 5 2)" if sign == 1 else "(- (/ 5 2))"
            yield Session(f"halfway-{mode}-{sign}", "ALL", [
                "(declare-const x Float32)",
                f"(assert (= x ((_ to_fp 8 24) RNE {half})))",
                f"(define-const i (_ BitVec 8) ((_ fp.to_sbv 8) {mode} x))",
                "(check-sat)", "(push 1)",
                f"(assert (distinct i {bv(value % 256, 8)}))",
                "(check-sat)", "(pop 1)",
                f"(assert (= i {bv(value % 256, 8)}))", "(check-sat)",
            ], "sus")
        for eb, sb in ((5, 11), (8, 24)):
            # The next float above one has square > 1 in every mode.
            # The strict bound then forces x to this unique successor.
            bits = eb + sb
            first = (2 ** (eb - 1) - 1) << (sb - 1)
            one = f"((_ to_fp {eb} {sb}) {bv(first, bits)})"
            next_up = f"((_ to_fp {eb} {sb}) {bv(first + 1, bits)})"
            yield Session(f"successor-{mode}-{bits}", "QF_BVFP", [
                f"(declare-const x (_ FloatingPoint {eb} {sb}))",
                f"(assert (fp.leq {one} x))",
                f"(assert (fp.leq x {next_up}))",
                f"(assert (fp.lt {one} (fp.mul {mode} x x)))",
                "(check-sat)", "(push 1)",
                f"(assert (distinct x {next_up}))",
                "(check-sat)", "(pop 1)", "(check-sat)",
            ], "sus")



def layout_sessions():
    """Interior runs and repeated variables in a unary context."""
    context = [f"(declare-const {v} String)" for v in "uvwxzy"]
    context += [
        f'(assert (= (str.++ {v} "a") (str.++ "a" {v})))' for v in "uvwz"
    ]
    for n in (3, 7, 11, 17):
        first = "aaab" + "a" * n + "baaaa"
        second = "aaab" + "a" * (n - 1) + "baaaa"
        yield Session(f"word-gap-{n}", "QF_S", [
            *context, f'(assert (= (str.++ u x v) (str.++ w "{first}" z)))',
            "(push 1)", f'(assert (= (str.++ u x w) (str.++ z "{second}" z)))',
            "(check-sat)", "(pop 1)",
            f'(assert (= (str.++ u x w) (str.++ z "{first}" z)))', "(check-sat)",
        ], "us")
        # A rotation of the interior preserves the count of c characters.
        middle = "b" * n + "cc" + "bc" * 4
        rotation = middle[n:] + middle[:n]
        broken = "b" + rotation[1:]
        yield Session(f"word-rotation-{n}", "QF_S", [
            *context, f'(assert (= (str.++ u "b" x y "b" v) (str.++ w "b{middle}b" z)))',
            "(push 1)",
            f'(assert (= (str.++ v "b" y x "b" w) (str.++ z "b{broken}b" u)))',
            "(check-sat)", "(pop 1)",
            f'(assert (= (str.++ v "b" y x "b" w) (str.++ z "b{rotation}b" u)))',
            "(check-sat)",
        ], "us")


def ufdt_sessions():
    """Congruence, finite ranges, selector values, and distinct function images."""
    for size in (4, 12, 32, 96):
        members = " ".join(f"(r{i})" for i in range(size))
        inputs = " ".join(f"(k{i})" for i in range(size + 1))
        terms = " ".join(f"(color k{i})" for i in range(size))
        yield Session(f"ufdt-range-{size}", "QF_UFDT", [
            f"(declare-datatype Color ({members}))", f"(declare-datatype Key ({inputs}))",
            "(declare-fun color (Key) Color)",
            f"(assert (distinct {terms}))", "(check-sat)", "(push 1)",
            f"(assert (distinct {terms} (color k{size})))", "(check-sat)",
            "(pop 1)", f"(assert (= (color k{size}) (color k0)))", "(check-sat)",
        ], "sus")
    for size in (8, 24, 128, 512):
        terms = " ".join(f"(bucket false x{i})" for i in range(size))
        yield Session(f"ufdt-injective-{size}", "QF_UFDT", [
            "(declare-sort Index 0)", "(declare-sort Result 0)",
            *declarations(size, "Index"), "(declare-fun bucket (Bool Index) Result)",
            f"(assert (distinct {terms}))", "(check-sat)", "(push 1)",
            f"(assert (= x0 x{size-1}))", "(check-sat)", "(pop 1)",
            "(assert (= (bucket true x1) (bucket false x0)))", "(check-sat)",
        ], "sus")
    for size in (4, 16, 64, 128):
        steps = [f"(define-fun {v}{i} () T (advance {v}{i-1}))"
                 for i in range(1, size + 1) for v in ("x", "y")]
        yield Session(f"ufdt-chain-{size}", "QF_UFDT", [
            "(declare-datatype T ((a) (b) (c)))", "(declare-fun advance (T) T)",
            "(declare-const x0 T)", "(declare-const y0 T)", *steps,
            "(assert (= x0 y0))", "(push 1)",
            f"(assert (distinct x{size} y{size}))", "(check-sat)", "(pop 1)",
            "(assert (= (advance a) b))", "(assert (= (advance b) a))",
            "(assert (= x0 a))", "(check-sat)", f"(assert (distinct y{size} a))", "(check-sat)",
        ], "usu")
    for size in (2, 4, 8, 16):
        tail = "xs"
        for _ in range(size):
            tail = f"(next {tail})"
        value = "end"
        for i in range(size):
            bit = "true" if i % 2 else "false"
            value = f"(cons {bit} {value})"
        yield Session(f"ufdt-selector-{size}", "QF_UFDT", [
            "(declare-datatype Chain ((end) (cons (bit Bool) (next Chain))))",
            "(declare-const xs Chain)", "(declare-fun step (Chain Bool) Chain)",
            f"(assert (= xs {value}))", "(assert (= (step end (bit end)) end))",
            "(check-sat)", "(push 1)",
            f"(assert (distinct (step {tail} (bit {tail})) end))", "(check-sat)",
            "(pop 1)", "(assert (= (step end (not (bit end))) xs))", "(check-sat)",
        ], "sus")


def datatype_sessions():
    """Finite choices, acyclic constructor terms and total selectors."""
    for size in (8, 32, 128, 512):
        constructors = " ".join(f"(tag{i})" for i in range(size))
        names = " ".join(f"x{i}" for i in range(size))
        yield Session(f"datatype-enum-{size}", "QF_DT", [
            f"(declare-datatype Tag ({constructors}))",
            *declarations(size, "Tag"), f"(assert (distinct {names}))",
            "(check-sat)", "(push 1)", "(assert (= x0 x1))", "(check-sat)",
            "(pop 1)", "(check-sat)"
        ], "sus")
    for size in (3, 5, 6):
        constructors = " ".join(f"(c{i})" for i in range(size))
        names = " ".join(f"x{i}" for i in range(size))
        yield Session(f"datatype-capacity-{size}", "QF_DT", [
            f"(declare-datatype Tag ({constructors}))",
            *declarations(size + 1, "Tag"), "(push 1)",
            f"(assert (distinct {names} x{size}))", "(check-sat)", "(pop 1)",
            f"(assert (distinct {names}))", "(check-sat)",
        ], "us")
    chain = "(declare-datatype Chain ((end) (link (bit Bool) (rest Chain))))"
    for size in (4, 16, 64):
        edges = [f"(assert (= x{i} (link {'true' if i % 2 else 'false'} x{i+1})))"
                 for i in range(size)]
        yield Session(f"datatype-cycle-{size}", "QF_DT", [
            chain, *declarations(size + 1, "Chain"), *edges,
            "(check-sat)", "(push 1)", f"(assert (= x{size} x0))", "(check-sat)",
            "(pop 1)", f"(assert (= x{size} end))", "(check-sat)",
        ], "sus")
    for size in (4, 16, 64):
        edges = [f"(assert (= x{i} (rest x{i-1})))" for i in range(1, size)]
        yield Session(f"datatype-selector-{size}", "QF_DT", [
            chain, *declarations(size, "Chain"), *edges, "(assert (= x0 end))",
            "(assert (= (rest end) end))", "(assert (bit end))", "(check-sat)",
            "(push 1)", f"(assert (not (bit x{size-1})))", "(check-sat)",
            "(pop 1)", "(check-sat)",
        ], "sus")
    yield Session("datatype-mutual", "QF_DT", [
        "(declare-datatypes ((Tree 0) (Forest 0))"
        " (((leaf) (branch (nodes Forest))) ((nil) (join (first Tree) (more Forest)))))",
        "(declare-const t Tree)", "(declare-const f Forest)",
        "(assert (= t (branch f)))", "(push 1)",
        "(assert (= f (join t nil)))", "(check-sat)", "(pop 1)",
        "(assert (= f (join leaf nil)))", "(check-sat)",
    ], "us")
    yield Session("datatype-match", "QF_DT", [
        chain, "(declare-const x Chain)",
        "(define-fun front ((v Chain)) Bool (match v ((end false) ((link b tail) b))))",
        "(assert (front x))", "(check-sat)", "(push 1)",
        "(assert (not (bit x)))", "(check-sat)", "(pop 1)", "(check-sat)",
    ], "sus")
    yield Session("datatype-shared", "QF_DT", [
        "(declare-datatype Tree ((leaf (flag Bool)) (node (left Tree) (right Tree))))",
        "(declare-const t Tree)", "(declare-const b Bool)",
        "(assert (= t (let ((x (leaf b))) (node x x))))", "(check-sat)",
        "(push 1)", "(assert (distinct (left t) (right t)))", "(check-sat)",
        "(pop 1)", "(assert ((_ is node) t))", "(check-sat)"
    ], "sus")



def extension_sessions():
    """Exact algebraic witnesses, expanded products and rational faces."""
    xy = ["(declare-const x Real)", "(declare-const y Real)"]
    for a, b in ((2, 3), (2, 5), (3, 7), (5, 11)):
        for mode, rhs in (("independent", str(b)), ("nested", f"(+ {b} x)")):
            yield Session(f"{mode}-roots-{a}-{b}", "QF_NRA", [
                *xy, f"(assert (= (* x x) {a}))", "(assert (> x 0))",
                f"(assert (= (* y y) {rhs}))", "(assert (> y 0))",
                "(check-sat)", "(push 1)", "(assert (< y 0))", "(check-sat)",
                "(pop 1)", "(check-sat-assuming ((> y 1)))",
            ], "sus")
        # These inequalities bound the expanded product (x-a)*(y-b).
        yield Session(f"affine-product-{a}-{b}", "QF_NRA", [
            *xy, f"(assert (>= x {a}))", f"(assert (> y {b}))",
            f"(assert (<= (+ (* x y) {a * b}) (+ (* {b} x) (* {a} y))))",
            "(check-sat)", f"(check-sat-assuming ((> x {a})))", "(check-sat)",
        ], "sus")
        yield Session(f"sloping-boundary-{a}-{b}", "QF_NRA", [
            *xy, "(declare-const z Real)",
            f"(assert (> (- x y) {a}))", f"(assert (<= (* {b} y) {a}))",
            "(assert (> (+ z 3) 0))",
            f"(assert (<= (* (- (- x y) {a}) (- {a} (* {b} y)) (+ z 3)) 0))",
            "(check-sat)", f"(check-sat-assuming ((< (* {b} y) {a})))", "(check-sat)",
        ], "sus")
    for a in (1, 2, 3, 5):
        # A nonnegative multiple of a square cannot be strictly negative.
        yield Session(f"signed-square-{a}", "QF_NRA", [
            *xy, "(declare-const z Real)", "(assert (<= z 0))",
            f"(assert (>= (+ (* x x z) (* {a*a} y y z)) (* {2*a} x y z)))",
            "(check-sat)", "(push 1)",
            f"(assert (> (+ (* x x z) (* {a*a} y y z)) (* {2*a} x y z)))",
            "(check-sat)", "(pop 1)", "(check-sat-assuming ((= z 0)))",
        ], "sus")



def quadratic_sessions():
    """Exercise exact root isolation, correlated roots and boundary proofs."""
    xy = ["(declare-const x Real)", "(declare-const y Real)"]
    for k in (2, 3, 5, 11):
        yield Session(f"quadratic-signs-{k}", "QF_NRA", [
            xy[0], f"(assert (= (* x x) {k}))",
            "(check-sat-assuming ((> x 0)))",
            "(push 1)", "(assert (< x 0))", "(check-sat)",
            "(check-sat-assuming ((> x 0)))", "(pop 1)", "(check-sat)",
        ], "ssus")
        yield Session(f"quadratic-related-{k}", "QF_NRA", [
            *xy, f"(assert (= (* x x) {k}))", "(assert (> x 0))",
            "(assert (= y (+ x 1)))", "(check-sat)",
            f"(check-sat-assuming ((distinct (* y (- y 2)) {k - 1})))",
            "(check-sat-assuming ((> y 2)))",
        ], "sus")
    yield Session("quadratic-antipodes", "QF_NRA", [
        *xy, "(assert (= (* x x) 2))", "(assert (= (* y y) 8))",
        "(check-sat-assuming ((> x 0) (< y 0)))",
        "(check-sat-assuming ((> x 0) (< y 0) (> (+ (* 2 x) y) 0)))",
        "(check-sat-assuming ((= y (* 2 x))))",
    ], "sus")
    yield Session("quadratic-shift", "QF_NRA", [
        *xy, "(assert (= (* (- x 3) (- x 3)) 3))",
        "(assert (= (* y (- x 3)) 1))",
        "(check-sat-assuming ((< x 3)))",
        "(check-sat-assuming ((> x 3)))",
        "(check-sat-assuming ((> x 3) (< y 0)))",
    ], "ssu")
    yield Session("quadratic-interval", "QF_NRA", [
        xy[0], "(assert (= (* x x) 2))", "(assert (> x 0))",
        "(check-sat-assuming ((< 1.41421356 x 1.41421357)))",
        "(check-sat-assuming ((>= x 1.41421357)))",
        "(check-sat-assuming ((<= x 1.41421356)))",
    ], "suu")
    yield Session("quadratic-product", "QF_NRA", [
        *xy, "(assert (= (+ (* x x) (* y y)) 1))", "(assert (= x y))",
        "(check-sat-assuming ((< x 0)))", "(check-sat-assuming ((> x 0)))",
        "(check-sat-assuming ((distinct (* 2 x y) 1)))",
    ], "ssu")
    for k in (1, 2, 3, 5):
        yield Session(f"quadratic-cone-{k}", "QF_NRA", [
            *xy, "(declare-const z Real)",
            "(assert (<= (- z) x z))", "(assert (<= (- z) y z))",
            f"(define-fun q () Real (- (* {k + 2} z z) (* x x) (* y y)))",
            "(check-sat-assuming ((> z 0) (= q 0)))",
            "(check-sat-assuming ((= q 0)))",
            f"(check-sat-assuming ((> z 0) (= q (* {k} z z))))",
            f"(check-sat-assuming ((> z 0) (= y 0) (= q (* {k} z z))))",
        ], "ussu")


def real_product_sessions():
    """Solve exact real product, quotient, inequality and congruence problems."""
    xy = ["(declare-const x Real)", "(declare-const y Real)"]
    yield Session("real-hyperbola", "QF_NRA", [
        *xy, "(assert (= (* x y) (/ 5 7)))", "(check-sat)",
        "(push 1)", "(assert (= y 0))", "(check-sat)", "(pop 1)",
        "(check-sat-assuming ((= x (- 5))))",
    ], "sus")
    yield Session("real-algebraic-sign", "QF_NRA", [
        *xy, "(assert (= (* x x) 2))", "(assert (= y (* x x x)))",
        "(assert (distinct y (* 2 x)))",
    ], "u")
    yield Session("real-tangent", "QF_NRA", [
        *xy, "(assert (< (+ (* x x) (* y y) 2) (* 2 (+ x y))))",
    ], "u")
    yield Session("real-radius", "QF_NRA", [
        *xy, "(assert (<= (+ (* x x) (* y y)) 2))",
        "(check-sat-assuming ((= x 1) (= y 1)))",
        "(check-sat-assuming ((> (* x y) 1)))",
        "(check-sat-assuming ((< (* x y) (- 1))))",
        "(check-sat-assuming ((= x (- 1)) (= y 1)))",
    ], "suus")
    yield Session("real-signed-product", "QF_NRA", [
        *xy, "(assert (< x (- 2)))", "(assert (> y 3))",
        "(check-sat-assuming ((= x (- 3)) (= y 4)))",
        "(check-sat-assuming ((>= (* x y) (- 6))))",
    ], "su")
    yield Session("real-project", "QF_NRA", [
        *xy, "(declare-const z Real)", "(assert (= z (* x x)))",
        "(assert (= y (* x z)))", "(assert (= z 3))", "(assert (< y (* 3 x)))",
    ], "u")
    yield Session("real-quartic", "QF_NRA", [
        "(declare-const x Real)", "(define-fun y () Real (* x x))",
        "(assert (< (+ (* y y) (* 6 y) 9) 0))",
    ], "u")
    yield Session("real-zero-quotient", "QF_NRA", [
        *xy, "(assert (= y 0))", "(assert (= (/ (+ x 1) y) 7))", "(check-sat)",
        "(push 1)", "(assert (= x 4))", "(assert (distinct (/ 5 y) 7))",
        "(check-sat)", "(pop 1)", "(check-sat)",
    ], "sus")
    yield Session("real-cancellation", "QF_NRA", [
        *xy, "(assert (= (* 5 y) (* 3 x)))", "(assert (distinct x 0))",
        "(assert (distinct (/ y x) (/ 3 5)))",
    ], "u")
    yield Session("real-guarded-bounds", "QF_NRA", [
        *xy, "(declare-const b Bool)", "(assert (or b (>= (* x x) 4)))",
        "(assert (or b (< (* x x) 4)))",
        "(check-sat-assuming (b))", "(check-sat-assuming ((not b)))", "(check-sat)",
    ], "sus")
    yield Session("real-functions", "QF_UFNRA", [
        *xy, "(declare-fun f (Real) Real)", "(assert (= x (/ 3 7)))",
        "(assert (= y (* x x)))", "(assert (= (f y) 2))",
        "(check-sat)", "(check-sat-assuming ((distinct (f (/ 9 49)) 2)))",
        "(check-sat-assuming ((= (* (f y) x) (/ 6 7))))",
    ], "sus")
    for n in (4, 12, 24):
        body = declarations(n, "Real")
        for i in range(n):
            key = f"x{i}"
            body.extend([f"(assert (= (* {key} {key}) 0.25))",
                         f"(assert (> {key} 0))"])
        body.extend(["(check-sat)", f"(check-sat-assuming ((distinct x0 x{n-1})))",
                     "(check-sat-assuming ((= x0 0.5)))"])
        yield Session(f"real-squares-{n}", "QF_NRA", body, "sus")


def division_sessions():
    pair = ["(declare-const x Int)", "(declare-const d Int)"]
    terms = ["(define-fun q () Int (div x d))", "(define-fun r () Int (mod x d))"]
    yield Session("quotient-signs", "QF_NIA", [
        *pair, *terms, "(assert (= x (- 17)))",
        "(check-sat-assuming ((= d 5) (= q (- 4)) (= r 3)))",
        "(check-sat-assuming ((= d (- 5)) (= q (- 4))))",
        "(check-sat-assuming ((= d (- 5)) (= q 4) (= r 3)))",
        "(check-sat-assuming ((= d 5) (= r (- 2))))",
    ], "susu")
    yield Session("quotient-zero", "QF_NIA", [
        *pair, *terms, "(assert (= d 0))", "(assert (= q 3))", "(assert (= r 4))",
        "(check-sat)", "(push 1)", "(assert (= x 5))",
        "(check-sat-assuming ((distinct (div 5 d) 3)))",
        "(check-sat-assuming ((distinct (mod 5 0) 4)))", "(pop 1)",
        "(check-sat-assuming ((distinct (div 5 d) 3)))",
    ], "suus")
    yield Session("quotient-order", "QF_NIA", [
        *pair, *terms, "(declare-const y Int)", "(assert (< x y))",
        "(check-sat-assuming ((> d 0) (> q (div y d))))",
        "(check-sat-assuming ((< d 0) (< q (div y d))))",
        "(check-sat-assuming ((> d 1) (= q (div y d))))",
    ], "uus")
    yield Session("quotient-alternate", "QF_NIA", [
        *pair, *terms, "(assert (and (>= x 0) (<= x 120)))",
        "(assert (and (>= d 3) (<= d 7)))", "(assert (= r 5))",
        *["(check-sat-assuming ((= q 19)))", "(check-sat-assuming ((= q 20)))"] * 16,
    ], "su" * 16)
    yield Session("remainder-range", "QF_NIA", [
        *pair, *terms, "(assert (and (>= d (- 5)) (<= d 7)))",
        "(assert (and (>= x (- 20)) (<= x 20)))",
        "(check-sat-assuming ((distinct d 0) (>= r (abs d))))",
        "(check-sat-assuming ((= d 0) (= r (- 2))))",
        "(check-sat-assuming ((< d 0) (= r 5)))",
    ], "usu")
    yield Session("remainder-shift", "QF_NIA", [
        *pair, *terms, "(declare-const t Int)", "(assert (> d 0))",
        "(assert (= t (+ x (* 7 d))))",
        "(check-sat-assuming ((= x 12) (= d 5)))",
        "(check-sat-assuming ((distinct (mod (+ x (* 7 d)) d) r)))",
        "(check-sat-assuming ((= t 0)))",
    ], "sus")
    function = ["(declare-fun f (Int) Int)", "(declare-const y Int)"]
    yield Session("functions-product", "QF_UFNIA", [
        *pair, *function, "(assert (= x 7))", "(assert (= y 9))",
        "(assert (= (f (* x y)) 11))", "(check-sat)",
        "(check-sat-assuming ((= (f 63) 12)))",
        "(check-sat-assuming ((distinct (f (* y x)) 11)))",
        "(check-sat-assuming ((= (f 64) 12)))",
    ], "suus")
    yield Session("functions-factors", "QF_UFNIA", [
        *pair, *function, "(assert (= (* (f x) (f y)) 36))",
        "(assert (= x y))", "(check-sat)",
        "(check-sat-assuming ((= (f x) 4)))",
        "(check-sat-assuming ((= (f y) (- 6))))",
    ], "sus")
    yield Session("functions-quotient", "QF_UFNIA", [
        *pair, *function, *terms, "(assert (= x (- 17)))",
        "(assert (= d (f y)))", "(assert (= (f 0) 3))",
        "(check-sat-assuming ((= y 0) (= r 1)))",
        "(check-sat-assuming ((= y 0) (= q 6)))",
        "(check-sat-assuming ((= y 1) (= q 6)))",
    ], "sus")


def child_seconds():
    import resource

    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def trial(cmd, expected, timeout, cpu=False):
    options = {}
    if cpu:
        import resource
        import signal

        def limit_child():
            signal.setitimer(signal.ITIMER_PROF, timeout)
            # Backstop if the executable resets the timer on startup.
            seconds = int(timeout) + 2
            _, hard = resource.getrlimit(resource.RLIMIT_CPU)
            if hard != resource.RLIM_INFINITY:
                seconds = min(seconds, hard)
            resource.setrlimit(resource.RLIMIT_CPU, (seconds, hard))

        options["preexec_fn"] = limit_child
    before = child_seconds() if cpu else None
    start = time.perf_counter_ns()
    try:
        # Keep a wall-clock safety limit even when time is measured in CPU seconds.
        wall_limit = max(120, timeout * 4) if cpu else timeout
        proc = subprocess.run(cmd, text=True, capture_output=True, timeout=wall_limit, **options)
    except subprocess.TimeoutExpired:
        return {"result": "wall-limit" if cpu else "timeout"}
    wall_ms = (time.perf_counter_ns() - start) / 1e6
    ms = (child_seconds() - before) * 1000 if cpu else wall_ms
    if cpu and proc.returncode in (-signal.SIGPROF, -signal.SIGXCPU):
        return {"result": "timeout"}
    lines = proc.stdout.strip().splitlines()
    if proc.returncode or any(line.startswith("(error") for line in lines):
        return {"result": "error", "detail": (proc.stderr or proc.stdout)[:200]}
    if "unknown" in lines:
        return {"result": "unknown"}
    if lines != expected:
        return {"result": "mismatch", "detail": lines[:10]}
    return {"result": "ok", "ms": ms, "wall_ms": wall_ms}


def measure(case, path, commands, repeats, timeout, cpu=False):
    path.write_text(case.text(), encoding="utf-8")
    runs = {key: [] for key in commands}
    order = list(commands)
    for _ in range(repeats):
        for key in order:
            previous = runs[key]
            if not previous or previous[-1]["result"] == "ok":
                previous.append(trial([*commands[key], path], case.expected(), timeout, cpu))
        order.reverse()
    for key, values in runs.items():
        result = values[-1]["result"]
        ms = median(v["ms"] for v in values) if result == "ok" else None
        yield dict(case=case.name, logic=case.logic, checks=len(case.answers),
                   solver=key, clock="cpu" if cpu else "wall", result=result,
                   median_ms=ms, trials=values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", required=True)
    parser.add_argument("--baseline")
    parser.add_argument("--z3", help="Optional reference executable")
    parser.add_argument("--repeat", type=int, default=5)
    parser.add_argument("--timeout", type=float, default=5)
    parser.add_argument("--suite", choices=["default", "arithmetic", "functions", "arrays", "mixed", "capacity", "nonlinear", "division", "scheduling", "discrete", "closure", "memory", "real-products", "numeric", "quadratic", "datatypes", "strings", "circuits", "extensions", "ufdt", "roots", "layouts", "rows", "rounded", "all"], default="default")
    parser.add_argument("--cpu", action="store_true", help="Use child process CPU seconds on Linux")
    parser.add_argument("--jsonl", type=Path)
    args = parser.parse_args()
    if args.repeat < 1 or args.timeout <= 0:
        parser.error("repeat and timeout must be positive")
    if args.cpu and not sys.platform.startswith("linux"):
        parser.error("--cpu requires Linux")
    cases = []
    if args.suite in ("default", "all"):
        cases.extend(sessions())
    if args.suite in ("arithmetic", "all"):
        cases.extend(arithmetic_sessions())
    if args.suite in ("functions", "all"):
        cases.extend(function_sessions())
    if args.suite in ("arrays", "all"):
        cases.extend(array_sessions())
    if args.suite in ("mixed", "all"):
        cases.extend(mixed_sessions())
    if args.suite in ("capacity", "all"):
        cases.extend(capacity_sessions())
    if args.suite in ("nonlinear", "all"):
        cases.extend(nonlinear_sessions())
    if args.suite in ("division", "all"):
        cases.extend(division_sessions())
    if args.suite in ("scheduling", "all"):
        cases.extend(scheduling_sessions())
    if args.suite in ("discrete", "all"):
        cases.extend(discrete_sessions())
    if args.suite in ("closure", "all"):
        cases.extend(closure_sessions())
    if args.suite in ("memory", "all"):
        cases.extend(memory_sessions())
    if args.suite in ("real-products", "all"):
        cases.extend(real_product_sessions())
    if args.suite in ("numeric", "all"):
        cases.extend(numeric_sessions())
    if args.suite in ("quadratic", "all"):
        cases.extend(quadratic_sessions())
    if args.suite in ("datatypes", "all"):
        cases.extend(datatype_sessions())
    if args.suite in ("strings", "all"):
        cases.extend(string_sessions())
    if args.suite in ("circuits", "all"):
        cases.extend(circuit_sessions())
    if args.suite in ("extensions", "all"):
        cases.extend(extension_sessions())
    if args.suite in ("ufdt", "all"):
        cases.extend(ufdt_sessions())
    if args.suite in ("roots", "all"):
        cases.extend(root_sessions())
    if args.suite in ("layouts", "all"):
        cases.extend(layout_sessions())
    if args.suite in ("rows", "all"):
        cases.extend(row_sessions())
    if args.suite in ("rounded", "all"):
        cases.extend(rounded_sessions())
    commands = {"candidate": [args.candidate, "solve"]}
    if args.baseline:
        commands["baseline"] = [args.baseline, "solve"]
    if args.z3:
        commands["z3"] = [args.z3]
    failed = False
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        for case in cases:
            path = Path(tmp, case.name + ".smt2")
            for row in measure(case, path, commands, args.repeat, args.timeout, args.cpu):
                rows.append(row)
                result = row["result"]
                failed |= result == "mismatch" or row["solver"] == "candidate" and result != "ok"
                ms = row["median_ms"]
                text = result if ms is None else f"{ms:.2f} ms"
                print(f"{case.name:18} {row['solver']:10} {text:>15}", flush=True)
    if args.jsonl:
        args.jsonl.write_text("".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8")
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
