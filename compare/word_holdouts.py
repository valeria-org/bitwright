#!/usr/bin/env python3
"""Regenerate the archived 475 QF_BV questions and their mathematical labels."""

import argparse
from hashlib import sha256
import json
from math import prod
from pathlib import Path
from random import Random

# Derived from the original holdout catalog in the frozen strict replay order.
# Hash the LF-terminated hex digests of the manifest and each ordered SMT file.
DIGEST = "9651343de4d82dbea37db3fd8427afa67c8ccdb1e1479e1589617395232397e6"
# Includes every original SAT witness and the input hash for each label.
LABELS = "64e20dc4e123d6f1aa4d6cb1f5816ac5dfd277c0c454597c33455ae6317bf5cc"


class Query:
    def __init__(self, width):
        self.w = width
        self.names = {}
        self.defs = {}
        self.lines = []
        self.goals = []

    def var(self, name, w=None):
        w = w or self.w
        if name in self.names:
            assert self.names[name] == w
        else:
            self.lines.append(f"(declare-const {name} (_ BitVec {w}))")
            self.names[name] = w
        return name

    def lit(self, a, w=None):
        if isinstance(a, str):
            return a
        w = w or self.w
        return f"(_ bv{a % (1 << w)} {w})"

    def define(self, value, w=None):
        w = w or self.w
        key = (w, value)
        if key not in self.defs:
            ref = f"n{len(self.defs)}"
            self.lines.append(f"(define-fun {ref} () (_ BitVec {w}) {value})")
            self.defs[key] = ref
        return self.defs[key]

    def word(self, op, *args, w=None):
        return self.define(f"({op} {' '.join(self.lit(x,w) for x in args)})", w)

    def add(self, *args, w=None):
        acc, *rest = args
        for a in rest:
            acc = self.word("bvadd", acc, a, w=w)
        return acc

    def sub(self, a, b):
        return self.word("bvsub", a, b)

    def mul(self, *args):
        acc, *rest = args
        for a in rest:
            acc = self.word("bvmul", acc, a)
        return acc

    def shl(self, a, k):
        return self.word("bvshl", a, k)

    def neg(self, a):
        return self.word("bvneg", a)

    def low(self, a, width, lo=0):
        assert 0 < width <= self.w - lo
        if width == self.w:
            return a
        return self.define(f"((_ extract {lo+width-1} {lo}) {a})", width)

    def cmp(self, a, b=0, op="=", w=None):
        if op == "!=":
            return f"(not {self.cmp(a,b,'=',w)})"
        return f"({op} {self.lit(a,w)} {self.lit(b,w)})"

    def bit(self, pred):
        return self.define(f"(ite {pred} #b1 #b0)", 1)

    def ctz(self, a, rank=None, error=0, wrong_bit=None):
        rank = rank or self.w
        tail = self.lit(self.w + error, rank)
        for i in reversed(range(self.w)):
            bit = self.low(a, 1, (i + 1) % self.w if i == wrong_bit else i)
            tail = self.define(f"(ite (= {bit} #b1) {self.lit(i,rank)} {tail})", rank)
        return tail

    def miter(self, left, right, flipped=False):
        a, b = (right, left) if flipped else (left, right)
        self.goals.append(self.cmp(a, b, "!=", 1))

    def export(self, group, shape, model=None):
        name = f"ind-{group}-{shape}-{self.w}"
        assert self.goals
        text = "\n".join(
            [
                "(set-logic QF_BV)",
                *self.lines,
                *(f"(assert {pred})" for pred in self.goals),
                "(check-sat)",
                "",
            ]
        )
        assert model is None or set(model) <= set(self.names)
        complete = (
            None
            if model is None
            else {key: model.get(key, 0) % (1 << w) for key, w in self.names.items()}
        )
        return name, group, self.w, shape, complete, text.encode("ascii")


def expanded(q, coeff):
    """Emit the six-term polynomial as two affine multipliers and an offset."""
    a, b, c, d, e, f = coeff
    x, y = q.var("x"), q.var("y")
    return q.add(q.mul(q.add(q.mul(a, x), q.mul(b, y), d), x), q.mul(y, q.add(e, q.mul(c, y))), f)


def coefficients(A, B, scale=1, offset=0):
    """Exact coefficients of scale*(A*B-offset), A and B affine in x,y."""
    a, b, c = A
    d, e, f = B
    return tuple(
        scale * i
        for i in (a * d, a * e + b * d, b * e, a * f + c * d, b * f + c * e, c * f - offset)
    )


def form(q, row):
    a, b, c = row
    x, y = q.var("x"), q.var("y")
    return q.add(q.mul(a, x), q.mul(y, b), c)


def solve_axes(w, A, B, first, second):
    # Choose the unique x,y with A=first and B=second. Determinant must be odd.
    a, b, c = A
    d, e, f = B
    inv = pow(a * e - b * d, -1, 1 << w)
    return dict(
        x=(e * (first - c) - b * (second - f)) * inv, y=(a * (second - f) - d * (first - c)) * inv
    )


def count_case(w, mode, g=0, top=False):
    q = Query(w)
    # The two affine coordinates have odd determinant 39.
    A, B = (3, -2, 7), (6, 9, -11)
    m = w - g
    assert m >= 3
    target = (1 << (m - 1)) if top else 0
    lhs = expanded(q, coefficients(A, B, -5 << g, target))
    left = q.bit(q.cmp(lhs, 0, "!=" if mode == "demorgan" else "="))
    rank = w.bit_length() if mode == "wrap" else w
    left_word, right_word = form(q, A), form(q, B)
    first = q.ctz(
        left_word,
        rank,
        error=-1 if mode == "sentinel" else 0,
        wrong_bit=1 if mode == "index" else None,
    )
    second = q.ctz(right_word, rank)
    total = q.add(second, first, w=rank)
    threshold = m - int(top) - int(mode == "threshold")
    pred = q.cmp(total, threshold, w=rank) if top else q.cmp(threshold, total, "bvule", rank)
    if mode == "demorgan":
        pred = f"(not {pred})"
    right = q.bit(pred)
    q.miter(left, right, flipped=(g % 2 == 1))
    point = None
    if mode == "threshold":
        point = solve_axes(w, A, B, 1 << (m - 1 - int(top)), 1)
    if mode == "wrap":
        assert 2 * w >= 1 << rank and 2 * w % (1 << rank) < m
        point = solve_axes(w, A, B, 0, 0)
    if mode == "sentinel":
        point = solve_axes(w, A, B, 0, 1)
    if mode == "index":
        # Missing bit one changes ctz(2) from 1 to W, enough to flip the test.
        point = solve_axes(w, A, B, 2, 1)
    shape = ("top-" if top else "zero-") + mode + (f"-scaled{g}" if g else "")
    return q.export("counts", shape, point)


def prefix_case(w, shape, g=0):
    q = Query(w)
    m = w - g
    k = (m - 1) // 4
    p = m - k
    L = (1, -3, -5)
    R = (1, -3 - (2 << k), -5 - (1 << k))
    model = None
    lone = shape in ("coincident", "derivative")
    if lone:
        p = (m + 1) // 2
        e = p - int(shape == "derivative")
        R = (1, -3 - (1 << p), -5 - (1 << e))
        if shape == "derivative":
            model = dict(x=5 + (1 << e))
    if shape == "variable-gap":
        assert m > 2 * k + 2
        R = (1, -3 - (1 << k), -5 - (1 << k))
        model = dict(y=1, x=8 + (1 << (p - 1)))
    if shape == "truncate":
        p -= 1
        model = dict(x=5 + (1 << p))
    lhs = expanded(q, coefficients(L, R, 11 << g))
    a = q.low(q.mul(-7, form(q, L)), p)
    left = q.bit(q.cmp(0, lhs, w=w))
    right = q.bit(q.cmp(0, a, w=p))
    if not lone:
        b = q.low(q.mul(13, form(q, R)), p)
        right = q.word("bvor", q.bit(q.cmp(b, 0, w=p)), right, w=1)
    q.miter(left, right, flipped=(g > 0))
    return q.export("prefix", shape + (f"-scaled{g}" if g else ""), model)


def shell_case(w, mode):
    q = Query(w)
    g = 2 if w > 8 else 1
    m = w - g
    s = max(0, (m - 3) // 2)
    if mode in ("mask", "hole", "high"):
        g, m, s = 0, w - 2, 0
    h = 1 << (2 * s + 1)
    u, v = 11, -17
    # Q(X,Y)=3X²−5XY+7Y² is odd on each nonzero parity vector.
    a, b, c = 3, -5, 7
    model = None
    if mode == "represented":
        h = a << (2 * s)
        model = dict(x=(1 << s) - u, y=-v)
    if mode == "lost":
        h = 1 << m
        model = dict(x=-u, y=-v)
    if mode == "isotropic":
        # Q(1,1)=2 is represented if the mixed coefficient loses parity.
        b = -8
        h = 2
        model = dict(x=1 - u, y=1 - v)
    if mode in ("square", "square-noise"):
        # Q(X,Y)=3(X+5Y)^2, plus a missed linear residual if requested.
        b, c = 30, 75
    if mode == "square-noise":
        h = 2
        model = dict(x=-5 - u, y=1 - v)
    coeff = [a, b, c, 2 * a * u + b * v, 2 * c * v + b * u, a * u * u + b * u * v + c * v * v - h]
    if mode == "square-noise":
        coeff[4] += 2
        coeff[5] += 2 * v
    lhs = expanded(q, tuple(t << g for t in coeff))
    if mode in ("mask", "hole"):
        mask = (1 << m) - 1
        if mode == "hole":
            # Q(1,0)−2 = 1, invisible after clearing the low bit.
            mask -= 1
            model = dict(x=1 - u, y=-v)
        lhs = q.word("bvand", lhs, mask)
    if mode == "high":
        lhs = q.low(lhs, m, 2)
        model = dict(x=1 - u, y=-v)
    width = m if mode == "high" else w
    flag = q.bit(q.cmp(lhs, 0, "!=" if mode == "negated" else "=", width))
    q.goals.append(q.cmp(flag, int(mode != "negated"), w=1))
    return q.export("shell", mode, model)


def equivalence(q, a, b, spelling):
    # a and b are Boolean predicate syntax. The exported miter asks for
    # disagreement between their 1-bit indicators.
    ia, ib = q.bit(a), q.bit(b)
    if spelling == "xor":
        t = q.word("bvxor", ib, ia, w=1)
        q.goals.append(q.cmp(t, 1, w=1))
    elif spelling == "negated":
        ne = q.bit(f"(not {b})")
        q.goals.append(q.cmp(ne, ia, w=1))
    else:
        q.miter(ia, ib, flipped=True)


def implication(q, a, b, conj=False):
    if conj:
        flag = q.word("bvand", q.bit(f"(not {b})"), q.bit(a), w=1)
    else:
        flag = q.word("bvor", q.bit(b), q.bit(f"(not {a})"), w=1)
    q.goals.append(q.cmp(flag, int(conj), w=1))


def wide_case(w, mode):
    q = Query(w)
    x, y, z = [q.var(n) for n in ("x", "y", "z")]
    eq = mode in ("same", "same-late", "same-early", "opposite")
    s = 0 if eq else max(1, w // 7)
    m = w - s
    d = 1 if mode in ("same-late", "same-early") else 2 * m // 3
    h = m - d
    early = mode.endswith("early")
    model = None
    if mode.startswith("huge-"):
        assert w > 64
        u = q.word("bvxor", x, y)
        v = q.var("v")
        a = q.mul(17, u)
        cut = q.word("bvand", u, z)
        lhs = q.cmp(a, v)
        rhs = q.cmp(
            q.add(a, q.shl(cut, (1 << 64) + 1)), v if mode == "huge-ok" else q.add(v, q.shl(cut, 1))
        )
        if mode != "huge-ok":
            model = dict(x=1, z=1, v=17)
        implication(q, lhs, rhs)
    elif mode.startswith("mix-"):
        t = q.mul(17, q.word("bvxor", x, y))
        wide = q.cmp(t, z)
        narrow = q.cmp(q.low(t, w - 1), q.low(z, w - 1), w=w - 1)
        if mode == "mix-reverse":
            model = dict(x=1 << (w - 1))
            implication(q, narrow, wide)
        else:
            implication(q, wide, narrow)
    elif mode.startswith("vacuous-"):
        k = int(mode == "vacuous-true")
        u = q.add(q.mul(2, q.word("bvxor", x, y)), k)
        implication(q, q.cmp(q.shl(u, 1)), q.cmp(q.mul(17, x), z))
        if not k:
            model = dict(x=1, y=1)
    else:
        r = q.var("r")
        if mode.startswith("mask"):
            u = q.word("bvand", q.word("bvxor", x, y), (1 << d) | int("a5" * ((w + 7) // 8), 16))
        elif mode.startswith("variable"):
            u = q.word("bvlshr", q.word("bvxor", x, y), q.var("t"))
        else:
            u = q.word("bvxor", x, q.word("bvor", q.var("t"), y))
        # Neither side of the premise contains an explicit subtraction.
        base = q.shl(q.add(z, 6), d)
        a = q.cmp(q.mul(17, u), base)
        delta = q.shl(q.word("bvand", r, u), h - int(early))
        lhs = q.add(q.mul(-85, u), delta)
        rhs = q.mul(-5, base)
        if s:
            lhs = q.shl(lhs, s)
            rhs = q.shl(rhs, s)
        b = q.cmp(rhs, lhs)
        if mode == "reverse":
            model = dict(x=1 << m, z=-6)
            implication(q, b, a)
        elif eq:
            equivalence(q, a, b, "negated" if mode == "opposite" else "eq")
        else:
            implication(q, a, b, conj=mode.startswith("conj"))
        if early:
            model = dict(x=1 << d, z=11, r=-1)
    return q.export("wide", mode, model)


def witness_case(w, mode):
    q = Query(w)
    x, y = [q.var(n) for n in ("x", "y")]
    H = 1 << (w - 5)
    u = q.word("bvxor", x, y)
    bad = None
    if mode.startswith("dense"):
        z, t = q.var("z"), q.var("t")
        v = q.word("bvor", q.word("bvand", y, z), q.word("bvand", z, t))
        root = Random(353 + w).getrandbits(w) | 3
        f = q.add(q.mul(23, u), q.mul(-6, v), q.mul(19, q.word("bvand", y, t)))
        g = q.add(q.mul(37, u), q.mul(12, v), q.mul(11, q.word("bvxor", z, t)))
        a = q.cmp(23 * root, f)
        b = q.cmp(g, 37 * root + (1 << (w - 2)))
        bad = dict(x=root)
    else:
        a = q.cmp(q.mul(5, u), 5 * H)
        if mode == "off-axis":
            extra = q.word("bvand", u, q.var("z"))
            bad = dict(x=H, z=H)
        else:
            mask = 2 * H - 1 if mode in ("alien", "scope") else H - 1
            extra = q.word("bvand", u, mask)
            if mode == "alien":
                bad = dict(x=H)
        g = q.add(q.mul(9, u), q.mul(6, extra))
        if mode == "retry":
            g = q.add(g, y)
            bad = dict(y=H)
        b = q.cmp(g, 9 * H)
        if mode == "scope":
            q.goals.append(q.cmp(x, y))
    spelling = "xor" if mode == "dense-xor" else "negated" if mode == "dense-not" else "eq"
    equivalence(q, a, b, spelling)
    return q.export("witness", mode, bad)


def chain_case(w, n, mode):
    q = Query(w)
    # a_i * v_i = sign_i * b_i * v_(i+1). The factors are arbitrary words.
    v = [q.var("v" + str(i)) for i in range(n + 1)]
    a = [q.var("a0" if i == 1 and mode.startswith("repeat") else "a" + str(i)) for i in range(n)]
    b = [a[0] if i == 0 and mode == "cancel" else q.var("b" + str(i)) for i in range(n)]
    pattern = (0, 1, 1, 0, 1, 1, 1)
    signs = [(-1 if pattern[i % len(pattern)] else 1) for i in range(n)]
    if mode == "unsigned":
        signs = [1] * n
    eqs = []
    for i in range(n):
        lhs = q.mul(a[i], v[i])
        rhs = q.mul(v[i + 1], b[i])
        if signs[i] == -1:
            if i % 3 == 0:
                lhs = q.sub(0, lhs)
            elif i % 3 == 1:
                rhs = q.mul(q.neg(v[i + 1]), b[i])
            else:
                rhs = q.neg(rhs)
        if i % 2 == 1:
            lhs, rhs = rhs, lhs
        if mode == "mixed" and i == 0:
            eqs.append(q.cmp(q.low(lhs, w - 1), q.low(rhs, w - 1), w=w - 1))
        elif not (mode == "omit" and i == n // 2):
            eqs.append(q.cmp(lhs, rhs))

    # Reverse and permute the two products independently.
    def tree(xs):
        if len(xs) == 1:
            return xs[0]
        if mode == "comb":
            return q.mul(*xs)
        k = len(xs) // 2
        return q.mul(tree(xs[k:]), tree(xs[:k]))

    rng = Random(n * 191 + w)
    left = [v[0], *(a[1:] if mode in ("cancel", "repeat-loss") else a)]
    right = [v[-1], *(b[1:] if mode == "cancel" else b)]
    rng.shuffle(left)
    rng.shuffle(right)
    lhs, rhs = tree(left), tree(right)
    if (signs.count(-1) % 2 == 1) != (mode == "sign"):
        rhs = q.neg(rhs)
    relation = {"slt": "bvslt", "ult": "bvult"}.get(mode, "!=")
    eqs.append(q.cmp(lhs, rhs, relation))
    rng.shuffle(eqs)
    q.goals = eqs
    model = None
    if mode in ("cancel", "repeat-loss", "sign", "omit", "mixed"):
        model = {k: 1 for k in set(a + b)}
        seed = 1
        if mode in ("cancel", "repeat-loss"):
            model["a0"] = 2
        if mode == "cancel":
            seed = 0
        if mode == "mixed":
            seed = 1 << (w - 1)
        model[v[0]] = seed
        for i in range(n):
            if mode == "cancel" and i == 0:
                seed = 1 << (w - 1)
            elif mode == "omit" and i == n // 2:
                seed = 0
            elif mode == "mixed" and i == 0:
                seed = 0
            else:
                seed = seed * signs[i] * model[a[i]]
            model[v[i + 1]] = seed
    return q.export("chain", f"{mode}-links{n}", model)


def mixed_case(w, n, kind, bad):
    q = Query(w)
    mask = (1 << w) - 1
    v = [q.var("v" + str(i)) for i in range(n + 1)]
    values = {}

    def symbol(name, val=1):
        values[name] = val & mask
        return q.var(name)

    a = [symbol("a" + str(i)) for i in range(n)]
    b = [symbol("b" + str(i)) for i in range(n)]
    replacement = symbol("q", 3) if bad and kind.startswith("distractor") else None
    if kind == "odd":
        a[0], b[2] = 11, -7
        replacement = 13
    elif kind == "even":
        a[0], b[2] = 12, 6
        replacement = 13
    elif kind == "top":
        a[0], b[2] = 1 << (w - 1), 5
        replacement = a[0] + 1
    elif kind == "zero":
        a[0], b[2] = 0, 7
        replacement = 1
    elif kind == "repeated":
        a[0], a[2], b[1] = 5, 5, -3
        replacement = 7
    elif kind == "cancel":
        a[0] = b[0] = 12
    elif kind == "shift":
        a[0] = q.shl(a[0], w // 2)
        replacement = q.shl("a0", w // 2 - 1)
    elif kind == "offset":
        a[0] = q.add(a[0], 4)
        replacement = q.add("a0", 5)
    elif kind == "not-neg":
        a[0] = q.word("bvnot", a[0])
        replacement = q.neg("a0")
    elif kind == "triple":
        a[0] = q.mul(a[0], symbol("p", 3))
        replacement = "a0"
    elif kind == "triple-neg":
        a[0] = q.neg(q.mul(a[0], symbol("p", 3)))
        replacement = q.neg("a0")
    elif kind == "masked":
        a[0] = q.word("bvand", symbol("t", 7), symbol("r", 5))
        replacement = q.word("bvor", "t", "r")
    elif kind == "shared":
        a[0] = b[0] = symbol("c", 2)
    elif kind.startswith("distractor"):
        x, y = symbol("d0", 0), symbol("d1", 0)
        if kind == "distractor-compare":
            q.goals.append(q.cmp(x, symbol("d2", 1), "!="))
        elif kind == "distractor-short":
            q.goals.append(q.cmp(q.low(x, w - 1), q.low(y, w - 1), w=w - 1))
        else:
            q.goals.append(q.cmp(q.word("bvxor", x, y), q.mul(x, y)))
    else:
        raise ValueError(kind)

    for i in range(n):
        left, right = q.mul(v[i], a[i]), q.mul(b[i], v[i + 1])
        if i == 1:
            left = q.neg(left)
        if i % 3 == 0:
            left, right = right, left
        q.goals.append(q.cmp(left, right))

    la, rb = list(a), list(b)
    if bad:
        if kind in ("cancel", "shared"):
            la.pop(0)
            rb.pop(0)
        else:
            assert replacement is not None
            la[0] = replacement
    rng = Random(w + 183 * n)
    rng.shuffle(la)
    rng.shuffle(rb)
    q.goals.append(q.cmp(q.mul(v[0], *la), q.neg(q.mul(v[-1], *rb)), "!="))
    rng.shuffle(q.goals)
    if bad and kind in ("cancel", "shared"):
        # A nonzero difference killed by an even coefficient.
        values.update({name: 0 if i == 0 else 1 << (w - 1) for i, name in enumerate(v)})
    elif bad:
        # Assign v_i the product of signed left factors before i and
        # right factors from i onward. Only the first factor can be composite.
        first = {
            "shift": 1 << (w // 2),
            "offset": 5,
            "not-neg": -2,
            "triple": 3,
            "triple-neg": -3,
            "masked": 5,
        }
        left = [values.get(t, t) for t in a]
        right = [values.get(t, t) for t in b]
        left[0] = first.get(kind, left[0])
        left[1] *= -1
        for i, name in enumerate(v):
            values[name] = prod(left[:i]) * prod(right[i:])
    return q.export(
        "mixed", f"{kind}-l{n}-" + ("negative" if bad else "positive"), values if bad else None
    )


def generate():
    for w in (5, 17, 37, 65, 129):
        for mode in ("plain", "threshold", "demorgan"):
            yield count_case(w, mode)
        for mode in ("plain", "threshold"):
            yield count_case(w, mode, g=2, top=True)
        for mode in ("sentinel", "index", "wrap"):
            yield count_case(w, mode)
        yield count_case(w, "plain", g=1)
    for w in (7, 17, 65, 129):
        for mode in ("separated", "variable-gap", "coincident", "derivative", "truncate"):
            yield prefix_case(w, mode, g=0)
        yield prefix_case(w, "separated", g=2)
        yield prefix_case(w, "coincident", g=2)
    for w in (5, 19, 66, 129, 257):
        for mode in (
            "plain",
            "negated",
            "represented",
            "lost",
            "isotropic",
            "square",
            "square-noise",
            "mask",
            "hole",
            "high",
        ):
            yield shell_case(w, mode)
    for w in (7, 65, 73, 97, 128, 129):
        for mode in (
            "same",
            "same-late",
            "same-early",
            "opposite",
            "implies",
            "implies-early",
            "conj",
            "conj-early",
            "mask",
            "mask-early",
            "variable",
            "variable-early",
            "reverse",
            "mix-lower",
            "mix-reverse",
            "vacuous-true",
            "vacuous-false",
        ):
            yield wide_case(w, mode)
        if w > 64:
            yield wide_case(w, "huge-ok")
            yield wide_case(w, "huge-truncated")
    for w in (7, 39, 65, 129, 257):
        for mode in (
            "alias",
            "alien",
            "retry",
            "scope",
            "off-axis",
            "dense-xor",
            "dense-not",
            "dense",
        ):
            yield witness_case(w, mode)
    for w, n in ((3, 2), (13, 4), (43, 7), (67, 10), (129, 13), (257, 15)):
        for mode in (
            "unsigned",
            "signed",
            "comb",
            "slt",
            "ult",
            "repeat",
            "repeat-loss",
            "cancel",
            "sign",
            "omit",
            "mixed",
        ):
            yield chain_case(w, n, mode)
    for n in (2, 4, 10, 15):
        yield chain_case(1, n, "signed")
    yield chain_case(67, 16, "signed")
    yield chain_case(67, 16, "sign")

    variants = (
        "odd",
        "even",
        "top",
        "zero",
        "repeated",
        "cancel",
        "shift",
        "offset",
        "not-neg",
        "triple",
        "triple-neg",
        "masked",
        "shared",
        "distractor-compare",
        "distractor-short",
        "distractor-boolean",
    )
    for w, n in [(7, 3), (33, 6), (64, 9), (127, 12)]:
        for kind in variants:
            for bad in (False, True):
                yield mixed_case(w, n, kind, bad)


def export():
    rows = list(generate())
    Random(137036).shuffle(rows)
    manifest = ["case\tgroup\texpected"]
    labels = [manifest[0] + "\twidth\tshape\tsha256\twitness"]
    files = {}
    hashes = []
    for name, group, w, shape, point, data in rows:
        digest = sha256(data).hexdigest()
        witness = "" if point is None else json.dumps(point, sort_keys=True, separators=(",", ":"))
        status = "unsat" if point is None else "sat"
        manifest.append(f"{name}\t{group}\t{status}")
        labels.append(f"{manifest[-1]}\t{w}\t{shape}\t{digest}\t{witness}")
        files[f"inputs/{name}.smt2"] = data
        hashes.append(digest)
    if len(files) != 475 or len(set(hashes)) != 475:
        raise ValueError("unexpected number of distinct holdouts")
    files["manifest.tsv"] = ("\n".join(manifest) + "\n").encode("ascii")
    files["labels.tsv"] = ("\n".join(labels) + "\n").encode("ascii")
    hashes.insert(0, sha256(files["manifest.tsv"]).hexdigest())
    if sha256(("\n".join(hashes) + "\n").encode("ascii")).hexdigest() != DIGEST:
        raise ValueError("the ordered holdout queries or labels differ from the original panel")
    if sha256(files["labels.tsv"]).hexdigest() != LABELS:
        raise ValueError("the archived widths, shapes or witnesses changed")
    return files


def materialize(directory, *, check):
    files = export()
    for path in directory.rglob("*.smt2"):
        if path.relative_to(directory).as_posix() not in files:
            raise ValueError(f"unexpected input {path}")
    if not check:
        (directory / "inputs").mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        path = directory / name
        if not check:
            path.write_bytes(data)
        if not path.is_file() or path.read_bytes() != data:
            raise ValueError(f"missing or changed file {path}")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--check", action="store_true", help="compare an existing export without writing"
    )
    parser.add_argument(
        "--validate-labels", action="store_true", help="evaluate SAT points and check UNSAT algebra"
    )
    args = parser.parse_args()
    try:
        files = materialize(args.directory, check=args.check)
        if args.validate_labels:
            from word_holdout_labels import validate

            validate(files)
            print("Checked 245 SAT witnesses and 230 UNSAT arguments")
    except (OSError, ValueError) as err:
        parser.error(str(err))
    print(f"475 questions verified, SHA-256 {DIGEST}")
    print(f"Labels and witnesses SHA-256 {LABELS}")


if __name__ == "__main__":
    main()
