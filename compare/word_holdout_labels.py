"""Family-specific checks of the labels on the exported QF_BV syntax.

This module accepts only the small fragment used in word_holdouts.py.
The reconstruction of products and polynomial coefficients is independent
of the generator. No solver or recorded solver outcome enters the checks.
"""

from collections import Counter
import csv
from dataclasses import dataclass
from hashlib import sha256
import json
import re


@dataclass(frozen=True)
class Term:
    width: int  # zero marks Bool
    op: str
    args: tuple


def literal(w, x):
    assert 0 < w <= 512 and 0 <= x < (1 << w)
    return Term(w, "const", (x,))


def syntax(data):
    stack = [[]]
    for token in re.findall(r"\(|\)|[^\s()]+", data.decode("ascii")):
        if token == "(":
            stack.append([])
        elif token == ")":
            assert len(stack) > 1
            item = tuple(stack.pop())
            stack[-1].append(item)
        else:
            stack[-1].append(token)
    assert len(stack) == 1
    return stack[0]


def parse(data):
    declarations, names = {}, {}

    def read(raw):
        if isinstance(raw, str):
            if raw.startswith("#b"):
                assert re.fullmatch(r"#b[01]+", raw)
                return literal(len(raw) - 2, int(raw[2:], 2))
            return names[raw]
        op, *args = raw
        if op == "_":
            value, w = args
            assert re.fullmatch(r"bv[0-9]+", value)
            return literal(int(w), int(value[2:]))
        values = tuple(read(arg) for arg in args)
        first = values[0].width
        if isinstance(op, tuple):
            assert len(args) == 1 and first > 0
            assert op[:2] == ("_", "extract") and len(values) == 1
            hi, lo = map(int, op[2:])
            assert 0 <= lo <= hi < first
            return Term(hi - lo + 1, "extract", (lo, values[0]))
        if op == "ite":
            assert len(values) == 3 and first == 0
            assert values[1].width == values[2].width > 0
            return Term(values[1].width, op, values)
        if op in ("bvneg", "bvnot", "not"):
            assert len(values) == 1 and (first == 0) == (op == "not")
            return Term(first, op, values)
        assert op in (
            "=",
            "bvule",
            "bvult",
            "bvslt",
            "bvadd",
            "bvsub",
            "bvmul",
            "bvor",
            "bvand",
            "bvxor",
            "bvshl",
            "bvlshr",
        )
        assert len(values) == 2 and first == values[1].width > 0
        return Term(0 if op in ("=", "bvule", "bvult", "bvslt") else first, op, values)

    records = syntax(data)
    assert records[0] == ("set-logic", "QF_BV") and records[-1] == ("check-sat",)
    goals = []
    for record in records[1:-1]:
        head, name, *rest = record
        if head == "assert":
            assert not rest
            term = read(name)
            assert term.width == 0
            goals.append(term)
            continue
        assert name not in names and not goals
        if head == "declare-const":
            assert re.fullmatch(r"[a-z]\d*", name)
            (sort,) = rest
            width = int(sort[2])
            assert 0 < width <= 512
            node = Term(width, "var", (name,))
            declarations[name] = node
        else:
            assert head == "define-fun" and re.fullmatch(r"n\d+", name)
            params, sort, value = rest
            assert params == ()
            node = read(value)
        assert sort == ("_", "BitVec", str(node.width)) and node.width > 0
        names[name] = node
    widths = {t.width for t in declarations.values()}
    assert len(widths) == 1 and goals
    return widths.pop(), declarations, goals


def indicator(t):
    assert t.op == "ite" and t.args[1:] == (literal(1, 1), literal(1, 0))
    return t.args[0]


def concrete(t, env):
    op, args, w = t.op, t.args, t.width
    if op == "var":
        n = env[args[0]]
        assert 0 <= n < 1 << w
        return n
    if op == "const":
        return args[0]
    if op == "not":
        return not concrete(args[0], env)
    if op == "ite":
        return concrete(args[1] if concrete(args[0], env) else args[2], env)
    mask = (1 << w) - 1
    if op == "extract":
        return (concrete(args[1], env) >> args[0]) & mask
    if op == "bvneg":
        return (-concrete(args[0], env)) & mask
    if op == "bvnot":
        return (~concrete(args[0], env)) & mask
    a, b = (concrete(arg, env) for arg in args)
    if op == "=":
        return a == b
    if op == "bvslt":
        sign = 1 << (args[0].width - 1)
        return (a ^ sign) < (b ^ sign)
    if op == "bvult":
        return a < b
    if op == "bvule":
        return a <= b
    if op == "bvshl":
        return (a << b) & mask if b < w else 0
    if op == "bvlshr":
        return (a >> b) if b < w else 0
    return {
        "bvadd": a + b,
        "bvsub": a - b,
        "bvmul": a * b,
        "bvand": a & b,
        "bvxor": a ^ b,
        "bvor": a | b,
    }[op] & mask


def height(n, width):
    return min(width, (n & -n).bit_length() - 1) if n else width


def full_ctz(t, w):
    # Every rank must test the same full word and return the exact index.
    word = None
    for bit in range(w):
        assert t.op == "ite"
        cond, then, t = t.args
        assert then == literal(w, bit) and cond.op == "="
        field, value = cond.args
        assert field.op == "extract" and field.args[0] == bit and value == literal(1, 1)
        if word is None:
            word = field.args[1]
        assert field.args[1] == word and word.width == w
    assert t == literal(w, w)
    return word


def zero_gate(t):
    if t.op != "ite":
        return None
    p = indicator(t)
    negative = p.op == "not"
    if negative:
        (p,) = p.args
    if p.op != "=":
        return None
    a, b = p.args
    if a == literal(a.width, 0):
        a, b = b, a
    if b != literal(a.width, 0):
        return None
    return a, negative


def flat_pair(goal):
    # Return the two positive word equalities whose equivalence or
    # implication would make the actual exported goal impossible.
    if goal.op == "not":
        (test,) = goal.args
        assert test.op == "="
        a, b = map(indicator, test.args)
        relation = "iff"
    else:
        assert goal.op == "="
        tested, value = goal.args
        if tested.op in ("bvand", "bvor"):
            is_and = tested.op == "bvand"
            assert value == literal(1, int(is_and))
            a, b = map(indicator, tested.args)
            if (a.op == "not") == is_and:
                a, b = b, a
            if is_and:
                assert b.op == "not"
                (b,) = b.args
            else:
                assert a.op == "not"
                (a,) = a.args
            relation = "implies"
        else:
            a, b = map(indicator, goal.args)
            assert a.op == "not"
            (a,) = a.args
            relation = "iff"
    assert a.op == b.op == "="
    return a, b, relation


def factors(t):
    if t.op == "bvmul":
        (a, L), (b, R) = map(factors, t.args)
        return a * b, L + R
    if t.op in ("bvneg", "bvsub"):
        if t.op == "bvsub":
            assert t.args[0] == literal(t.width, 0)
        a, L = factors(t.args[-1])
        return -a, L
    return 1, Counter([t])


def telescope(w, variables, goals):
    chain = [variables[f"v{i}"] for i in range(sum(k.startswith("v") for k in variables))]
    n = len(chain) - 1
    assert n >= 2
    premise = {}
    target = None
    for goal in goals:
        if goal.op == "=":
            sides = []
            for e in goal.args:
                coeff, parts = factors(e)
                positions = [i for i, x in enumerate(chain) if parts[x]]
                if not positions:
                    continue
                (i,) = positions
                assert parts[chain[i]] == 1
                del parts[chain[i]]
                sides.append((i, coeff, parts))
            if sides:
                (i, left_sign, left_factors), (j, right_sign, right_factors) = sorted(sides)
                assert j == i + 1 and i not in premise
                premise[i] = (left_sign, right_sign, left_factors, right_factors)
        else:
            assert goal.op in ("not", "bvult", "bvslt")
            cmp = goal.args[0] if goal.op == "not" else goal
            if goal.op == "not":
                assert cmp.op == "="
            if all(a.op == "var" and a.args[0].startswith("d") for a in cmp.args):
                continue
            assert target is None
            target = cmp
    assert set(premise) == set(range(n))
    # Each link is L_i v_i = R_i v_(i+1). The difference of endpoint
    # products is the sum of the signed rows times earlier right_factors and later left_factors.
    sign = 1
    left, right = Counter([chain[0]]), Counter([chain[-1]])
    for ls, rs, left_factors, right_factors in premise.values():
        sign *= ls * rs
        left.update(left_factors)
        right.update(right_factors)
    (s, A), (t, B) = map(factors, target.args)
    assert (sign == s * t or w == 1) and left == A and right == B


def add(a, b):
    return {k: a.get(k, 0) + b.get(k, 0) for k in a.keys() | b.keys()}


def times(a, k):
    return {p: n * k for p, n in a.items()}


def mul(a, b):
    result = Counter()
    for (i, j), x in a.items():
        for (u, r), y in b.items():
            assert i + j + u + r <= 2
            result[i + u, j + r] += x * y
    return dict(result)


def poly(t):
    if t.op == "const":
        return {(0, 0): t.args[0]}
    if t.op == "var":
        return {{"x": (1, 0), "y": (0, 1)}[t.args[0]]: 1}
    a, b = map(poly, t.args)
    assert t.op in ("bvadd", "bvsub", "bvmul")
    return mul(a, b) if t.op == "bvmul" else add(a, times(b, -1 if t.op == "bvsub" else 1))


def same(a, b, w):
    return all(not n % (1 << w) for n in add(a, times(b, -1)).values())


def exact(w, shape, group, goals):
    (goal,) = goals

    def one(n):
        return {(0, 0): n}

    X = {(1, 0): 1, (0, 0): 11}
    Y = {(0, 1): 1, (0, 0): -17}
    if group == "shell":
        # A nonzero value of 3U² or 3X²−5XY+7Y² has even valuation.
        # The latter form is odd on each nonzero pair modulo two.
        flag, expected = goal.args
        assert goal.op == "="
        source, negative = zero_gate(flag)
        assert expected == literal(1, int(not negative))
        if source.op == "bvand":
            source, mask = source.args
            assert mask == literal(w, (1 << (w - 2)) - 1)
            g, m = 0, w - 2
            h = 2
        else:
            g = 1 if w == 5 else 2
            m = w - g
            h = 1 << (2 * ((m - 3) // 2) + 1)
        assert 0 < h < (1 << m) and height(h, m) % 2 == 1
        if shape == "square":
            U = add(X, times(Y, 5))
            Q = times(mul(U, U), 3)
        else:
            Q = add(add(times(mul(X, X), 3), times(mul(X, Y), -5)), times(mul(Y, Y), 7))
        assert same(poly(source), times(add(Q, one(-h)), 1 << g), w)
        return
    assert goal.op == "not" and goal.args[0].op == "="
    left, right = goal.args[0].args
    if not zero_gate(left) or zero_gate(left)[0].op == "extract":
        left, right = right, left
    src, neg = zero_gate(left)
    p = poly(src)
    if group == "counts":
        # With ctz(0) = w and 2w < 2^w, the full sum reaches m iff
        # AB = 0 mod 2^m. Equality to m-1 gives exactly the top bit.
        t = indicator(right)
        assert (t.op == "not") == neg
        if neg:
            (t,) = t.args
        if t.op == "bvule":
            threshold, total = t.args
            m = threshold.args[0]
            h = 0
        else:
            assert t.op == "="
            total, threshold = t.args
            h = 1 << threshold.args[0]
            m = threshold.args[0] + 1
        assert (
            total.op == "bvadd"
            and total.width == w
            and threshold.op == "const"
            and 2 <= m <= w
            and 2 * w < (1 << w)
        )
        A, B = (poly(full_ctz(x, w)) for x in total.args)
        assert same(p, times(add(mul(A, B), one(-h)), -5 << (w - m)), w)
        return
    assert group == "prefix" and not neg
    g = height(p[2, 0], w)
    m = w - g
    L = {(1, 0): 1, (0, 1): -3, (0, 0): -5}
    # For exact root separation 2^k times an odd unit, with 2k<m,
    # one root must match to m-k bits. If the two agree through
    # ceil(m/2) bits, testing that single prefix is equivalent.
    if right.op == "bvor":
        k = (m - 1) // 4
        precision = m - k
        assert k < precision
        R = add(L, {(0, 0): -(1 << k), (0, 1): -(2 << k)})
        tests = list(zip(right.args, [times(R, 13), times(L, -7)], strict=True))
    else:
        precision = (m + 1) // 2
        R = add(L, {(0, 0): -(1 << precision), (0, 1): -(1 << precision)})
        tests = [(right, times(L, -7))]
    assert same(p, times(mul(L, R), 11 << g), w)
    for pred, factor in tests:
        field, inv = zero_gate(pred)
        assert not inv and field.op == "extract" and field.args[0] == 0 and field.width == precision
        assert same(poly(field.args[1]), factor, precision)


def wide(w, group, goals):
    A, B, rel = flat_pair(goals[-1])
    if rel == "iff":
        A, B = B, A

    def C(n):
        return literal(w, n % (1 << w))

    if group == "witness":
        # Both tests have unique root h. The first changed bit in U
        # survives the odd slope and precedes any masked correction.
        # With the extra equality premise, U is zero instead.
        assert rel == "iff"
        L, R = A.args
        U = L.args[1]
        h = 1 << (w - 5)
        assert L.op == "bvmul" and L.args == (C(5), U) and R == C(5 * h)
        expr, rhs = B.args
        assert expr.op == "bvadd" and rhs == C(9 * h)
        p, q = expr.args
        assert p.op == q.op == "bvmul" and p.args == (C(9), U) and q.args[0] == C(6)
        cut = q.args[1]
        assert cut.op == "bvand" and cut.args[0] == U
        if len(goals) == 2:
            assert goals[0].op == "=" and U.op == "bvxor" and U.args == goals[0].args
        else:
            assert len(goals) == 1 and cut.args[1] == C(h - 1)
        return
    assert len(goals) == 1
    a, base = A.args
    rhs, lhs = B.args
    if rhs.op == "extract":
        assert (
            rel == "implies"
            and lhs.op == "extract"
            and rhs.args == (0, a)
            and lhs.args == (0, base)
        )
        return
    if a.op == "bvshl":
        assert w > 1
        u, s = a.args
        assert rel == "implies" and base == C(0) and s == C(1) and u.op == "bvadd"
        assert u.args[0].op == "bvmul" and u.args[0].args[0] == C(2) and u.args[1] == C(1)
        return
    if rhs.op == "bvadd":
        z, part = rhs.args
        assert rel == "implies" and z == a and lhs == base and part.op == "bvshl"
        assert part.args[1].op == "const" and part.args[1].args[0] >= w
        return
    assert a.op == "bvmul" and a.args[0] == C(17) and base.op == "bvshl"
    U = a.args[1]
    # 17U = base forces the low d bits of U clear, so the shifted
    # mask vanishes at precision w-s. In the converse direction a
    # set bit below d would survive multiplication by -85 and come
    # before the shifted correction. Then cancel the odd unit -5.
    assert base.args[1].op == "const"
    d = base.args[1].args[0]
    s = 0
    if lhs.op == "bvshl":
        assert rhs.op == "bvshl" and rhs.args[1] == lhs.args[1] and lhs.args[1].op == "const"
        s = lhs.args[1].args[0]
        rhs, lhs = rhs.args[0], lhs.args[0]
    assert rel == "implies" or s == 0
    assert rhs.op == "bvmul" and rhs.args == (C(-5), base)
    assert lhs.op == "bvadd"
    p, shift = lhs.args
    assert p.op == "bvmul" and p.args == (C(-85), U)
    assert shift.op == "bvshl" and shift.args[0].op == "bvand" and shift.args[0].args[1] == U
    assert 0 < d < w - s and shift.args[1] == C(w - s - d)


def validate(files):
    if not __debug__:
        raise ValueError("the label checker needs Python assertions")
    lines = files["labels.tsv"].decode("ascii").splitlines()
    checked = Counter()
    for row in csv.DictReader(lines, delimiter="\t"):
        name = row["case"]
        data = files[f"inputs/{name}.smt2"]
        try:
            assert sha256(data).hexdigest() == row["sha256"]
            width, variables, goals = parse(data)
            assert width == int(row["width"])
            group = row["group"]
            if row["expected"] == "sat":
                point = json.loads(row["witness"])
                assert set(variables) == set(point)
                assert all(type(v) is int and 0 <= v < 1 << width for v in point.values())
                assert all(concrete(goal, point) for goal in goals)
            else:
                assert row["expected"] == "unsat" and not row["witness"]
                if group in ("chain", "mixed"):
                    telescope(width, variables, goals)
                elif group in ("counts", "prefix", "shell"):
                    exact(width, row["shape"], group, goals)
                else:
                    assert group in ("wide", "witness")
                    wide(width, group, goals)
        except (AssertionError, KeyError, TypeError, IndexError, ValueError) as err:
            raise ValueError(f"{name} failed label validation") from err
        checked[row["expected"]] += 1
    assert checked == {"sat": 245, "unsat": 230}
