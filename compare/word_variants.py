#!/usr/bin/env python3
"""Export or check a paired QF_BV word-rule panel."""
import argparse
from hashlib import sha256
from pathlib import Path
from random import Random

# SHA-256 of the manifest and ordered input digests, each as lowercase hex plus LF.
DIGEST = "be67950863bcc6aca5ca77fdfc8513f5b21d09921b7476f9d6ff8a3964204bc2"
BRIDGE_DIGEST = "079294b42fed104bd78ce6d975f50019761108fd2eaf50bab2d9111f198fb9a7"
BRIDGE_SCALES = (0, 3, 7, 9)


class Query:
    """Preserve the measured declaration order, shared terms and assertion boundaries."""

    def __init__(self, width):
        self.w = width
        self.lines = ["(set-logic QF_BV)"]
        self.terms = {}
        self.goals = []

    def var(self, name):
        self.lines.append(f"(declare-const {name} (_ BitVec {self.w}))")
        return name

    def term(self, body, width=None):
        w = width or self.w
        if (w, body) not in self.terms:
            ref = f"n{len(self.terms)}"
            self.lines.append(f"(define-fun {ref} () (_ BitVec {w}) {body})")
            self.terms[w, body] = ref
        return self.terms[w, body]

    def lit(self, x):
        return x if isinstance(x, str) else f"(_ bv{x % (1 << self.w)} {self.w})"

    def op(self, op, x, *rest):
        if not rest:
            return self.term(f"({op} {x})")
        for y in rest:
            x = self.term(f"({op} {self.lit(x)} {self.lit(y)})")
        return x

    def mul(self, *xs):
        return self.op("bvmul", *xs)

    def add(self, *xs):
        return self.op("bvadd", *xs)

    def balanced(self, xs):
        if len(xs) == 1:
            return xs[0]
        k = len(xs) // 2
        return self.mul(self.balanced(xs[:k]), self.balanced(xs[k:]))

    def eq(self, x, y=0):
        return f"(= {self.lit(x)} {self.lit(y)})"

    def bit(self, pred):
        return self.term(f"(ite {pred} #b1 #b0)", 1)

    def disagree(self, a, b, swap=False):
        if swap:
            a, b = b, a
        self.goals.append(f"(not (= {a} {b}))")

    def ctz(self, x):
        tail = self.lit(self.w)
        for i in reversed(range(self.w)):
            bit = self.term(f"((_ extract {i} {i}) {x})", 1)
            tail = self.term(f"(ite (= {bit} #b1) {self.lit(i)} {tail})")
        return tail

    def polynomial(self, coeff):
        a, b, c, d, e, f = coeff
        x, y = self.var("x"), self.var("y")
        return self.add(self.mul(self.add(self.mul(a, x), self.mul(b, y), d), x),
                        self.mul(y, self.add(e, self.mul(c, y))), f)


def parity(q, i, sat):
    # A=5x+2y+3, B=2x+6y+1. Compare a perturbed multiple of AB-t
    # to a count test for (2^e A)B. The valid top-bit perturbations
    # vanish on every parity class where AB-t is even.
    g, e = [(0, 0), (3, 1), (1, 0), (5, 2)][i]
    m = q.w - g
    k = m + e
    t = 1 << (m - 1) if i in (1, 3) else 0
    # Coefficients in x², xy, y², x, y, 1 order. At width 37 only
    # the weight changes, so both versions use the same polynomial.
    delta = [
        ((0, 1, 0, 0, 1, 0), (0, 1, 0, 0, 0, 0)),
        ((0, 1, 0, 1, 1, 1), (0, 1, 0, 1, 0, 0)),
        ((0, 1, 0, 1, 1, 1), (0, 1, 0, 1, 1, 1)),
        ((1, 1, 0, 1, 1, 0), (1, 1, 0, 0, 1, 0)),
    ][i][int(sat)]
    h = 1 << (m - 1 - int(sat and i == 2))
    base = (10, 34, 12, 11, 20, 3 - t)
    f = q.polynomial(((-7 * a + h * d) << g for a, d in zip(base, delta)))
    p = q.bit(q.eq(f))
    a = q.add(q.mul(5, "x"), q.mul("y", 2), 3)
    b = q.add(q.mul(2, "x"), q.mul("y", 6), 1)
    total = q.add(q.ctz(q.mul(1 << e, a) if e else a), q.ctz(b))
    count = q.eq(total, k - 1) if t else f"(bvule {q.lit(k)} {total})"
    q.disagree(p, q.bit(count))


def valuation(q, i, sat):
    # Odd primitive binary form or a multiple of a translated square.
    g = (0, 2, 5, 7)[i]
    if i in (0, 2):
        a, b, c, u, v = (3, 4 if sat else 5, 11, 9, -11) if i == 0 else (7, -3, 13, -17, 21)
        coeff = (a, b, c, 2*a*u+b*v, 2*c*v+b*u, a*u*u+b*u*v+c*v*v)
        t = 18 if i == 0 else (13 << 26 if sat else 1 << 27)
    else:
        a, s, d = (5, -3, 7) if i == 1 else (9, 11, -9)
        coeff = (a, 2*a*s, a*s*s, 2*a*d, 2*a*s*d, a*d*d)
        # In the last pair just two unit bits survive.
        t = (5 if sat else 9) << 10 if i == 1 else (5 if sat else 3) << 88
    q.goals.append(q.eq(q.polynomial(v << g for v in coeff), t << g))


def slopes(q, i, sat):
    t = q.op("bvand", q.var("x"), q.op("bvnot", q.var("y")))
    if i in (0, 2):
        u = q.op("bvsub", t, (1 << (q.w - 4)) + 3)
    if i == 0:
        f, g = q.mul(6, u), q.mul(20 if sat else 18, u)
    elif i == 1:
        f, g = q.mul(10, t), q.mul(-56 if sat else -14, t)
    elif i == 2:
        f, g = q.add(q.mul(10, u), 1), q.add(q.mul(12, u), 0 if sat else 2)
    else:
        # The two choices of g coincide at 0 and 1, but differ at 2^(W-2).
        f = q.mul(6, t)
        g = q.mul(4, t) if sat else q.mul(2, t, q.add(1, q.op("bvand", t, 1)))
    q.disagree(q.bit(q.eq(f)), q.bit(q.eq(g)), swap=i % 2)


def owner(q, i, sat):
    # The required links and goal use 24, 25, 26, 26 atoms respectively.
    n = 5 + i
    v = [q.var(f"v{j}") for j in range(n + 1)]
    a = [q.var(f"a{j}") for j in range(n)]
    b = [q.var(f"b{j}") for j in range(n)]
    common = [q.var(f"k{j}") for j in range((8, 6, 4, 1)[i])]
    for j in range(n):
        x, y = q.mul(a[j], v[j]), q.mul(b[j], v[j + 1])
        q.goals.append(q.eq(x, y) if j % 2 else q.eq(y, x))
    for j in range(15 - n):
        q.goals.append(q.eq(q.mul(a[0], q.var(f"d{j}")), q.mul(q.var(f"e{j}"), q.var(f"f{j}"))))
    left, right = [v[0], *a, *common], [v[-1], *b, *common]
    if sat:
        if i == 0:
            right[-1] = b[-1]
        elif i == 1:
            left[0] = q.op("bvneg", v[0])
        elif i == 2:
            left[1] = a[1]
        else:
            del q.goals[n // 2]
    rng = Random(1700 + i)
    for xs in (left, right, q.goals):
        rng.shuffle(xs)
    q.goals.append(f"(not {q.eq(q.balanced(left), q.balanced(right))})")


def powered(q, i, sat):
    # h(M-N)=0 implies h(M^k-N^k)=0. Keep h even when it is a nonunit.
    a, b, x, p, z = (q.var(name) for name in "abxpz")
    if sat and i == 2:  # False converse.
        q.goals.append(q.eq(q.mul(a, a, x), q.mul(p, p)))
        q.goals.append(q.eq(q.mul(b, b, x), q.mul(z, z)))
        right, left = q.mul(a, z), q.mul(b, p)
    else:
        def scaled(t):
            return q.mul(2, t) if i == 3 else t
        q.goals.append(q.eq(scaled(q.mul(a, x)), scaled(q.mul(p, p))))
        q.goals.append(q.eq(scaled(q.mul(b, x)), scaled(q.mul(z, z))))
        k = 2 + i % 2
        left = q.balanced([a] * k + [z] * (2*k))
        right = q.balanced([b] * k + [p] * (2*k - int(sat and i == 1)))
        if not (sat and i == 3):
            left, right = scaled(left), scaled(right)
        if sat and i == 0:
            right = q.op("bvneg", right)
    q.goals.append(f"(bvult {left} {right})" if i == 2 else f"(not {q.eq(left, right)})")


def translated(q, i, a, b, c, u, v, target):
    # Q(x+u,y+v) times a common power of two.
    coeff = (a, b, c, 2*a*u+b*v, b*u+2*c*v, a*u*u+b*u*v+c*v*v)
    value = q.polynomial(k << BRIDGE_SCALES[i] for k in coeff)
    return q.eq(value, target << BRIDGE_SCALES[i])


def diagonal(q, i, sat):
    # For 5X²+7XY+11Y², (h, ±h) gives (16±7)h². Neither single
    # axis has that unit modulo eight. Doubling gives odd valuation.
    u, v = 17 + 2*i, -29 - 4*i
    sign = (1, -1, 1, -1)[i]
    h = 1 << ((q.w - BRIDGE_SCALES[i] - 4) // 2)
    target = (16 + sign*7) * h*h
    q.goals.append(translated(q, i, 5, 7, 11, u, v, target if sat else 2*target))


def linked(q, i, sat):
    # Substitute Y=sign*X or Y=sign*X+offset. In the latter case the
    # polynomial is always odd after removing its common power of two.
    u, v = 13 - i, -11 - 2*i
    sign = (1, -1, -1, 1)[i]
    h = 1 << ((q.w - BRIDGE_SCALES[i] - 4) // 2)
    if i in (0, 2):
        a, b, c = 7, -5, 9
        target = (a + sign*b + c) * h*h
        offset = 1
    else:
        s = 1 if i == 1 else 6
        slope = sign * ((1 << (s+1)) - 1)
        a, b, c = 3, 6*slope, 3*slope*slope
        target = 3*h*h
        offset = 1 << s
    eq = translated(q, i, a, b, c, u, v, target)
    shift = sign*u - v + (0 if sat else offset)
    rhs = q.add("x", shift) if sign == 1 else q.op("bvsub", shift, "x")
    q.goals.extend([q.eq("y", rhs), eq])


def doubled(q, i, sat):
    a, b, x, p, r = (q.var(name) for name in "abxpr")
    t = (1, 2, 6, 1 << 31)[i]
    k = (2, 4, 6, 2)[i]
    premise = 4*t if sat and i in (0, 2) else 2*t
    weight = t//2 if sat and i == 3 else t
    if sat and i == 1:
        k -= 1
    # 2t*(a*r-b*p)=0 makes a*r and b*p agree in parity. For even k
    # the geometric sum supplies the extra factor of two.
    q.goals.append(q.eq(q.mul(a, x), p))
    q.goals.append(q.eq(q.mul(premise, b, x), q.mul(premise, r)))
    left = q.mul(weight, q.balanced([a, r] * k))
    right = q.mul(weight, q.balanced([b, p] * k))
    if i == 1:
        q.goals.append(f"(bvult {right} {left})")
    elif i == 2:
        q.goals.append(f"(bvslt {left} {right})")
    else:
        q.goals.append(f"(not {q.eq(left, right)})")


def twohigh(q, i, sat):
    # L=x-3y-5, V=y+2. The count test observes (L-dV)(L+dV).
    g = BRIDGE_SCALES[i]
    e = (0, 1, 7, 3)[i]
    m, k = q.w - g, q.w - g + e
    top = i in (1, 3)
    target = 1 << (m-1) if top else 0
    d = 2 if sat else 4
    base = (1, -6, 9-d*d, -10, 30-4*d*d, 25-4*d*d-target)
    # D is L or L*(1+2y). Both vanish modulo four when L does.
    # Otherwise L² is nonzero modulo eight, as is L²-16V².
    delta = (0, 2, -6, 1, -13, -5) if i >= 2 else (0, 0, 0, 1, -3, -5)
    high = (-1 if i == 2 else 1) << (m-2)
    f = q.polynomial(((-11*a + high*b) << g for a, b in zip(base, delta)))
    first = q.bit(q.eq(f))
    a = q.add("x", q.mul(-3-d, "y"), -5-2*d)
    b = q.add("x", q.mul(-3+d, "y"), -5+2*d)
    total = q.add(q.ctz(q.mul(1 << e, a) if e else a), q.ctz(b))
    count = q.eq(total, k-1) if top else f"(bvule {q.lit(k)} {total})"
    q.disagree(first, q.bit(count))


def export(*, bridges=False):
    if bridges:
        families = (diagonal, linked, doubled, twohigh)
        widths = (8, 23, 48, 113)
        prefix, digest = "bridge", BRIDGE_DIGEST
    else:
        families = (parity, valuation, slopes, owner, powered)
        widths = (7, 19, 37, 97)
        prefix, digest = "fresh", DIGEST
    manifest = ["case\tgroup\texpected"]
    files = {}
    for family in families:
        for i, width in enumerate(widths):
            for status in ("unsat", "sat"):
                q = Query(width)
                family(q, i, status == "sat")
                name = f"{prefix}-{family.__name__}-{width}-{status}"
                manifest.append(f"{name}\t{family.__name__}\t{status}")
                q.lines.extend(f"(assert {pred})" for pred in q.goals)
                files[f"inputs/{name}.smt2"] = ("\n".join(q.lines) + "\n(check-sat)\n").encode("ascii")
    files = {"manifest.tsv": ("\n".join(manifest) + "\n").encode("ascii"), **files}
    hashes = "".join(sha256(data).hexdigest() + "\n" for data in files.values())
    if sha256(hashes.encode("ascii")).hexdigest() != digest:
        raise ValueError("the generated queries differ from the measured panel")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--bridges", action="store_true", help="use the 32 bridge cases (default: 40 variants)")
    parser.add_argument("--check", action="store_true", help="compare an existing export without writing")
    args = parser.parse_args()
    files = export(bridges=args.bridges)
    inputs = args.directory / "inputs"
    for path in inputs.glob("*.smt2"):
        if f"inputs/{path.name}" not in files:
            parser.error(f"unexpected file {path}")
    if not args.check:
        inputs.mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        path = args.directory / name
        if not args.check:
            path.write_bytes(data)
        if not path.is_file() or path.read_bytes() != data:
            parser.error(f"missing or changed file {path}")
    digest = BRIDGE_DIGEST if args.bridges else DIGEST
    print(f"{len(files) - 1} queries verified, SHA-256 {digest}")


if __name__ == "__main__":
    main()
