"""Exact checks of the finite-sequence lemma and its use on a chain.

All small linear systems below are solved by enumerating bases over Q.
No floating-point tolerance or external solver is used.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from random import Random
import json


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def solve(rows, rhs):
    m = [[F(x) for x in r] + [F(y)] for r, y in zip(rows, rhs, strict=True)]
    for i in range(len(m)):
        k = next((j for j in range(i, len(m)) if m[j][i]), None)
        if k is None:
            return None
        m[i], m[k] = m[k], m[i]
        m[i] = [v / m[i][i] for v in m[i]]
        for j in range(len(m)):
            if j != i and m[j][i]:
                m[j] = [x - m[j][i] * y for x, y in zip(m[j], m[i])]
    return [r[-1] for r in m]


def conv(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def apply(c, seq):
    return [dot(c, seq[i:i + len(c)]) for i in range(len(seq) - len(c) + 1)]


def prefix(t):
    return all((a > 0 and b >= 0) or (a < 0 and b <= 0) or (a == b == 0)
               for a, b in zip(t, t[1:]))


def separator(w, sign):
    n = len(w[0])
    rows = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    rows += [tuple(sign * x for x in v) for v in w]
    for base in combinations(rows, n - 1):
        a = solve([[1] * n, *base], [1] + [0] * (n - 1))
        if a is not None and all(dot(a, v) >= 0 for v in rows):
            return a
    return None


def one_filter(seq, m):
    assert len(seq) == 3 * m - 2
    w = [seq[j:j+m] for j in range(2 * m - 1)]
    # Strict orthant: nonnegative weights with all signed outputs >= 1.
    for size in range(1, m + 1):
        for cols in combinations(range(len(w)), size):
            for tight in combinations(range(m), size):
                a = solve([[w[j][i] for j in cols] for i in tight], [1] * size)
                if a is None or not (all(x >= 0 for x in a) or all(x <= 0 for x in a)):
                    continue
                if not all(dot(a, [w[j][i] for j in cols]) >= 1 for i in range(m)):
                    continue
                c = [F(0)] * len(w)
                for j, x in zip(cols, a):
                    c[j] = abs(x)
                c[0] += F(1, 2 * (1 + max(map(abs, w[0]))))
                c = [x / c[0] for x in c]
                t = apply(c, seq)
                assert min(t) > 0 or max(t) < 0
                return c, 'strict'
    a, b = separator(w, 1), separator(w, -1)
    assert a is not None and b is not None
    ab = conv(a, b)
    assert apply(ab, seq) == [0] * m
    ell = next(i for i, x in enumerate(ab) if x)
    p = ab[ell:]
    v = apply(p, seq)
    assert len(v) == ell + m and not any(v[ell:])
    nz = [abs(x) for x in v if x]
    # Sufficient for the last nonzero term to dominate all prior terms.
    big = 2 + int(sum(nz) / min(nz)) if nz else 1
    c = conv([x / p[0] for x in p], [big**j for j in range(ell + 1)])
    assert prefix(apply(c, seq))
    return c, 'prefix_then_zero' if nz else 'all_zero'


def suite():
    counts = Counter()
    for m, alpha in [(2, range(-2, 3)), (3, range(-1, 2))]:
        for s in product(alpha, repeat=3*m-2):
            c, case = one_filter(s, m)
            t = apply(c, s)
            assert len(t) == m and c[0] == 1 and min(c) >= 0 and prefix(t)
            counts[case] += 1
    rng = Random(512)
    for _ in range(96):
        # Two linear observations on an initial edge and nine recession edges.
        x = [rng.randrange(-7, 8) for _ in range(3)]
        y = [[rng.randrange(-3, 4) for _ in x] for _ in range(10)]
        forms = [([rng.randrange(-2, 3) for _ in x], rng.randrange(-3, 4))
                 for _ in range(2)]
        start = x[:]
        vec = y[:]
        total = [F(1)]
        for i, m in enumerate([4, 2]):
            c, _ = one_filter([dot(forms[i][0], row) for row in vec], m)
            total = conv(total, c)
            start = [a + dot(c[1:], col[:len(c)-1]) for a, col in zip(start, zip(*vec))]
            vec = list(zip(*(apply(c, col) for col in zip(*vec))))
            for f, _ in forms[:i + 1]:
                assert prefix([dot(f, row) for row in vec])
        assert total[0] == 1 and min(total) >= 0
        assert start == [a + dot(total[1:], col[:len(total)-1]) for a, col in zip(x, zip(*y))]
        z0, z1 = vec
        assert [z0, z1] == list(zip(*(apply(total, col) for col in zip(*y))))
        bound = [F(0)] + [(dot(f, start) + b) / -dot(f, z0)
                          for f, b in forms if dot(f, z0) < 0]
        t = 1 + int(max(bound))
        source = [v + t*u for v, u in zip(start, z0)]
        disp = [v + t*u for v, u in zip(z0, z1)]
        # The new initial edge uses coefficients total + t*z*total.
        mass = [a + t*b for a, b in zip(total+[0], [0]+total)]
        assert mass[0] == 1 and min(mass) >= 0
        assert source == [a + dot(mass[1:], col[:-1]) for a, col in zip(x, zip(*y))]
        assert disp == [dot(mass, col) for col in zip(*y)]
        for f, b in forms:
            assert dot(f, source) + b < 0 or dot(f, disp) >= 0
    return {'short_sequences': sum(counts.values()), 'cases': dict(counts),
            'two_filter_chains': 96}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    print(json.dumps(suite(), sort_keys=True, indent=2))
