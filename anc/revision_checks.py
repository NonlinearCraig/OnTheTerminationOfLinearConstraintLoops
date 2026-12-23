"""Exact finite regression checks for the polynomial and graph arguments. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
import json


def transpose(x):
    return [list(r) for r in zip(*x)]


def mul(x, y):
    cols = transpose(y)
    return [[sum(a*b for a, b in zip(row, col, strict=True))
             for col in cols] for row in x]


def scale(c, m):
    return [[c*t for t in row] for row in m]


def minor(m, rows, cols):
    return [[m[i][j] for j in cols] for i in rows]


def det(m):
    return m[0][0]*m[1][1] - m[0][1]*m[1][0]


def adj(m):
    (a, b), (c, d) = m
    return [[d, -b], [-c, a]]


def projection():
    """The constructed pencils have rank two over Q(z). Some drop rank at a sample.
    All compared entries have degree at most four, so five evaluations certify
    each identity for the entire one-variable pencil. Test every row/column pair.
    """
    count = drops = 0
    for a, b, c, t, slope in product(range(-2, 3), (-1, 0, 1), (1, 3), (-1, 1), (0, 1)):
        for z in range(-2, 3):
            # P^T = V E. The first row of E is constant. The second is a pencil.
            e = [[c, 0, 0], [0, z-a, b]]
            v = [[1, 0], [z+t, 1], [slope*z+1, -2], [2*z-1, Q(1, 2)]]
            u = [[1, 0, 0, 0], [-z-t, 1, 0, 0]]
            p = transpose(mul(v, e))
            assert mul(u, transpose(p)) == e
            assert mul(u, v) == [[1, 0], [0, 1]]
            r = transpose(mul(v, u))
            assert mul(p, r) == p and mul(r, r) == r
            drops += int(z == a and b == 0)
            for rows in combinations(range(3), 2):
                for cols in combinations(range(4), 2):
                    delta = det(minor(p, rows, cols))
                    ej = minor(transpose(e), rows, range(2))
                    vi = minor(v, cols, range(2))
                    assert delta == det(ej)*det(vi)
                    pi = [[int(i == j) for j in range(3)] for i in rows]
                    zmat = scale(det(vi), mul(mul(transpose(u), adj(ej)), pi))
                    assert mul(zmat, p) == scale(delta, r)
                    count += 1
    return count, drops


def clear_denominators():
    """Check P^T via its integral pencil d P^T, with a nonconstant left inverse.

    Both factors must give the original rational equations at the end.
    The deliberately rescaled left inverse is a negative control.
    """
    checks = 0
    for d, z in product(range(2, 13), range(-2, 3)):
        # rank one, V = (1,z)^T and U = (1-z,1)
        pt = [[Q(1,d), Q(d+1,d)], [Q(z,d), Q(z*(d+1),d)]]
        integral = scale(d, pt)
        assert all(t.denominator == 1 for row in integral for t in row)
        v, u = [[1], [z]], [[1-z, 1]]
        basis = mul(u, integral)
        assert mul(v, basis) == integral
        e = scale(Q(1,d), basis)
        assert mul(v, e) == pt and mul(u, pt) == e
        assert mul(u, v) == [[1]]
        p, r = transpose(pt), transpose(mul(v, u))
        assert mul(p, r) == p and mul(r, r) == r
        wrong = scale(Q(1,d), u)
        bad_r = transpose(mul(v, wrong))
        assert mul(wrong, v) != [[1]]
        assert mul(p, bad_r) != p and mul(bad_r, bad_r) != bad_r
        checks += 1
    return checks


def bounded_graphs():
    """Compare the box-size threshold with independent transitive closure."""
    checked = 0
    for n in (1, 2, 3):
        for bits in range(1 << (n*n)):
            edges = {(i, j) for i in range(n) for j in range(n)
                     if bits >> (i*n + j) & 1}
            reach = set(edges)
            for k in range(n):
                reach |= {(i, j) for i, a in reach for b, j in reach if a == b == k}
            cycle = any(i == j for i, j in reach)
            for boxsize in (n, n+2):
                ends = set(range(n))
                for _ in range(boxsize+1):
                    ends = {j for i, j in edges if i in ends}
                assert bool(ends) == cycle
                checked += 1
    return checked


def rational_pairs():
    """Compute ratios by iteration of the two actual maps, including g=0."""
    checked = 0
    for a, b in product([Q(i, 4) for i in range(4, 17)], [Q(j, 3) for j in range(25)]):
        for g in (a, a-1):
            x, y, count = b, Q(1), 0
            while 0 <= x <= b*y and y >= 0:
                count += 1
                assert count <= 34
                x, y = g*x-y, g*y
            assert count == int(g*b)+1
            checked += 1
    return checked


def bernstein():
    """Check the averaging formula via ordinary power-basis multiplication.
    p_u(t) = t(1-t)(1 + (t-u)^2) has varying coefficients and endpoint zeros.
    """
    checked = 0
    for n in (4, 8, 15, 32):
        m = n + 4
        powers = [Q(0)]*(m+1)
        averaged = [Q(0)]*(m+1)
        for k in range(n+1):
            u = min(Q(3, 4), max(Q(1, 4), Q(k, n)))
            poly = [0, 1+u*u, -1-u*u-2*u, 1+2*u, -1]
            for i, val in enumerate(poly):
                for j in range(n-k+1):
                    powers[k+i+j] += val*comb(n, k)*(-1)**j*comb(n-k, j)
                bi = sum(poly[j]*Q(comb(i, j), comb(4, j)) for j in range(i+1))
                averaged[k+i] += bi*Q(comb(4, i)*comb(n, k), comb(m, k+i))
        for ell in range(m+1):
            exact = sum(powers[j]*Q(comb(ell, j), comb(m, j)) for j in range(ell+1))
            assert exact == averaged[ell]
            assert exact == 0 if ell in (0, m) else exact > 0
            checked += 1
    return checked


if __name__ == "__main__":
    identities, rank_drops = projection()
    result = {"cleared_denominator_samples": clear_denominators(),
              "minor_evaluations": identities, "rank_drop_samples": rank_drops,
              "bounded_graph_thresholds": bounded_graphs(),
              "rational_depth_runtime_counts": rational_pairs(),
              "averaged_coefficients": bernstein()}
    print(json.dumps(result, indent=2, sort_keys=True))

