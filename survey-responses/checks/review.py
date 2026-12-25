"""Local algebra checks for the response notes. Run with Python 3.10+ and z3-solver.

These tests do not formalize the reductions, infinite-path arguments, or
polynomial bounds. No file or network access is needed.
"""
from fractions import Fraction
from itertools import product, combinations_with_replacement

import z3 as z


def check_valid(name, assumptions, claim):
    solver = z.SolverFor("QF_NRA")
    solver.set(timeout=20000)
    solver.add(*assumptions, z.Not(claim))
    answer = solver.check()
    if answer != z.unsat:
        raise AssertionError((name, solver.model() if answer == z.sat
                              else solver.reason_unknown()))
    print("PASS", name)


def local_obligations():
    a, b, c, d, h, u, v, t, l, r, s, w = z.Reals("a b c d h u v t l r s w")
    # The first flag is +1 at time zero. The predecessor of the -1
    # endpoint can be chosen with the same base data except c+1.
    ao, bo = a-b-1, b+1
    # u,v are the old e and flag. w is the second flag.
    # s is the old base radius and h the old first clock.
    check_valid("OP4: matching timer, clocks and flag for the midpoint",
                [a >= 0, a >= b+1, c >= 0, d >= 0, h == c+1,
                 s == 0, u == 1, v == 1, w == -v],
                z.And(ao >= 0, ao+bo == a, bo-1 == b, h >= 0,
                      h-c >= 1, d-d >= s, u >= v, u >= -v, (v+w)/2 == 0))
    # The timer must still be nonnegative at the final source.
    check_valid("OP4: timer allows N+2 edges", [h >= 1, t >= 0, t <= h+1],
                (h+2)*(h+1)/2-t*(t-1)/2 >= 0)
    # With the other coefficients eliminated the violation is uniform.
    check_valid("OP4: last drop", [a >= 1, h >= 2, h >= b+2],
                a*(1-h)+b < 1)
    # Three separate one-hot successor groups are essential. A component
    # of an integer point of a simplex is either zero or one.
    check_valid("OP10a: a middle source selects its actual edge",
                [a >= 0, b >= 0, c >= 0, a+b+c == 1, b+2*c == 1,
                 *[z.Or(x == 0, x == 1) for x in (a, b, c)]],
                z.And(a == 0, b == 1, c == 0))
    # Pair of independent unknown slopes on the two opposite signs.
    check_valid("OP10b: template forces the multiplication gate",
                [v >= 0, l <= u, u <= r, l*(-1-v) <= -u-w,
                 -u-w <= r*(-1-v)], z.And(w == u*v, l == u, r == u))
    check_valid("OP10b: converse for arbitrary template state",
                [w == u*v], u+2*t*u+t*w == u*(1+2*t+t*v))
    # Ambient source vs source of the candidate subrelation.
    check_valid("OP12: the Fibonacci restriction is recurrent and ambient-monotone",
                [u >= 1, v >= u], z.And(v >= 1, u+v >= v, v-u >= 0))
    assert 3-1 > 4-3  # The condition involving the smaller source fails.
    # Elimination of the shared continuation parameter, even if real.
    check_valid("OP14: shared parameter must equal the irrational slope offset",
                [s < 0, -a+s*(u-a)+v == 0, -a+2*s*(u-a)+v == 0],
                z.And(u == a, v == a))

    # These are identities for each scalar summand of a row, prior to
    # summing over coordinates. No diagonalizability is assumed.
    def H(rate, x, y):
        return (a+rate*b)*x+b*y

    mid = v+(r-s)*u
    check_valid("OP15: interchange two consecutive homogeneous equations", [],
                z.And(H(s, u, mid) == H(r, u, v),
                      H(r, mid, w) == H(s, v, w)+(r-s)*H(r, u, v)))
    check_valid("OP15: nest suffix groups across three different rates", [],
                z.And(H(t, u, (r-t)*u+v) == H(r, u, v),
                      H(r, (r-t)*u+v, (s-t)*v+w)
                      == (r-t)*H(r, u, v)+H(s, v, w)))
    check_valid("OP15: leading coefficient of an erased rate-one mark",
                [r == t, H(s, v, w) == 0],
                H(r, (r-t)*u+v, (s-t)*v+w) == 0)
    q, qnext = (r-1)*u+v, (s-1)*v+w
    check_valid("OP15: extract an adjacent pair of integral directions", [],
                z.And(r*q+qnext == (r-1)*(r*u+v)+(s*v+w),
                      u+q == r*u+v))


def finite_gate():
    """Check all zero-tested gate computations for small loop bounds.

    Unlike a test initialized at c=ab this enumerates incorrect gates and
    nondeterministic counts as well. Every accepted count must be unique.
    """
    count = 0
    for a, b, c in product(range(4), range(4), range(11)):
        runs = {(a, b, 0, -c): 1}
        accepted = 0
        for _ in range(4):
            new = {}
            for (o, i, j, residual), multiplicity in runs.items():
                if o == residual == 0 and 0 <= i <= 3 and j == 0:
                    accepted += multiplicity
                for move, restore in product(range(4), repeat=2):
                    if i-move or j+move-restore:
                        continue
                    obj = o-1, i-move+restore, j+move-restore, residual+move
                    new[obj] = new.get(obj, 0)+multiplicity
            runs = new
        assert accepted == int(a*b == c)
        count += 1
    print("PASS OP10a: bounded gate inputs (including negative instances)", count)


def matvec(U, x):
    return tuple(sum(a*b for a, b in zip(row, x)) for row in U)


def triangular_chains():
    """Check the bidiagonal construction with ties, zero entries and fractions."""
    count = 0
    for n in range(1, 5):
        off = [(i, j) for i in range(n) for j in range(i+1, n)]
        for diag in combinations_with_replacement([1, Fraction(3, 2), 2], n):
            rho = diag[::-1]
            for entries in product([0, 1], repeat=len(off)):
                U = [[0]*n for _ in range(n)]
                for j, a in enumerate(rho):
                    U[j][j] = a
                for (i, j), a in zip(off, entries):
                    U[i][j] = a
                for b in ([1]*n, [0]*(n-1)+[1], [1]+[0]*(n-1)):
                    qs = [tuple(b)]
                    for j in range(n):
                        q = qs[-1]
                        qnext = tuple(a-diag[j]*x for a, x in zip(matvec(U, q), q))
                        assert min(qnext) >= 0 and not any(qnext[n-j-1:])
                        qs.append(qnext)
                    coeff = [1]+[0]*(n-1)
                    target = b
                    for _ in range(n-1):
                        target = matvec(U, target)
                        coeff = [diag[j]*coeff[j]+(coeff[j-1] if j else 0)
                                 for j in range(n)]
                    assert min(coeff) > 0
                    yy = [tuple(s*x for x in q) for s, q in zip(coeff, qs)]
                    assert tuple(target) == tuple(map(sum, zip(*yy)))
                    for j, y in enumerate(yy):
                        image = [diag[j]*x for x in y]
                        if j+1 < n:
                            mu = Fraction(coeff[j], coeff[j+1])
                            image = [x+mu*t for x, t in zip(image, yy[j+1])]
                        assert tuple(image) == matvec(U, y)
                    count += 1
    print("PASS OP15: ordered triangular actions", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    local_obligations()
    finite_gate()
    triangular_chains()
