"""Finite path, grid and trace checks for the termination results.

The examples do not require a bound on the size of an infinite witness.
Run with the same Z3 dependency as solver_checks.py.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

import json
from solver_checks import Model, dot, plus, times


def affine(A, b, guard):
    """Transition rows are (current coefficients, next coefficients, rhs)."""
    n = len(b)
    rows = [(tuple(a), (0,)*n, c) for a, c in guard]
    for i, (a, r) in enumerate(zip(A, b)):
        for s in (1, -1):
            rows.append((tuple(-s*x for x in a), tuple(s*int(j==i) for j in range(n)), s*r))
    return rows


def loops():
    return [
        affine([[1]], [-1], [([1], 1), ([-1], -2)]),
        affine([[2,-1],[0,2]], [0,0], [([0,1],1),([1,0],0),([-1,2],0)]),
        affine([[1]], [-1], [([1], 1)]),
        affine([[2,0],[0,3]], [0,0], [([1,-1],0),([0,1],1)]),
        affine([[0,1],[7,-2]], [0,0], [([1,0],1)]),
        affine([[F(3,2)]], [0], [([1],1)]),
        affine([[1]], [0], [])
    ]


def combine(p, q, frozen):
    n, m = len(p[0][0]), len(q[0][0])
    rows = []
    for i, block in enumerate([p, q]):
        left, right = (((0,)*n, ()) if i else ((), (0,)*m))
        for a, b, c in block:
            u, v = left+a+right, left+b+right
            if frozen:
                rows.append((u+((0,-c) if i else (-c,0)), v+(0,0), 0))
            else:
                rows.append((u, v, c))
    if frozen:
        scales = affine([[1,0],[0,1]], [0,0],
                        [([1,0],0), ([0,1],0), ([1,1],1), ([-1,-1],-1)])
        rows.extend(((0,)*(n+m)+a, (0,)*(n+m)+b, c) for a,b,c in scales)
    return rows


def feasible(loop, horizon, displacement):
    """Ordinary horizon edges or displacement chain with parameter horizon."""
    m = Model()
    n = len(loop[0][0])
    edges = horizon + int(displacement)
    xx = [[m.var(f'x{i}_{j}') for j in range(n)] for i in range(edges+1)]
    for i in range(edges):
        for a,b,c in loop:
            if displacement:
                a = tuple(x+y for x,y in zip(a,b))
            rhs = 0 if displacement and i else c
            m.le(rhs, plus(dot(a, xx[i]),dot(b, xx[i+1])))
    return m.sat()


def composition_checks():
    pool = loops()
    queries = 0
    for disp, horizon in product((False,True), range(1,7)):
        truth = [feasible(p, horizon, disp) for p in pool]
        assert truth == [horizon <= (0 if disp else 2),
                         horizon <= (2 if disp else 5), not disp,
                         True, True, True, True]
        for i,j in combinations_with_replacement(range(len(pool)), 2):
            for frozen in (False,True):
                got = feasible(combine(pool[i],pool[j],frozen), horizon, disp)
                want = truth[i] or truth[j] if frozen else truth[i] and truth[j]
                assert got == want, (disp,horizon,i,j,frozen,got,want)
                queries += 1
    return {'individual_queries': len(pool)*12, 'combined_queries':queries}


def grid_checks():
    # First-scale isolation. At t=0 every finer grid has a zero fixed point.
    pairs = [(v, w) for v in range(2) for w in range(2) if v+w <= 1]
    assert {1-2*v-3*w for v,w in pairs} == {1,-1,-2}
    assert all((4*(1-2*v-3*w)) % 3 for v,w in pairs)
    for q in range(2,1025):
        s = q%2
        p = (q-3*s)//2
        assert 0 <= p and 0 <= s and p+s <= q and 2*p+3*s == q
    # Check reversals of the u equation without rounding.
    u = 0
    for _ in range(100):
        prev = 4*u - 4
        assert 4*u == prev + 4
        u = prev
    # Full integer unrolling in scaled coordinates, including the last edge.
    count = 0
    for N in [1,2,4,8,16]:
        for q in sorted(set([1,2,3,4,7,8,2**N-1,2**N,2**N+1,3*2**N])):
            m = Model(integer=True)
            ts = [m.var('t'+str(i)) for i in range(N+1)]
            xs = [m.var('x'+str(i)) for i in range(N+1)]
            for i in range(N):
                m.le(q,ts[i])
                m.le(ts[i],q*N)
                m.le(0,xs[i])
                m.le(xs[i],q)
                m.le(plus(ts[i],(1-N)*q),xs[i])
                m.eq(ts[i],plus(ts[i+1],q))
                m.eq(xs[i],times(2,xs[i+1]))
            assert m.sat() == (q % (2**N) == 0)
            count += 1
    return {'finer_grid_fixed_points':1023,'backward_integer_steps':100,
            'exact_runtime_queries':count}


def trace_checks():
    # For X^m=p with p prime, multiplication in Q[X]/(X^m-p)
    # gives the trace at each step independently of the residue formula.
    steps = 0
    for p, m in product([2,3,5],range(2,8)):
        a = [F(1,2**i) for i in range(m)]
        vals = []
        for j in range(48):
            matrix = [[F(0)]*m for _ in range(m)]
            for col in range(m):
                for i, ai in enumerate(a):
                    k = i+col
                    matrix[k%m][col] += ai * p**(k//m)
            value = sum(matrix[i][i] for i in range(m))
            index = (-j)%m
            assert value == F(m*p**((j+index)//m), 2**index) > 0
            vals.append(value)
            a = [p*a[-1], *a[:-1]]
            steps += 1
        assert all(vals[i+m] == p*vals[i] for i in range(len(vals)-m))
    # A rank-one polynomial projection with a nonconstant free filter.
    # P=(1,-z), F*b=(S b_2,b_2).  The row (1,-z) is identically zero,
    # (1,-1) on a constant sequence is zero until a small test perturbation.
    b = [1 + F(1,2**j) + F((-1)**j,4**j) for j in range(101)]
    xy = [(b[j+1],b[j]) for j in range(100)]
    tails = 0
    for j in range(4,99):
        assert xy[j][0] - xy[j+1][1] == 0
        assert xy[j][0] - xy[j][1] < 0
        assert min(xy[j]) > 0
        tails += 1
    # A smaller root and a faster conjugate. Represent a+b*sqrt(2) by (a,b).
    def step(x,sign=1):
        a,b = x
        return -a+4*sign*b, 2*sign*a-b
    x, y = (1,0), (1,0)
    for j in range(32):
        assert y == (x[0],-x[1])
        assert step(step(x)) == tuple(7*a-2*b for a,b in zip(x,step(x)))
        x,y = step(x),step(y,-1)
    return {'equal_modulus_trace_terms':steps,'free_filter_tail_tests':tails,
            'unequal_modulus_conjugate_terms':32}


def suite():
    return {**composition_checks(), **grid_checks(), **trace_checks()}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    print(json.dumps(suite(), sort_keys=True, indent=2))
