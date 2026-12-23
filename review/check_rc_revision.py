"""Finite regressions for the revised integer-termination section and Appendix B.

The appendix test borrows ONLY the independent referee's base graph and its
nonbudget rows. The four-clock tests below implement the table separately.
No bounded check proves the reduction.
"""
from itertools import product
import json
import check_rc3_hostile as base


def appendix_cycle():
    # Rows are indexed by (source, target) as one flattened vector.
    graph = base.graph([])
    arcs, d, old = base.compile_rows(graph)
    assert len(old) == 610 and len(arcs) == 135
    rows = old[:-54]  # remove BOTH blocks of 27 upper bounds
    assert all(len(choices) <= 2 for choices in graph.values())
    wait = [arcs.index((q, q, base.NOP)) for q in ('P', 'Q')]
    turn = arcs.index(('Q', 'P', base.NOP))
    nonnegative = [0, 1, 2, *range(6, 13)]
    for j, k in enumerate(wait):
        u = 13+j
        # U' - U + 3S(X) + 3S(X') - 3*s_wait = -1
        eq = {d+u: 1, u: -1, 15+k: -3}
        for i in nonnegative:
            eq[i] = eq[d+i] = 3
        rows += [(eq, -1), ({i: -w for i, w in eq.items()}, 1)]
    assert max(abs(w) for a, _ in rows for w in a.values()) == 3
    assert max(abs(h) for _, h in rows) == 1
    start, goal = ('P', base.ZERO), ('Q', base.ZERO)
    prev = {start: None}
    queue = [start]
    for node, x in queue:
        if (node, x) == goal:
            break
        for dest, delta in graph[node]:
            y = base.move(x, delta)
            if base.admissible(y) and (dest, y) not in prev:
                prev[dest, y] = ((node, x), arcs.index((node, dest, delta)))
                queue.append((dest, y))
    core, u = [], goal
    while u != start:
        u, k = prev[u]
        core.append(k)
    core.reverse()
    assert len(core) == 93
    weight = lambda x: sum(x[i] for i in nonnegative)
    cost, x = 0, base.ZERO
    for i in core+[turn]:
        y = base.move(x, arcs[i][2])
        cost += 1+3*weight(x)+3*weight(y)
        x = y
    assert x == base.ZERO
    # From (0,2C), wait C at P, pay C-1 on the core, wait C at Q, pay 1.
    ids = [wait[0]]*cost + core + [wait[1]]*cost + [turn]
    U = (0, 2*cost)
    x = base.ZERO
    selector = [tuple(int(i == j) for j in range(len(arcs))) for i in range(len(arcs))]
    first = x + U + selector[ids[0]]
    src = first
    # Each run of identical waits has fixed X and selector and affine U.
    # Check the first/last of every interval of identical ordered edge pairs.
    checked = 0
    for t, i in enumerate(ids):
        nxt = ids[(t+1) % len(ids)]
        y = base.move(x, arcs[i][2])
        U = tuple(u-1-3*(weight(x)+weight(y))+3*(i == k)
                  for u, k in zip(U, wait))
        dst = y + U + selector[nxt]
        if not (t > 0 and ids[t-1] == i == nxt == ids[(t+2) % len(ids)]
                and i in wait):
            z = src+dst
            for row, h in rows:
                assert sum(z[k]*a for k, a in row.items()) >= h
            checked += 1
        x, src = y, dst
    assert src == first
    return dict(dimension=d, rows=len(rows), nonwaiting=len(core)+1, waits_each=cost,
                period=len(ids), checked_transitions=checked, checked_rows=checked*len(rows),
                wait_interiors="affine interpolation with fixed ordered selector pair")


def H(m, j=0):
    return (m*m + 2*m*j-2*j*j, m-2*j)


def initial(n, a, b):
    return [H(n, n), H(n+a, a), H(a+2*b), (0, 0)]


def slot(n, flags, state, quotas, keep=4, steps=None):
    # Use roles in order, rotate once at the end. A three-step tail is always present.
    a, b, c = flags
    m = n if steps is None else steps
    assert m >= 4
    q, r = quotas
    for left in range(m, 0, -1):
        accel = [1, -2, -2 if left <= b else 1, int(left <= b+2*c)]
        accel[keep:] = [0]*(4-keep)
        state = [(x+2*v+u, v+u) for (x,v),u in zip(state,accel)]
        q -= 1
        if keep != 1:
            r += 1+a*(left == 1)
        assert q >= 0 and r >= 0 and all(x >= abs(v) for x,v in state)
    return state[1:] + state[:1], (r,q)


def bridge():
    count = starts = endings = hostile = 0
    for n in range(4, 69):
        for a,b,c in product((0,1), repeat=3):
            st, q = slot(n, (a,b,c), initial(n,a,b), (n,0))
            assert (st,q) == (initial(n+a,b,c), (n+a,0))
            count += 1
        st, q = slot(n, (1,1,0), initial(n,1,1), (n,0))
        st, q = slot(n+1, (1,0,0), st, q)
        assert (st,q) == (initial(n+2,0,0), (n+2,0))
        starts += 1
        for delta in (0,1):
            st, q = initial(n,delta,delta), (n,0)
            for j in range(3):
                st, q = slot(n+j*delta, (delta,)*3, st, q, 3-j)
            assert st == [(0,0)]*4 and q == (0,0)
            endings += 1
        for early in range(4,n):
            x, v = H(n,n)
            for j in range(n):
                # Grant the strongest possible acceleration after the first omitted step.
                u = int(j != early)
                x, v = x+2*v+u, v+u
                if j+1 < n:
                    assert v < 0
            assert x == 1-2*(n-early) < 0
            hostile += 1
    return dict(slots=count, bridge_pairs=starts, draining_triples=endings, early_cases=hostile)


def parameter():
    cases = accepted = 0
    for p,d in product(range(65),repeat=2):
        for j in range(d+1):
            cases += 1
            ok = (d <= p and (d-j)-j <= -p)
            assert ok == (p == d == j)
            accepted += ok
    return dict(cases=cases, accepted=accepted)


def D3(n):
    # Successful calls expand into primitive constant-capacity operations.
    counters = [0]*3
    def run(k):
        if k == 0:
            return 1
        i = k-1
        assert counters[i] == 0
        pairs = 0
        while counters[i] < n:
            counters[i] += 1
            pairs += 1+run(k-1)
        assert n-counters[i] == 0
        pairs += 1
        while counters[i]:
            counters[i] -= 1
            pairs += 1
        assert counters[i] == 0
        return pairs+1
    result = 2*n*run(3)
    assert counters == [0,0,0]
    assert result == 2*n*(3*n**3+4*n**2+4*n+2)
    return result


def pulse():
    tested = []
    for n in (4, 5, 6, 12, 16, 20, 32):
        T = D3(n)
        for b0 in (0, -7):
            b, z, low, length = b0, 0, 0, 0
            for a,m in [(0, 52),(1,T),(-1,T),(0,3*n+13),(-1,1)]:
                for _ in range(m):
                    z += b
                    b += a
                    low = min(low,z)
                length += m
            assert (b,z) == (b0-1,b0*length+T*T) and low >= -abs(b0)*length
        tested.append((n,T))
    # An invalid terminal suffix can change the area. Start from an intended
    # steady slot at the final restoration of the second D3 zero test.
    for n in range(32, 101, 2):
        d = n-4
        st, q = slot(n, (0,0,0), initial(n,0,0), (n,0), steps=4)
        for j in range(3):
            st, q = slot(n, (0,0,0), st, q, 3-j, 4)
        st = [(x+2*v,v) for x,v in st]  # Q -> P
        assert all(x >= abs(v) for x,v in st)
        assert st[0] == (d*d-26*d,-d) and st[1] == (n*n+34*n-152,d)
        T = 2*n*(3*n**3+4*n**2+4*n+2)
        # Right before the second call ends, d negative accelerations are lost.
        z = T*T - d*(d+1)//2 + 13*d
        assert z == T*T+d*(25-d)//2 < T*T and d-1 != -1
    return dict(lengths=tested, baselines=[0,-7], illegal_suffixes=35)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print(json.dumps(dict(appendix=appendix_cycle(), bridge=bridge(), parameter=parameter(),
                          pulse=pulse()), indent=2))
