"""Exact finite checks for the rotation and clock in the support proposition."""
from fractions import Fraction as Q
import json


def rotate(z):
    x, y = z
    return ((3*x - 4*y)/5, (4*x + 3*y)/5)


def sq(z):
    x, y = z
    return x*x + y*y


def clock_cost(z):
    return max(abs(z[0]), abs(z[1]))


def legal(z, c, w, d):
    return (rotate(z) == w and min(c, d) >= 0
            and all(c - d >= v and c - d >= -v for v in z))


def run():
    e = (Q(1), Q(0))
    powers = [e]
    for j in range(64):
        z = powers[j]
        w = rotate(z)
        assert w != e and sq(z) == sq(w) == 1
        cost = clock_cost(z)
        assert 2*cost >= 1
        assert legal(z, Q(64-j), w, Q(63-j))
        assert legal(z, cost, w, Q(0))
        assert not legal(z, cost/2, w, Q(0))
        powers.append(w)

    pairs = 0
    for m in range(1, 13):
        # The square of the contraction factor needs no radicals.
        bound = max((1 + powers[r][0])/2 for r in range(1, m+1))
        assert 0 <= bound < 1
        start = (Q(-2, 7), Q(4, 5))
        assert 0 < sq(start) <= 1
        block = [(start, Q(m+1))]
        for _ in range(m):
            z, c = block[-1]
            w, d = rotate(z), c-1
            assert legal(z, c, w, d)
            block.append((w, d))
        for i, (u, c) in enumerate(block):
            for j in range(i+1, m+1):
                v, d = block[j]
                z = ((u[0]+v[0])/2, (u[1]+v[1])/2)
                t = (c+d)/2
                assert t >= 1
                assert sq(z) == sq(start)*(1+powers[j-i][0])/2
                assert sq(z) <= bound*sq(start) < sq(start)
                assert legal(z, t, rotate(z), t-clock_cost(z))
                pairs += 1
    return {"unit_circle_steps": len(powers)-1, "block_sizes": 12,
            "midpoint_pairs": pairs}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
