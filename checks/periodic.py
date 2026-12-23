"""Read-only stress checks of the integer one-successor boundary. Python 3.10+.

Print JSON. No original note, manuscript or earlier result is updated.
All arithmetic uses integers, even the rotation and periodic forced examples.
"""
from itertools import product
from math import isqrt
import json


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def matvec(a, v):
    return tuple(sum(x*y for x, y in zip(row, v)) for row in a)


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def add(a, b, factor=1):
    return [[x+factor*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def periodic_height():
    # B=(3+4i)/5. On one lap round min(j,s-j) B^j to a Gaussian integer.
    # Every e_j has denominator dividing 5 and norm <= 1+sqrt(2).
    records = []
    for s in (8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
        a, b, d = 1, 0, 1
        x = y = 0
        maxe2 = maxy2 = 0
        for j in range(1, s+1):
            a, b, d = 3*a-4*b, 4*a+3*b, 5*d
            r = min(j, s-j)
            u, v = ((2*r*c+d)//(2*d) for c in (a,b))
            e2 = (5*u-3*x+4*y)**2 + (5*v-4*x-3*y)**2
            maxe2 = max(maxe2, e2)
            maxy2 = max(maxy2, u*u+v*v)
            x, y = u, v
        assert x == y == 0 and maxe2 <= 145 and maxy2 >= (s//2-1)**2
        # B^s-I is invertible over R. The trace 6/5 prevents finite order.
        assert (a-d)**2 + b*b > 0
        records.append({"s":s, "max_squared_norm_5e":maxe2,
                        "peak_norm_floor":isqrt(maxy2)})
    return records


def hidden_denominator():
    # x'=2x+d_i, d_(s-1)=1, otherwise 0. Periodic x0=-1/(2^s-1).
    # With guard x>=0, y>=0 the real periodic point is irrelevant,
    # and zero starts an increasing integer trajectory. Requiring x=0 fails.
    records = []
    for s in (2, 3, 7, 31, 127, 1024, 4096, 16384):
        den = (1 << s)-1
        numerator = -1
        integral_start = 0
        for t in range(s):
            offset = int(t == s-1)
            numerator = 2*numerator + den*offset
            integral_start = 2*integral_start + offset
        assert numerator == -1 and integral_start == 1
        assert den.bit_length() == s and den > 1
        records.append((s.bit_length(),den.bit_length()))
    return records


def spectral_kernels():
    # f=X^2-5X+5 has two unequal expanding roots. J has two size-2 blocks.
    # For output H=e_2 and the candidate top degree 0, the condition (5)
    # kills precisely the last two coordinates via the k=1 equation.
    j = [[0,-5,1,0],[1,5,0,1],[0,0,0,-5],[0,0,1,5]]
    f = add(add(matmul(j,j), j, -5), eye(4), 5)
    assert matmul(f,f) == [[0]*4 for _ in range(4)] and any(map(any,f))
    rows = []
    power = eye(4)
    for _ in range(4):
        rows.append(matmul(power,f)[1])
        power = matmul(power,j)
    assert all(r[:2] == [0,0] for r in rows)
    determinant = rows[0][2]*rows[1][3]-rows[1][2]*rows[0][3]
    assert determinant != 0
    for z in product(range(-4,5),repeat=4):
        assert (not any(matvec(rows,z))) == (z[2:] == (0,0))
    # A degree-four integral example with a non-torsion unit-circle pair.
    # Multiplication by X on the recurrence state for X^4-X^3-X^2-X+1.
    b = [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,1,1]]
    p = [eye(4)]
    for _ in range(4):
        p.append(matmul(p[-1],b))
    assert [m[0] for m in p[:4]] == eye(4)
    assert add(add(add(add(p[4],p[3],-1),p[2],-1),p[1],-1),p[0]) == [[0]*4 for _ in range(4)]
    # Mod 2: no linear root and not divisible by the only irreducible quadratic.
    # At a primitive cube root rho, 1+rho+...+rho^4=1+rho != 0.
    assert sum(1 for i in range(5) if i%3 == 0)%2 == 0
    assert sum(1 for i in range(5) if i%3 == 2)%2 == 1
    # Exact det(B^s-I) never vanishes for the tested lengths.
    def det(m):
        if len(m)==1:
            return m[0][0]
        return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in m[1:]])
                   for j,x in enumerate(m[0]))
    power = eye(4)
    for _ in range(256):
        power = matmul(b,power)
        assert det(add(power,eye(4),-1)) != 0
    return dict(jordan_constraints=rows,independent_minor=determinant,
                jordan_grid=9**4,quartic_periods=256)


def label_and_guard_pitfalls():
    # v=0, (u',v')=(0,u): one-step projection v is insufficient.
    targets = set()
    for u in range(-32,33):
        src = (u,0)
        nxt = (0,u)
        assert src[1] == 0 and (nxt[1] == 0) == (u == 0)
        targets.add(nxt[1])
    assert len(targets) == 65
    # A self-loop on the label of x'=x-1, x>=0 has no infinite lift.
    for initial in range(33):
        assert initial-(initial+1) < 0
    # The expanding mode -2 can pay for alternating left sides only.
    alternating = [(-2)**t for t in range(128)]
    assert all((-1)**t*v >= 1 for t,v in enumerate(alternating))
    assert not all(v >= 1 for v in alternating)
    # A naïve short-point test that also insists on satisfying the expanding
    # guards at t=0 would reject this candidate. A fixed lattice shift repairs it.
    a,b,c = 1,0,1
    for t in range(192):
        assert a*a+b*b == c*c and 2*c-abs(a) >= c
        a,b,c = 3*a-4*b,4*a+3*b,5*c
    return dict(one_label_target_count=len(targets),finite_countdowns=33,
                alternating_left_steps=128,positive_shift_steps=192)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    print(json.dumps({"scope":"Exact finite stress checks. See Section 14 and Appendix C for the proofs.",
                      "rotation":periodic_height(),"period_bits_vs_denominator_bits":hidden_denominator(),
                      "conjugates_and_jordan":spectral_kernels(),
                      "pitfalls":label_and_guard_pitfalls()},indent=2))
