"""Exact finite checks for the clock rows, two LP examples and the trial estimates."""
from fractions import Fraction as F
from itertools import accumulate, product
from math import ceil, lcm
import json


def check_drops():
    # In Section 13.2, fix the data and vary the target clock only.
    cases = 0
    for h in range(1, 13):
        s = 2 * h
        for num in range(-5 * h, 5 * h + 1):
            signal = F(num, 5)
            c = 1 + h
            for p in (0, s):
                feasible = [
                    c - target for target in range(c + h + 1)
                    if c - target >= 1 - signal and c - target >= 1 + h - (s - p)
                ]
                expected = ceil(1 - signal) if p == 0 else 1 + h
                assert min(feasible) == expected
                cases += 1
    assert 1 - F(1, 5) < ceil(1 - F(1, 5))
    return cases


def check_scales():
    # This is a test of the scalar constraints only. The signals are samples.
    # Two steps are integral at scale 9, but no third integer step is possible.
    q = [9]
    for _ in range(2):
        quotient, remainder = divmod(q[-1], 3)
        assert remainder == 0
        q.append(quotient)
    assert q == [9, 3, 1] and q[-1] % 3 != 0
    cases = 0
    for base, j, multiple in product(range(2, 9), range(9), (1, 2, 11)):
        signals = [F((-1)**i, i + 2) for i in range(j + 1)]
        unit_q = [F(1, base**i) for i in range(2 * j + 2)]
        h = multiple * lcm(*(a.denominator for a in signals + unit_q))
        q = [h * a for a in unit_q]
        assert all(a.denominator == 1 for a in q)
        assert all(a == base * b for a, b in zip(q, q[1:]))
        drops = [1 - h * signals[i // 2] if i % 2 == 0 else 1 + h
                 for i in range(2 * j + 1)]
        assert all(a.denominator == 1 for a in drops)
        sums = list(accumulate(drops, initial=0))
        c0 = max(sums)
        assert all(c0 - a >= 0 for a in sums)
        assert all(drops[i] + drops[i + 1] >= 2 for i in range(0, 2 * j, 2))
        cases += 1
    return cases


def check_fibers():
    # Vertices of a simplex cut by a single row have support at most two.
    for i in range(1, 60):
        t = F(i, 60)
        w = (t, 1 - t)
        assert (1 - t) * w[0] == t * w[1] and sum(w) == 1
        assert min(w) == (t if i <= 30 else 1 - t)
        row = (1 - t, -t, -(1 - t))
        scores = []
        for j in (1, 2):
            first = -row[j] / (row[0] - row[j])
            scores.append(2 * first + (-1 if j == 1 else -2) * (1 - first))
        assert max(scores) == max(3 * t - 1, 0)
    return 59


def check_trials():
    cases = 0
    for e, p, registers, i in product(range(4), range(5), (8, 11, 25), range(1, 13)):
        bound = 20 + 6 * e + 6 * p + 2 * registers
        k = 19 * (28 + 3 * registers) * bound**6
        for total in (0, 2 * e + p + i):
            n = 4 + 2 * (e + 1 + p + 1 + p + 1 + 2 * i + 1 + total + registers + 1)
            assert i <= n <= bound * i
            calls = 1
            for _ in range(3):
                calls = n * calls + 2 * n + 2
            length = 2 * n * calls
            assert 6 * n**4 <= length <= 9 * n**4
            steps = 9 + sum(range(4, n)) + 2 * length + 3 * n
            assert steps <= 19 * n**4
            assert steps * (1 + 3 * (9 + registers) * n**2) <= k * i**6
            round_length = steps + 4 * k * i**6
            assert (1 - i) * round_length + length**2 >= 36 * i**8 - 5 * k * i**7
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions before running the checks.")
    print(json.dumps(dict(drop_cases=check_drops(), scaled_prefixes=check_scales(),
                          fiber_parameters=check_fibers(), trial_estimates=check_trials())))
