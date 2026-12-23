"""Finite checks for the concise branching revision. Python 3.10+ and z3-solver."""
from itertools import product
import json
from z3 import Or, Real, Solver, Sum, sat, unsat


def real_fibres():
    # A destination has at most one outgoing edge per label. Two unrelated
    # columns test that adjacency annihilates choices at other vertices.
    cases = empty = full = 0
    for present in product((False, True), repeat=2):
        outgoing = [b for b in range(2) if present[b]]
        labels = outgoing + [0, 1]
        for bit in (0, 1):
            weights = [Real("s" + str(i)) for i in range(len(labels))]
            next_bit = Real("next_bit")
            solver = Solver()
            solver.add(Sum(weights) == 1, Sum(weights[-2:]) == 0)
            solver.add(next_bit >= 0, next_bit <= 1)
            for w, label in zip(weights, labels):
                solver.add(w >= 0, w <= (bit if label else 1 - bit))
            cases += 1
            if not present[bit]:
                assert solver.check() == unsat
                empty += 1
                continue
            # Both endpoints are feasible. Convexity gives the whole segment.
            for endpoint in (0, 1):
                assert solver.check(next_bit == endpoint) == sat
            only = outgoing.index(bit)
            assert solver.check(Or(*[w != int(i == only)
                                     for i, w in enumerate(weights)])) == unsat
            full += 1
    return dict(cases=cases, empty=empty, segments=full)


def graph_lifts():
    # For each of 4 (vertex, label) pairs, no edge or one of 2 destinations.
    # Include dead ends, self-loops and distinct labels with the same destination.
    graphs = transitions = walks = 0
    for choices in product((-1, 0, 1), repeat=4):
        edges = [(i // 2, i % 2, dst)
                 for i, dst in enumerate(choices) if dst != -1]
        graphs += 1
        def allowed(g, b, f):
            return g[2] == f[0] and b == f[1]
        for g, b in product(edges, (0, 1)):
            targets = [(f, c) for f, c in product(edges, (0, 1)) if allowed(g, b, f)]
            assert len(targets) in (0, 2)
            if targets:
                assert targets[0][0] == targets[1][0]
                assert {item[1] for item in targets} == {0, 1}
            transitions += len(targets)
        for length in range(1, 6):
            old = {path for path in product(edges, repeat=length)
                   if all(path[i][2] == path[(i+1) % length][0] for i in range(length))}
            for path in old:
                bits = [path[(i+1) % length][1] for i in range(length)]
                assert all(allowed(g, bits[i], path[(i+1) % length])
                           for i, g in enumerate(path))
            lifted = set()
            for start in product(edges, (0, 1)):
                stack = [(start, ())]
                while stack:
                    (g, b), path = stack.pop()
                    if len(path) == length:
                        if (g, b) == start:
                            lifted.add(path)
                        continue
                    for f, c in product(edges, (0, 1)):
                        if allowed(g, b, f):
                            stack.append(((f, c), path + (g,)))
            assert lifted == old
            walks += len(old)
    return dict(graphs=graphs, lifted_transitions=transitions, closed_walks=walks,
                max_length=5)


def example():
    z = Real("increment")
    for a, b in product((0, 1), repeat=2):
        solver = Solver()
        solver.add(z >= 0, z <= a, z <= b, z >= a + b - 1)
        assert solver.check() == sat and solver.check(z != a*b) == unsat
    return dict(corners=4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions.")
    print(json.dumps(dict(scope="Local and finite checks. No complexity claim is tested.",
                          example=example(), real_fibres=real_fibres(),
                          graph_lifts=graph_lifts()), indent=2))
