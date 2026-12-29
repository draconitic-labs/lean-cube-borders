"""Check the ratio search against every ordered pair of reduced ratios."""

from fractions import Fraction as F
from itertools import combinations
from sys import argv
from fill import parse


def check(keys, result, k):
    ratios = {}
    for s in open(keys):
        a, b, c, d = map(int, s.split())
        assert (
            min(a, b, c, d) > 0
            and a**k + b**k == c**k + d**k
            and len({a, b, c, d}) == 4
        )
        for u, v, p, q in [
            (min(a, b), max(a, b), min(c, d), max(c, d)),
            (min(c, d), max(c, d), min(a, b), max(a, b)),
        ]:
            ratios.setdefault(F(u, v), set()).add((F(p, v), F(q, v)))
    R = sorted(ratios)
    graph = {i: set() for i in R}
    for i, j in combinations(R, 2):
        if i / j in ratios:
            graph[i].add(j)
    cliques = {
        (i, j, t, F(1)) for i in R for j in graph[i] for t in graph[i] & graph[j]
    }
    n = len(cliques)
    for line in open(result):
        c, pairs = parse(line, k)
        x = tuple(F(i, c[-1]) for i in c)
        cliques.remove(x)
        for (u, v), lst in zip(combinations(c, 2), pairs):
            assert ratios[F(u, v)] == {(F(a, v), F(b, v)) for a, b, _ in lst}
    assert not cliques
    print(
        result,
        len(R),
        sum(map(len, graph.values())),
        n,
        "full comparison passed",
        flush=True,
    )


if __name__ == "__main__":
    check(argv[1], argv[2], int(argv[3]) if len(argv) > 3 else 3)
