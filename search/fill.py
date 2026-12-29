"""Verify all fillings for the four-corner ratio search by exact integer arithmetic."""

from math import gcd, lcm
from itertools import product, combinations
from collections import Counter
from sys import argv
from check import ed, lines


def parse(line, k):
    tabs = line.split()
    assert tabs[0] == "C"
    it = iter(map(int, tabs[1:]))
    x = [(next(it), next(it)) for _ in range(4)]
    assert x[-1] == (1, 1)
    assert all(a * d < b * c for (a, b), (c, d) in zip(x, x[1:]))
    K = lcm(*(b for a, b in x))
    corners = [a * (K // b) for a, b in x]
    raw = [
        (i, j, [(next(it), next(it), next(it)) for _ in range(next(it))])
        for i, j in combinations(range(4), 2)
    ]
    assert next(it, None) is None
    scale = lcm(*(d // gcd(d, corners[j]) for i, j, seq in raw for u, v, d in seq))
    corners = [v * scale for v in corners]
    pairs = []
    for i, j, seq in raw:
        a, b = corners[i], corners[j]
        z = []
        for u, v, d in seq:
            assert b % d == 0
            r, s = u * (b // d), v * (b // d)
            assert 0 < r < s and 0 < a < b and r != a and r**k + s**k == a**k + b**k
            z.append((r, s, s**k - r**k))
        assert z and len(z) == len(set(z))
        pairs.append(z)
    return corners, pairs


def solve(c, z, k):
    # Directly check all ten lines when any reduced test passes.
    t = {pair: v for pair, v in zip(combinations(range(4), 2), z)}
    for b, e, d in [(1, 2, 3), (1, 3, 2), (2, 3, 1)]:
        idx = {0: 0, 3: b, 12: e, 15: d}
        m = [c[idx[i]] if i in idx else 0 for i in range(16)]
        for signs in product(range(2), repeat=6):
            for (i, j, u, v), s in zip(ed, signs):
                i, j = sorted((idx[i], idx[j]))
                m[u], m[v] = t[i, j][s], t[i, j][1 - s]
            if len(set(sum(m[x] ** k for x in l) for l in lines)) == 1:
                return m[:]


def check(filename, k=3, confirm=False):
    cnt = Counter()
    record = 0
    for line in open(filename):
        c, g = parse(line, k)
        cnt["corners"] += 1
        for z in product(*g):
            cnt["selections"] += 1
            row = c + [v for x, y, _ in z for v in (x, y)]
            if len(set(row)) < 16:
                continue
            cnt["distinct"] += 1
            record = max(record, max(row) // gcd(*row))
            h = []
            for i in range(3):
                a, b = z[i][2], z[5 - i][2]
                h.append({a + b, abs(a - b)})
            joins = sum(bool(h[i] & h[j]) for i, j in combinations(range(3), 2))
            cnt["links" + str(joins)] += 1
            ok = any(
                (x in h[i - 1] and y in h[i - 2]) or (y in h[i - 1] and x in h[i - 2])
                for i in range(3)
                for x, y in [tuple(h[i])]
            )
            if ok or confirm:
                v = solve(c, z, k)
                assert bool(v) == ok, (c, z, h, ok, v)
                if v:
                    cnt["win"] += 1
                    if cnt["win"] <= 2:
                        print("WIN", k, v)
    print(filename, k, dict(cnt), "largest", record, flush=True)


if __name__ == "__main__":
    check(argv[1], int(argv[2]) if len(argv) > 2 else 3, len(argv) > 3)
