from itertools import combinations, product
from collections import defaultdict, Counter
from math import isqrt
from check import lines


def exact(x, k):
    if k == 1:
        return True
    if k == 2:
        return isqrt(x) ** 2 == x
    y = round(x ** (1 / 3))
    return y**3 == x


def check(fn, k):
    tbl = defaultdict(list)
    ngb = defaultdict(set)
    for line in open(fn):
        a, b, c, d = map(int, line.split())
        for u, v, r, s in [(a, b, c, d), (c, d, a, b)]:
            tbl[u, v].append((r, s))
            tbl[v, u].append((r, s))
            ngb[u].add(v)
            ngb[v].add(u)
    z = Counter()
    # Direct list intersections at both neighbors of the least corner.
    for a, g in ngb.items():
        for b, c in combinations(sorted(i for i in g if i > a), 2):
            for d in ngb[b] & ngb[c]:
                if d <= a:
                    continue
                for NO, UV, TW, YZ in product(
                    tbl[a, b], tbl[c, d], tbl[b, d], tbl[a, c]
                ):
                    z["cycle"] += 1
                    if len({a, b, c, d, *NO, *UV, *TW, *YZ}) < 12:
                        continue
                    z["rim"] += 1
                    v0, v3, v12, v15, n, o = map(
                        lambda x: x**k, (a, b, c, d, *sorted(NO))
                    )
                    s = v0 + v3 + v12 + v15
                    for (j, l), (r, e), (q, h) in product(
                        *[(v, v[::-1]) for v in (UV, TW, YZ)]
                    ):
                        v = [
                            v0,
                            j**k,
                            l**k,
                            v3,
                            r**k,
                            0,
                            0,
                            q**k,
                            e**k,
                            0,
                            0,
                            h**k,
                            v12,
                            n,
                            o,
                            v15,
                        ]
                        # Derive E directly from row 2, column 2 and the antidiagonal.
                        w = (s - v[4] - v[7]) + (s - v[1] - v[13]) - (s - v3 - v12)
                        if w % 2:
                            continue
                        v[5] = w // 2
                        for i, x, y in [(6, 4, 7), (9, 1, 13), (10, 0, 15)]:
                            v[i] = s - v[x] - v[y] - v[5]
                        assert all(sum(v[x] for x in L) == s for L in lines)
                        if min(v) > 0 and len(set(v)) == 16:
                            z["valid"] += 1
                            z[sum(exact(v[i], k) for i in (5, 6, 9, 10))] += 1
    v = open("rim" + fn).readlines()[-1].split()
    assert [z[i] for i in ("cycle", "rim", "valid")] == [
        int(v[v.index(i) + 1]) for i in ("cycles", "rims", "valid")
    ]
    assert [z[i] for i in range(5)] == list(map(int, v[-7:-2]))
    print(fn, dict(z))


if __name__ == "__main__":
    for fn, k in [("plant1", 1), ("plant2", 2), ("p3000", 3)]:
        check(fn, k)
