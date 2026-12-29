"""Direct three-by-three check, with no modular filters or rational scaling tricks."""

from itertools import combinations
from math import gcd, isqrt


def root(n, k):
    if k == 1:
        return n
    if k == 2:
        r = isqrt(n)
    else:
        lo = 0
        hi = 1 << ((n.bit_length() + 2) // 3)
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if mid**3 <= n:
                lo = mid
            else:
                hi = mid
        r = lo
    return r if r**k == n else 0


def check(name, k):
    records = []
    for s in open(name):
        a, b, c, d = map(int, s.split())
        assert (
            len({a, b, c, d}) == 4
            and min(a, b, c, d) > 0
            and a**k + b**k == c**k + d**k
        )
        if gcd(a, b, c, d) > 1:
            continue
        for w, y, x, z in [(a, b, c, d), (c, d, a, b)]:
            for p, q in [(w, y), (y, w)]:
                records.append((p, q, min(x, z), max(x, z)))
    ans = 0
    tested = 0
    for (l, a, e, h), (r, b, d, g) in combinations(records, 2):
        A, B, C, E, H = a * r, b * l, l * r, e * r, h * r
        s = A**k + B**k + C**k
        for D, G in [(d * l, g * l), (g * l, d * l)]:
            tested += 1
            f = s - D**k - E**k
            i = s - G**k - H**k
            if min(f, i) <= 0:
                continue
            F = root(f, k)
            I = root(i, k)
            if min(F, I) == 0:
                continue
            t = A, B, C, D, E, F, G, H, I
            assert all(sum(x**k for x in t[j::3]) == s for j in range(3))
            if len(set(t)) == 9:
                ans += 1
    lines = open("tri" + name).readlines()
    for line in lines[:-1]:
        t = list(map(int, line.split()[1:]))
        assert len(set(t)) == 9 and min(t) > 0 and gcd(*t) == 1
        sq = [x**k for x in t]
        assert (
            len(
                {sum(sq[j : j + 3]) for j in (0, 3, 6)}
                | {sum(sq[j::3]) for j in range(3)}
            )
            == 1
        )
    v = lines[-1].split()
    assert tested == int(v[v.index("pairs") + 1])
    assert ans == int(v[v.index("solutions") + 1]), (ans, v)
    print(name, k, tested, ans, "direct comparison passed", flush=True)


if __name__ == "__main__":
    for n, k in [("ts12", 1), ("ts52", 2), ("p1200", 3)]:
        check(n, k)
