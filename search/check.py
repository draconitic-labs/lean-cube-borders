from collections import defaultdict, Counter
from itertools import combinations, product
from sys import argv
from time import process_time

# Pairs forced by the ten line sums, numbered row by row.
ed = [
    (0, 3, 13, 14),
    (0, 12, 7, 11),
    (0, 15, 6, 9),
    (3, 12, 5, 10),
    (3, 15, 4, 8),
    (12, 15, 1, 2),
    (1, 13, 6, 10),
    (2, 14, 5, 9),
    (4, 7, 9, 10),
    (5, 6, 8, 11),
]
lines = (
    [tuple(range(4 * i, 4 * i + 4)) for i in range(4)]
    + [tuple(range(i, 16, 4)) for i in range(4)]
    + [(0, 5, 10, 15), (3, 6, 9, 12)]
)


def norm(a, b, c, d):
    return tuple(sorted([tuple(sorted([a, b])), tuple(sorted([c, d]))]))


def exact(n, power):
    seen = defaultdict(list)
    keys = set()
    for a, b in combinations(range(1, n + 1), 2):
        q = a**power + b**power
        for c, d in seen[q]:
            keys.add(norm(a, b, c, d))
        seen[q].append((a, b))
    return keys


def read(f, n, power):
    keys = set()
    for line in open(f):
        t = tuple(map(int, line.split()))
        a, b, c, d = t
        assert len(set(t)) == 4 and 0 < min(t) <= max(t) <= n
        assert a**power + b**power == c**power + d**power
        key = norm(*t)
        assert key not in keys
        keys.add(key)
    return keys


def generate(N, power):
    for x, y in exact(N, power):
        print(*x, *y)


def check(n, power, keys):
    used = defaultdict(list)
    adj = defaultdict(set)
    for x, y in keys:
        for (u, v), t in [(x, y), (y, x)]:
            used[u, v].extend([t, t[::-1]])
            adj[u].add(v)

    def big(x, y):
        return used[min(x, y), max(x, y)]

    t = Counter()
    example = None
    for a in list(adj):
        for b in adj[a]:
            m = adj[a] & adj[b]
            for c in m:
                for d in m & adj[c]:
                    t["cliques"] += 1
                    for B, C, D in [(b, c, d), (b, d, c), (c, d, b)]:
                        A = [a, 0, 0, B, 0, 0, 0, 0, 0, 0, 0, 0, C, 0, 0, D]
                        for zz in product(*(big(A[i], A[j]) for i, j, k, l in ed[:6])):
                            if zz[0][0] > zz[0][1]:
                                continue
                            for (i, j, k, l), (x, y) in zip(ed, zz):
                                A[k], A[l] = x, y
                            if len(set(A)) < 16:
                                continue
                            t["distinct"] += 1
                            p = [x**power for x in A]
                            if len(set(sum(p[i] for i in line) for line in lines)) == 1:
                                t["win"] += 1
                                if example is None:
                                    example = A[:]
    print(n, len(keys), dict(t), example, process_time(), flush=True)
    return t


if __name__ == "__main__":
    if len(argv) > 1 and argv[1] == "gen":
        generate(*map(int, argv[2:]))
    else:
        for n in [12, 40, 100, 1200]:
            s = read("p" + str(n), n, 3)
            assert s == exact(n, 3)
            print("matched", n, len(s))
        for n, k, fn in [
            (16, 1, "plant1"),
            (1000, 2, "plant2"),
            (1200, 3, "p1200"),
            (3000, 3, "p3000"),
            (20000, 3, "p20000"),
        ]:
            t = check(n, k, read(fn, n, k))
            stats = open("g" + fn).readlines()[-1].split()
            for x, y in [
                ("cliques", "cliques"),
                ("distinct", "completions"),
                ("win", "wins"),
            ]:
                assert t[x] == int(stats[stats.index(y) + 1]), (fn, t, stats)
