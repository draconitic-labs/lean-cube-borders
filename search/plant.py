from check import ed, lines, norm
from math import gcd

# Dürer’s square with first powers
A = [16, 3, 2, 13, 5, 10, 11, 8, 9, 6, 7, 12, 4, 15, 14, 1]
# Boyer’s square of squares from the Morgenstern construction
a, b, c, d, e, f, g, h = 2, 11, 5, 10, 79, 46, 86, 31
B = [
    a * f,
    d * e,
    c * e,
    b * f,
    b * h,
    c * g,
    d * g,
    a * h,
    b * g,
    c * h,
    d * h,
    a * g,
    a * e,
    d * f,
    c * f,
    b * e,
]
for k, M in enumerate([A, B], start=1):
    assert len(set(M)) == 16 and len({sum(M[i] ** k for i in L) for L in lines}) == 1
    t = {norm(*(M[i] for i in e)) for e in ed}
    with open(f"plant{k}", "w") as out:
        for x, y in sorted(t):
            print(*x, *y, file=out)
    with open(f"primitive{k}", "w") as out:
        for p, q in sorted(t):
            g = gcd(*p, *q)
            print(*(i // g for i in (*p, *q)), file=out)
