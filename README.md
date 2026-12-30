# Borders of magic squares of cubes

Two finite searches towards [Christian Boyer’s problems 3 and 4](http://www.multimagie.com/English/Enigmas.htm). The first asks for a 3×3 square of **distinct positive cubes** with the same sum on every row and column. The second asks for a 4×4 square with those properties and the same sum on both diagonals. Both questions remain open here.

## Bounds

A pair identity means $a^3+b^3=c^3+d^3$ with four distinct positive roots. Divide all four roots by their common gcd. Its **height** is the largest remaining root.

| Search | Bound | Result |
| --- | --- | --- |
| 3×3, two pair identities | Each identity has height at most 500,000 | No square |
| 4×4, six pair identities | Each identity has height at most 500,000 | No square |
| 4×4, twelve border cubes | Border roots at most 500,000, positive distinct entries throughout | No cube in the center |

The height restrictions are independent for the different identities. After the scales are reconciled, even a primitive square could have roots far above the stated bound. In the last row, all four center values may be arbitrary positive integers, subject to distinctness from each other and from the border.

[Lee Morgenstern’s searches](http://www.multimagie.com/English/SquaresOfCubes.htm) already exclude both ordinary problems when all roots are below a million. The 3×3 height test here tests two independent identities. Compare the four in [his scaled search](http://www.multimagie.com/English/Morgenstern21.htm). The 4×4 height test permits arbitrary corner ratios consistent with six pair identities.

Lean verifies the reductions and a separate theorem on changing powers. The finite enumerations use C++ and Python outside Lean.

## Two identities for a 3×3 square

Write the entries as

```
A  B  C
D  E  F
G  H  I
```

The [six line sums agree](CubeBorder/Three.lean) if and only if

$$
A+C=E+H,\quad B+C=D+G,\quad F=H+G-C,\quad I=E+D-C.
$$

Take two primitive identities, choosing a side and a shared root in each. Multiply the roots of each by the other’s shared root to identify $C$. This produces seven cubes. If there is any integral solution in the chosen proportions, the remaining two entries at our scale are rational cubes. They are also integers by the last two equations, hence integral cubes.

[triple.cpp](search/triple.cpp) stores four records per primitive identity. Sort the two records by interchanging the first two columns. Equal records would force $A=B$. Interchanging the last two rows puts $E<H$. There are two choices for $D,G$. For each record pair, test both missing cubes modulo 73, 97, 103, 109, 127, 139 and 151. For example, after dividing all entries by $C$, the condition on $I$ is that $E/C+D/C-1$ be a cube. A modulus for which either denominator vanishes drops out. Bit masks check many pairs simultaneously. Survivors go through positivity, exact integer roots by binary search, and a final check of distinctness and all six sums.

## Four corners of a 4×4 square

```
A  U  V  B
T  E  F  Y
W  G  H  Z
C  N  O  D
```

All six pairs of corners must have alternative representations.

$$
A+B=N+O,\qquad C+D=U+V,\qquad
A+C=Y+Z,\qquad B+D=T+W,
$$

$$
A+D=F+G,\qquad B+C=E+H.
$$

[Three equivalent tests](CubeBorder/Grid.lean) are useful.

* **All pairs.** Add the four equalities $U+N=F+H$, $V+O=E+G$, $T+Y=G+H$ and $E+F=W+Z$. [graph.cpp](search/graph.cpp) enumerates four-cliques in the graph of pairs admitting a second representation, fixes the least corner, tries the three diagonally opposite corners and checks all orientations up to jointly reversing the inner rows and inner columns.
* **Border only.** Keep just the first four identities. Put $x=U+N$, $y=T+Y$, $P=A+D$, $Q=B+C$. The square is magic exactly when $2H=x+y-P$, $E=Q-H$, $F=x-H$ and $G=y-H$. [rim.cpp](search/rim.cpp) finds the cycles on four corners by joining two paths to the same endpoint. Rotations, reflection and the joint inner reversal allow $A$ least among the corners, $B<C$ and $N<O$.
* **Differences.** Keep all six pairs. Then the remaining conditions are
  $$(U-V)+(N-O)=(F-G)+(H-E),$$
  $$(T-W)+(Y-Z)=(G-F)+(H-E).$$
  For each of the three groups of opposite pairs take the two **absolute** differences $a,b$ of the alternative entries. Reversing either pair gives two possible absolute sums $a+b$ and $|a-b|$. The two expressions on the right use both possibilities for the diagonal group, once each. Either order can be realized by choosing the diagonal orientations. The other two groups can be oriented independently to give the required signs. This gives the [test for compatible orientations](search/fill.py) over all three choices of diagonal group.

### Independent scales

For the height test, form the set $R$ of all smaller-to-larger **root** ratios on either side of a primitive identity. Divide the four corner roots by the largest. The other three must be a triangle on $R$, joining $x<y$ if $x/y$ also belongs to $R$. Conversely a triangle supplies all six ratios.

[ratio.cpp](search/ratio.cpp) uses a shortcut. In a reduced rational relation $xy=z$ the largest prime factor of all numerators and denominators occurs in at least two of the three fractions. Otherwise its valuation could not balance. Group fractions by their largest prime. Test products and quotients within each group, allowing a repeated factor. A modular screen discards some failures before exact lookup. After listing triangles, clear denominators of the four corner roots and all of their alternative pairs. Check the resulting identities again with arbitrary-precision integers. The orientations test then finishes the search.

## Changing the exponent

A separate [theorem](CubeBorder/Both.lean) holds without a size bound. If the $k$th powers of sixteen distinct nonnegative integers form a magic square, choose a different positive integer exponent $m$. Suppose the outside rows and the middle columns at power $m$ all sum to $s$. **The diagonal sums then have different absolute deviations from $s$.** In particular a fixed arrangement cannot be magic at two positive exponents. For exponents 1 and 2, [Luke Pebody and Jean-Claude Rosa](http://www.multimagie.com/English/SmallestBi.htm) proved in 2004 that no 4×4 bimagic square of distinct integers exists.

Indeed, equal diagonal sums would preserve the pair identity $A+D=F+G$. Diagonal sums adding to $2s$ would preserve $A+B=N+O$. Both are impossible. For [two pairs of distinct roots](CubeBorder/Powers.lean), assume $a<c<d$ and $a^k+b^k=c^k+d^k$. For nonnegative integers $x,y$ put $\Delta_t=y^t-x^t$. Induction gives

$$
(t+1)x\Delta_t \le t\Delta_{t+1} \le (t+1)y\Delta_t.
$$

At the next exponent the gap for $d,b$ is strictly greater than the gap for $a,c$ because $d>c$. This persists inductively. Interchanging the exponents if necessary excludes a second tie.

## Reproduction

Use Lean 4.36.0 and the pinned Mathlib revision.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker-paranoid --fresh CubeBorder
```

For the numerical tests use a recent GCC or Clang with C++20 and 128-bit integers, Python 3.11 or newer and Bash. Keep assertions enabled in both languages. Run from the repository root with new output directories.

```sh
search/run.sh small
search/run.sh full 500000 69500
```

[pairs.cpp](search/pairs.cpp) increases the modulus hint until the cube map is a permutation, checked by enumeration. For each residue of the sum and each residue of one root there is then a unique residue of the other root. Visit unordered pairs exactly once. Hash-table hits are compared using the original integer sums. The count at the end must equal $n(n-1)/2$. Each pair sum uses 64 bits. In the 3×3 search the scaled roots may be as large as $n^2$, so all power tests there use 128 bits.

The small run compares the collision list with direct enumeration up to 1,200. It checks the 4×4 counts against direct line sums and compares every edge-derived triangle and choice of alternatives with a list obtained by checking all pairs of ratios on smaller examples. It includes Dürer’s square and [Boyer’s example of Morgenstern’s construction for squares](http://www.multimagie.com/English/SquaresOfCubes.htm). The 3×3 comparison omits the modular filters and computes the final two entries from row sums.

## Counts at 500,000

The 124,999,750,000 unordered pairs gave 7,093,512 identities, of which 1,692,805 are primitive.

| Test | Enumeration | Result |
| --- | --- | --- |
| 3×3 height | 6,771,220 records. 45,849,413,517,180 comparisons including both orientations. | 680,657,236 passed the modular tests. Both missing values were positive in 424,081,941 cases. No solution. |
| 4×4 root bound | 14,117,517 edges and 3,952 four-cliques. 3,784 cliques had a distinct completion of the six pairs. | None of the 407,424 distinct arrangements satisfied even one of the four additional equations. |
| 4×4 border bound | 57,977,719 distinct border selections. 463,821,752 orientations. | 47,887,851 gave distinct positive integer entries. In all of these, every interior entry was a noncube. |
| 4×4 height | 3,385,610 directed records. 3,376,114 different ratios. 214,286 corner triangles. | 876,989 choices of alternatives. 874,275 had all entries distinct. None passed the orientation test. |

The largest reduced root encountered in the last test was 35,253,352,843,244,855,223,287,460. The pair search used modulus 69,504.
