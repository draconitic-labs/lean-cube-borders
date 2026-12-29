// A complete search with only the twelve *border* roots bounded.
// Input contains all pair-sum collisions at that bound, once each.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <vector>
using namespace std;
using I = long long;
using Count = unsigned long long;
struct Arc {
  int a, b, x, y;
  bool operator<(const Arc& u) const { return a == u.a ? b < u.b : a < u.a; }
};
struct Path {
  int i, j, next;
};
double secs() { return double(clock()) / CLOCKS_PER_SEC; }
struct Search {
  int n, k;
  vector<Arc> arcs;
  vector<int> pos, head;
  vector<Path> paths;
  vector<I> p;
  Count seen = 0, rims = 0, complete = 0, valid = 0, tally[5]{};
  Count totalpaths = 0;
  size_t peak = 0;
  static constexpr int M = 63 * 13 * 19;
  bool hit[M]{};
  I power(I a) const { return k == 3 ? a * a * a : k == 2 ? a * a : a; }
  Search(int n, int k, size_t m) : n(n), k(k), pos(n + 2), head(n + 1, -1), p(n + 1) {
    assert(0 < n && n <= 1000000 && 1 <= k && k <= 3);
    for (int i = 1; i <= n; i++) p[i] = power(i);
    for (int i = 0; i < M; i++) hit[power(i) % M] = true;
    arcs.reserve(4 * m);
  }
  void read() {
    int a, b, c, d, v;
    auto add = [&](int u, int w, int x, int y) {
      arcs.push_back({u, w, x, y});
      pos[u + 1]++;
    };
    while ((v = scanf("%d%d%d%d", &a, &b, &c, &d)) == 4) {
      assert(0 < min({a, b, c, d}) && max({a, b, c, d}) <= n);
      if (a > b) swap(a, b);
      if (c > d) swap(c, d);
      assert(a < b && c < d && a != c && p[a] + p[b] == p[c] + p[d]);
      add(a, b, c, d);
      add(b, a, c, d);
      add(c, d, a, b);
      add(d, c, a, b);
    }
    assert(v == EOF);
    sort(arcs.begin(), arcs.end());
    partial_sum(pos.begin(), pos.end(), pos.begin());
    fprintf(stderr, "arcs %zu sec %.3f\n", arcs.size(), secs());
  }
  bool ispower(I a) const {
    if (!hit[a % M]) return false;
    I b = k == 3 ? llround(cbrt(double(a))) : k == 2 ? llround(sqrt(double(a))) : a;
    // Verify by exact arithmetic. Even if libm returns an inexact root,
    // walk until it is bracketed by two successive powers.
    while (power(b) > a) --b;
    while (power(b) < a) ++b;
    return power(b) == a;
  }
  static bool different(const I* p, int n) {
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++)
        if (p[i] == p[j]) return false;
    return true;
  }
  void check(I* t, int a, int b, int c, int d) {
    // A U V B    x = U+N = F+H    P = A+D = F+G
    // T E F Y    y = T+Y = G+H    Q = B+C = E+H
    // W G H Z
    // C N O D
    I x = t[1] + t[13], y = t[4] + t[7], P = t[0] + t[15], Q = t[3] + t[12];
    complete++;
    if ((x + y - P) % 2) return;
    t[10] = (x + y - P) / 2;
    t[5] = Q - t[10];
    t[6] = x - t[10];
    t[9] = y - t[10];
    if (min({t[5], t[6], t[9], t[10]}) <= 0) return;
    for (int i : {5, 6, 9, 10})
      for (int j = 0; j < 16; j++)
        if (i != j && t[i] == t[j]) return;
    valid++;
    int count = 0;
    for (int i : {5, 6, 9, 10}) count += ispower(t[i]);
    tally[count]++;
    if (count || valid <= 50) {
      I s = P + Q;
      for (int i = 0; i < 4; i++) {
        I row = 0, col = 0;
        for (int j = 0; j < 4; j++) {
          row += t[4 * i + j];
          col += t[4 * j + i];
        }
        assert(row == s && col == s);
      }
      assert(t[0] + t[5] + t[10] + t[15] == s && t[3] + t[6] + t[9] + t[12] == s);
    }
    if (count && tally[count] <= 10) {
      printf("powers %d corners %d %d %d %d values", 12 + count, a, b, c, d);
      for (int i = 0; i < 16; i++) printf(" %lld", t[i]);
      puts("");
      fflush(stdout);
    }
  }
  void visit(const Arc& ab, const Arc& bd, const Arc& ac, const Arc& cd) {
    seen++;
    int a = ab.a, b = ab.b, c = ac.b, d = cd.b;
    I roots[] = {a, b, c, d, ab.x, ab.y, ac.x, ac.y, bd.x, bd.y, cd.x, cd.y};
    if (!different(roots, 12)) return;
    rims++;
    // Interchanging the inner two rows AND columns reverses the four
    // border pairs. Hence the bottom two roots N,O can be kept sorted.
    I t[] = {p[a],    p[cd.x], p[cd.y], p[b],    p[bd.x], 0,       0,       p[ac.x],
             p[bd.y], 0,       0,       p[ac.y], p[c],    p[ab.x], p[ab.y], p[d]};
    for (int i = 0; i < 2; i++) {
      for (int j = 0; j < 2; j++) {
        for (int l = 0; l < 2; l++) {
          check(t, a, b, c, d);
          swap(t[1], t[2]);
        }
        swap(t[4], t[8]);
      }
      swap(t[7], t[11]);
    }
  }
  void run() {
    // a is the least corner, b<c by transposition. Pair paths to d.
    for (int a = 1; a <= n; a++) {
      paths.clear();
      for (int i = pos[a]; i < pos[a + 1]; i++) {
        int c = arcs[i].b;
        if (c <= a) continue;
        for (int j = pos[c]; j < pos[c + 1]; j++) {
          int d = arcs[j].b;
          if (d <= a) continue;
          for (int h = head[d]; h != -1; h = paths[h].next) {
            auto [l, r, t] = paths[h];
            if (arcs[l].b < c) visit(arcs[l], arcs[r], arcs[i], arcs[j]);
          }
          paths.push_back({i, j, head[d]});
          head[d] = int(paths.size()) - 1;
        }
      }
      totalpaths += paths.size();
      peak = max(peak, paths.size());
      for (auto q : paths) head[arcs[q.j].b] = -1;
      if (a % 50000 == 0)
        fprintf(stderr, "a %d paths %llu cycles %llu rim %llu valid %llu sec %.3f\n", a,
                totalpaths, seen, rims, valid, secs());
    }
    printf(
        "n %d power %d paths %llu peak %zu cycles %llu rims %llu fillings %llu valid %llu "
        "extras",
        n, k, totalpaths, peak, seen, rims, complete, valid);
    for (auto x : tally) printf(" %llu", x);
    printf(" sec %.3f\n", secs());
  }
};
int main(int argc, char** argv) {
  assert(argc == 4);
  Search z(atoi(argv[1]), atoi(argv[2]), strtoull(argv[3], nullptr, 10));
  z.read();
  z.run();
}
