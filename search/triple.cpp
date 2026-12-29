// Two independently scaled equalities determine a 3x3 semi-magic square.
// All residue screens are necessary tests only. Both missing entries are
// checked by integer arithmetic after clearing the shared denominators.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <vector>
using namespace std;
using U = uint64_t;
using W = __uint128_t;
using Count = unsigned long long;
double timer() { return double(clock()) / CLOCKS_PER_SEC; }
constexpr int P[] = {73, 97, 103, 109, 127, 139, 151};
constexpr int filters = size(P), top = P[filters - 1], words = 64;
constexpr int capacity = words * 32;
struct Entry {
  int c, a, x, y;
};
struct Key {
  unsigned char x[filters], y[filters];
};
struct Field {
  int p;
  // For a unit denominator, return the residue of the normalized power.
  // Code 0 is for a multiple of p in the denominator and skips this test.
  unsigned char value[top + 1][top + 1]{}, byval[top + 1]{};
  vector<int> residues{-1};
  bool ok[top + 1][top + 1]{};
  int power(int x, int k) { return k == 3 ? x * x * x % p : k == 2 ? x * x % p : x; }
  void init(int prime, int k) {
    p = prime;
    for (int i = 0; i < p; i++) {
      int u = power(i, k);
      if (!byval[u]) {
        byval[u] = residues.size();
        residues.push_back(u);
      }
    }
    for (int d = 1; d < p; d++) {
      int r = 1;
      while (r < p && (r * d) % p != 1) r++;
      assert(r < p);
      for (int x = 0; x < p; x++) value[d][x] = byval[power(x * r % p, k)];
    }
    for (int i = 0; i < int(residues.size()); i++)
      for (int j = 0; j < int(residues.size()); j++)
        ok[i][j] = (!i || !j || byval[(p - 1 + residues[i] + residues[j]) % p]);
  }
};
struct alignas(64) Row {
  U w[words];
};
struct Search {
  int n, k;
  vector<Entry> data;
  vector<Key> keys;
  Field fields[filters];
  vector<Row> masks[filters][2];
  Count survivors = 0, positive = 0, solutions = 0;
  Search(int n, int k) : n(n), k(k) {
    assert(n > 0 && n <= 1000000 && 1 <= k && k <= 3);
    for (int h = 0; h < filters; h++) {
      fields[h].init(P[h], k);
      for (int o = 0; o < 2; o++) masks[h][o].resize(fields[h].residues.size());
    }
  }
  W power(W x) const { return k == 3 ? x * x * x : k == 2 ? x * x : x; }
  U root(W x) const {
    U l = 0, r = U(2) * n * n + 1;
    assert(power(r) > x);
    while (l + 1 < r) {
      U b = (l + r) / 2;
      if (power(b) <= x)
        l = b;
      else
        r = b;
    }
    return power(l) == x ? l : 0;
  }
  void input() {
    int a, b, c, d, v;
    while ((v = scanf("%d%d%d%d", &a, &b, &c, &d)) == 4) {
      assert(0 < min({a, b, c, d}) && max({a, b, c, d}) <= n);
      if (a > b) swap(a, b);
      if (c > d) swap(c, d);
      assert(a < b && c < d && a != c && power(a) + power(b) == power(c) + power(d));
      if (gcd(gcd(a, b), gcd(c, d)) != 1) continue;
      data.insert(data.end(), {{a, b, c, d}, {b, a, c, d}, {c, d, a, b}, {d, c, a, b}});
    }
    assert(v == EOF);
    keys.resize(data.size());
    for (size_t i = 0; i < data.size(); i++) {
      auto [c, a, x, y] = data[i];
      for (int h = 0; h < filters; h++) {
        int p = P[h];
        keys[i].x[h] = fields[h].value[c % p][x % p];
        keys[i].y[h] = fields[h].value[c % p][y % p];
      }
    }
    Count m = data.size();
    fprintf(stderr, "identities %llu oriented %llu pairs %llu sec %.3f\n", m / 4, m,
            m * (m - 1), timer());
  }
  void check(int i, int j, bool flip) {
    survivors++;
    auto l = data[i], r = data[j];
    if (flip) swap(r.x, r.y);
    U A = U(l.a) * r.c, B = U(r.a) * l.c, C = U(l.c) * r.c;
    U D = U(r.x) * l.c, G = U(r.y) * l.c, E = U(l.x) * r.c, H = U(l.y) * r.c;
    W d = power(D) + power(E), h = power(G) + power(H), c = power(C);
    if (d <= c || h <= c) return;
    positive++;
    U I = root(d - c);
    if (!I) return;
    U F = root(h - c);
    if (!F) return;
    U t[] = {A, B, C, D, E, F, G, H, I};
    for (int p = 0; p < 9; p++)
      for (int q = 0; q < p; q++)
        if (t[p] == t[q]) return;
    W sum = power(A) + power(B) + power(C);
    U m = 0;
    for (U v : t) m = gcd(m, v);
    for (int p = 0; p < 3; p++) {
      assert(power(t[3 * p]) + power(t[3 * p + 1]) + power(t[3 * p + 2]) == sum);
      assert(power(t[p]) + power(t[p + 3]) + power(t[p + 6]) == sum);
    }
    solutions++;
    if (solutions <= 25) {
      printf("WIN");
      for (U v : t) printf(" %llu", (Count)(v / m));
      puts("");
      fflush(stdout);
    }
  }
  // Form two masks per prime. Bits 2*j and 2*j+1 represent the two
  // possible orientations of the right entry. Store a contiguous row
  // for each residue of the left entry.
  void setup(int start, int end) {
    for (int h = 0; h < filters; h++) {
      const auto &f = fields[h];
      auto &X = masks[h][0], &Y = masks[h][1];
      for (int a = 0; a < int(X.size()); a++) {
        for (int b = 0; b < words; b++) {
          U x = 0;
          for (int r = 0; r < 32; r++) {
            int j = start + 32 * b + r;
            if (j >= end) break;
            x |= U(f.ok[a][keys[j].x[h]]) << (2 * r);
            x |= U(f.ok[a][keys[j].y[h]]) << (2 * r + 1);
          }
          X[a].w[b] = x;
          constexpr U even = 0x5555555555555555ull;
          Y[a].w[b] = ((x & even) << 1) | ((x >> 1) & even);
        }
      }
    }
  }
  void run() {
    int m = data.size();
    for (int start = 0; start < m; start += capacity) {
      int end = min(m, start + capacity);
      setup(start, end);
      for (int i = 0; i < end - 1; i++) {
        Row row;
        const Key t = keys[i];
        const Row *x[filters], *y[filters];
        for (int h = 0; h < filters; h++) {
          x[h] = &masks[h][0][t.x[h]];
          y[h] = &masks[h][1][t.y[h]];
        }
        for (int b = 0; b < words; b++) {
          U r = ~U(0);
          for (int h = 0; h < filters; h++) r &= x[h]->w[b] & y[h]->w[b];
          row.w[b] = r;
        }
        for (int b = max(0, (i + 1 - start) / 32); b < words; b++) {
          for (U z = row.w[b]; z; z &= z - 1) {
            int bit = countr_zero(z);
            int j = start + b * 32 + bit / 2;
            if (i < j) check(i, j, bit % 2);
          }
        }
      }
      if (start == 0 || end == m || start % (32 * capacity) == 0)
        fprintf(stderr, "processed %d / %d survivors %llu sec %.3f\n", end, m, survivors,
                timer());
    }
    printf(
        "n %d k %d records %d pairs %llu survivors %llu positive %llu solutions %llu sec "
        "%.3f\n",
        n, k, m, Count(m) * (m - 1), survivors, positive, solutions, timer());
  }
};
int main(int argc, char **argv) {
  assert(argc >= 2);
  Search s(atoi(argv[1]), argc > 2 ? atoi(argv[2]) : 3);
  s.input();
  s.run();
}
