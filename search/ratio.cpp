// Four-corner test up to a bound on each *primitive* taxicab identity.
// Normalize largest corner to one. Edges of the ratio graph arise from
// multiplicative relations x*y=z between admissible ratios in (0,1).
// The largest prime in such a relation occurs in at least two ratios.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <cmath>
#include <ctime>
#include <tuple>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr U M = (U(1) << 31) - 1;
inline unsigned mul(U a, U b) {
  U c = a * b;
  c = (c & M) + (c >> 31);
  return c >= M ? c - M : c;
}
unsigned inv(unsigned a) {
  unsigned orig = a, b = 1;
  for (unsigned i = M - 2; i; i >>= 1, a = mul(a, a))
    if (i & 1) b = mul(b, a);
  assert(mul(orig, b) == 1);
  return b;
}
struct Pair {
  int p, q;
  bool operator<(Pair b) const { return U(p) * b.q < U(q) * b.p; }
  bool operator==(Pair b) const { return p == b.p && q == b.q; }
};
struct Hit {
  Pair r;
  int u, v, w;
  bool operator<(const Hit &y) const {
    return r < y.r || (r == y.r && tie(u, v, w) < tie(y.u, y.v, y.w));
  }
  bool operator==(const Hit &y) const { return r == y.r && tie(u, v, w) == tie(y.u, y.v, y.w); }
};
struct Item {
  int i;
  unsigned h, g;
};
constexpr int bits = 26;
static U filter_bits[1 << (bits - 6)];
void addbit(unsigned x) { filter_bits[(x & ((1 << bits) - 1)) >> 6] |= U(1) << (x & 63); }
bool hasbit(unsigned x) { return (filter_bits[(x & ((1 << bits) - 1)) >> 6] >> (x & 63)) & 1; }
double sec() { return double(clock()) / CLOCKS_PER_SEC; }
struct Search {
  int n, k;
  vector<Pair> data;
  vector<Hit> hits;
  vector<int> pos, hp;
  vector<vector<int>> adj;
  U scans = 0, checks = 0, relations = 0, cliques = 0;
  Search(int limit, int exp) : n(limit), k(exp), hp(n + 1, 1) {
    assert(n > 0 && n <= 2000000 && 1 <= k && k <= 3);
    for (int i = 2; i <= n; i++)
      if (hp[i] == 1)
        for (int j = i; j <= n; j += i) hp[j] = i;
  }
  U power(U a) { return k == 3 ? a * a * a : k == 2 ? a * a : a; }
  void input() {
    int a, b, c, d, ok;
    auto put = [&](int i, int j, int u, int v) {
      int g = gcd(i, j);
      hits.push_back({{i / g, j / g}, u, v, j});
    };
    while ((ok = scanf("%d%d%d%d", &a, &b, &c, &d)) == 4) {
      if (a > b) swap(a, b);
      if (c > d) swap(c, d);
      assert(0 < a && a < b && b <= n && 0 < c && c < d && d <= n && a != c &&
             power(a) + power(b) == power(c) + power(d));
      if (gcd(gcd(a, b), gcd(c, d)) > 1) continue;
      put(a, b, c, d);
      put(c, d, a, b);
    }
    assert(ok == EOF);
    sort(hits.begin(), hits.end());
    hits.erase(unique(hits.begin(), hits.end()), hits.end());
    for (int i = 0; i < (int)hits.size(); i++) {
      if (!i || !(hits[i].r == hits[i - 1].r)) {
        data.push_back(hits[i].r);
        pos.push_back(i);
      }
    }
    pos.push_back(hits.size());
    adj.resize(data.size());
    fprintf(stderr, "primitive hits %zu ratios %zu sec %.3f\n", hits.size(), data.size(),
            sec());
  }
  int find(U p, U q) {
    U g = gcd(p, q);
    p /= g;
    q /= g;
    if (q > U(n)) return -1;
    Pair z = {(int)p, (int)q};
    auto it = lower_bound(data.begin(), data.end(), z);
    if (it == data.end() || !(*it == z)) return -1;
    return it - data.begin();
  }
  void add(int x, int y, int z) {
    assert(z < x && z < y);
    adj[z].push_back(x);
    if (y != x) adj[z].push_back(y);
    relations++;
  }
  void join() {
    vector<vector<Item>> buckets(n + 1);
    for (int i = 0; i < (int)data.size(); i++) {
      auto [p, q] = data[i];
      unsigned h = mul(p, inv(q));
      addbit(h);
      buckets[max(hp[p], hp[q])].push_back({i, h, inv(h)});
    }
    U work = 0;
    int big = 0;
    for (auto &t : buckets) {
      work += (U)t.size() * (t.size() + 1) / 2;
      big = max(big, int(t.size()));
    }
    fprintf(stderr, "pairs %llu max group %d sec %.3f\n", (unsigned long long)work, big, sec());
    for (auto &t : buckets)
      for (size_t i = 0; i < t.size(); i++) {
        auto [a, ha, ia] = t[i];
        Pair u = data[a];
        for (size_t j = i; j < t.size(); j++) {
          auto [b, hb, ib] = t[j];
          scans++;
          if (hasbit(mul(ha, hb))) {
            checks++;
            int z = find(U(u.p) * data[b].p, U(u.q) * data[b].q);
            if (z >= 0) add(a, b, z);
          }
          if (i != j && hasbit(mul(ha, ib))) {
            checks++;
            int z = find(U(u.p) * data[b].q, U(u.q) * data[b].p);
            if (z >= 0) add(z, b, a);
          }
        }
      }
    assert(scans == work);
    U cnt = 0;
    for (auto &v : adj) {
      sort(v.begin(), v.end());
      v.erase(unique(v.begin(), v.end()), v.end());
      cnt += v.size();
    }
    fprintf(stderr, "tested %llu relations %llu edges %llu sec %.3f\n",
            (unsigned long long)checks, (unsigned long long)relations, (unsigned long long)cnt,
            sec());
  }
  void out(int a, int b, int c) {
    cliques++;
    int d = data.size();
    Pair x[] = {data[a], data[b], data[c], {1, 1}};
    printf("C");
    for (auto r : x) printf(" %d %d", r.p, r.q);
    for (int i = 0; i < 3; i++)
      for (int j = i + 1; j < 4; j++) {
        int k = find(U(x[i].p) * x[j].q, U(x[i].q) * x[j].p);
        assert(0 <= k && k < d);
        printf(" %d", pos[k + 1] - pos[k]);
        for (int l = pos[k]; l < pos[k + 1]; l++)
          printf(" %d %d %d", hits[l].u, hits[l].v, hits[l].w);
      }
    puts("");
  }
  void solve() {
    vector<int> seen(data.size(), -1);
    for (int a = 0; a < (int)adj.size(); a++) {
      const auto &m = adj[a];
      if (m.size() < 2) continue;
      for (int v : m) seen[v] = a;
      for (int b : m) {
        if (adj[b].size() > 20 * m.size()) {
          for (int v : m)
            if (b < v && binary_search(adj[b].begin(), adj[b].end(), v)) out(a, b, v);
        } else
          for (int v : adj[b])
            if (seen[v] == a) out(a, b, v);
      }
    }
    fprintf(stderr, "cliques %llu sec %.3f\n", (unsigned long long)cliques, sec());
  }
};
int main(int argc, char **argv) {
  assert(argc >= 2);
  Search z(atoi(argv[1]), argc > 2 ? atoi(argv[2]) : 3);
  z.input();
  z.join();
  z.solve();
}
