// Complete 4-square test on the pair-sum collision graph.
// Input: a b c d, recording a^k+b^k=c^k+d^k with distinct indices.
// Rows and columns are numbered starting at 0.
#include <algorithm>
#include <array>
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
struct Edge {
  int x, y, u, v;
  bool operator<(const Edge &t) const {
    return x != t.x ? x < t.x : y != t.y ? y < t.y : u != t.u ? u < t.u : v < t.v;
  }
  bool same(const Edge &t) const { return x == t.x && y == t.y; }
};
struct Link {
  int y, start, end;
};
constexpr int E[10][4] = {{0, 3, 13, 14}, {0, 12, 7, 11}, {0, 15, 6, 9},  {3, 12, 5, 10},
                          {3, 15, 4, 8},  {12, 15, 1, 2}, {1, 13, 6, 10}, {2, 14, 5, 9},
                          {4, 7, 9, 10},  {5, 6, 8, 11}};
struct Check {
  int n, p;
  vector<U> pow;
  vector<Edge> pairs;
  vector<int> offset, mark;
  vector<Link> graph;
  long long cliques = 0, distinct = 0, extras[5] = {}, edges = 0, uniqueCorner = 0, win = 0,
            inc = 0;
  int board[16]{};
  Check(int N, int k) : n(N), p(k), pow(n + 1, 1), offset(n + 2), mark(n + 1) {
    assert(n > 0 && n <= 2000000 && p >= 1 && p <= 3);
    for (int i = 1; i <= n; i++)
      for (int j = 0; j < p; j++) pow[i] *= i;
  }
  void read() {
    int a, b, c, d, ok;
    while ((ok = scanf("%d %d %d %d", &a, &b, &c, &d)) == 4) {
      if (a > b) swap(a, b);
      if (c > d) swap(c, d);
      assert(a > 0 && a < b && b <= n && c > 0 && c < d && d <= n && a != c);
      assert(pow[a] + pow[b] == pow[c] + pow[d]);
      pairs.push_back({a, b, c, d});
      pairs.push_back({c, d, a, b});
    }
    assert(ok == EOF);
    sort(pairs.begin(), pairs.end());
    int len = pairs.size();
    for (int i = 0; i < len;) {
      int j = i + 1;
      while (j < len && pairs[j].same(pairs[i])) {
        assert(pairs[j - 1] < pairs[j]);
        j++;
      }
      graph.push_back({pairs[i].y, i, j});
      offset[pairs[i].x + 1]++;
      i = j;
    }
    partial_sum(offset.begin(), offset.end(), offset.begin());
    edges = graph.size();
    assert(offset.back() == edges);
    fprintf(stderr, "input %zu edges %lld secs %.3f\n", pairs.size() / 2, edges,
            double(clock()) / CLOCKS_PER_SEC);
  }
  bool eq(int k) const {
    auto &r = E[k];
    return pow[board[r[0]]] + pow[board[r[1]]] == pow[board[r[2]]] + pow[board[r[3]]];
  }
  void test() {
    distinct++;
    int good = 0;
    for (int h = 6; h < 10; h++) good += eq(h);
    extras[good]++;
    if (good < 4) return;
    W sum = 0, diag = 0, anti = 0;
    for (int i = 0; i < 4; i++) {
      W s = 0, t = 0;
      for (int j = 0; j < 4; j++) {
        s += pow[board[4 * i + j]];
        t += pow[board[i + 4 * j]];
      }
      diag += pow[board[5 * i]];
      anti += pow[board[3 + 3 * i]];
      if (!i) sum = s;
      assert(sum == s && sum == t);
    }
    assert(sum == diag && sum == anti);
    win++;
    if (win <= 10) {
      printf("WIN");
      for (int x : board) printf(" %d", x);
      puts("");
      fflush(stdout);
    }
  }
  // Enumerate both ways to put the second representation on its two cells.
  // The simultaneous reversal of just the two middle rows and columns
  // preserves the corners and interchanges cells 13 and 14.
  void fill(int k) {
    if (k == 6) {
      test();
      return;
    }
    auto &r = E[k];
    int a = board[r[0]], b = board[r[1]];
    if (a > b) swap(a, b);
    auto lo = graph.begin() + offset[a], hi = graph.begin() + offset[a + 1];
    auto e = lower_bound(lo, hi, b, [](Link x, int t) { return x.y < t; });
    assert(e < hi && e->y == b);
    for (int j = e->start; j < e->end; j++) {
      auto [x, y, u, v] = pairs[j];
      if (mark[u] || mark[v]) continue;
      mark[u] = mark[v] = 1;
      board[r[2]] = u;
      board[r[3]] = v;
      fill(k + 1);
      if (k) {
        board[r[2]] = v;
        board[r[3]] = u;
        fill(k + 1);
      }
      mark[u] = mark[v] = 0;
    }
  }
  void fix(int a, int b, int c, int d) {
    cliques++;
    int g = gcd(gcd(a, b), gcd(c, d));
    if (g == 1) uniqueCorner++;
    mark[a] = mark[b] = mark[c] = mark[d] = 1;
    board[0] = a;
    long long before = distinct;
    board[3] = b;
    board[12] = c;
    board[15] = d;
    fill(0);
    board[3] = b;
    board[12] = d;
    board[15] = c;
    fill(0);
    board[3] = c;
    board[12] = d;
    board[15] = b;
    fill(0);
    if (distinct != before) inc++;
    if (g == 1) printf("primitive %d %d %d %d %lld\n", a, b, c, d, distinct - before);
    mark[a] = mark[b] = mark[c] = mark[d] = 0;
  }
  void solve() {
    // Store only larger neighbors. Intersect the first two lists, then
    // test each candidate third vertex for an edge to a fourth.
    vector<int> common;
    for (int a = 1; a <= n; a++) {
      for (int i = offset[a]; i + 2 < offset[a + 1]; i++) {
        int b = graph[i].y;
        common.clear();
        for (int l = i + 1, r = offset[b]; l < offset[a + 1] && r < offset[b + 1];) {
          int x = graph[l].y, y = graph[r].y;
          if (x == y) common.push_back(x);
          l += (x <= y);
          r += (y <= x);
        }
        for (size_t j = 0; j + 1 < common.size(); j++) {
          int c = common[j];
          for (int l = offset[c], r = j + 1; l < offset[c + 1] && r < int(common.size());) {
            int x = graph[l].y, y = common[r];
            if (x == y) fix(a, b, c, x);
            l += (x <= y);
            r += (y <= x);
          }
        }
      }
    }
    printf(
        "n %d k %d cliques %lld coprime %lld usable %lld completions %lld extra %lld %lld %lld "
        "%lld %lld wins %lld\n",
        n, p, cliques, uniqueCorner, inc, distinct, extras[0], extras[1], extras[2], extras[3],
        extras[4], win);
  }
};
int main(int argc, char **argv) {
  assert(argc >= 2);
  Check q(atoi(argv[1]), argc > 2 ? atoi(argv[2]) : 3);
  if (argc > 3) {
    size_t m = strtoull(argv[3], nullptr, 10);
    q.pairs.reserve(2 * m);
    q.graph.reserve(2 * m);
  }
  q.read();
  q.solve();
  fprintf(stderr, "end secs %.3f\n", double(clock()) / CLOCKS_PER_SEC);
}
