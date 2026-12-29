// Enumerate two pairs of different positive integers with equal sums of cubes.
// Bucket by the sum modulo a modulus for which cubing is a permutation.
// No primality theorem is trusted: check the permutation directly.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <ctime>
using namespace std;
using U = uint64_t;
static inline U cube(U x) { return x * x * x; }
struct Pairs {
  int n, p;
  vector<int> inv, rem;
  vector<U> table, C;
  static constexpr int W = 21;
  static constexpr U unit = (U(1) << W) - 1, tag = ~((U(1) << (2 * W)) - 1);
  U mask, count = 0, got = 0;
  bool perm() {
    inv.assign(p, -1);
    rem.assign(p + 1, 0);
    for (int i = 1; i <= p; i++) {
      int j = cube(i) % p;
      if (inv[j] != -1) return false;
      inv[j] = i;
      rem[i] = j;
    }
    return true;
  }
  Pairs(int N, int want) : n(N), p(want), C(n + 1) {
    assert(n > 0 && n <= 2000000 && p >= 2 && p <= 2000000);
    while (!perm()) p++;
    for (int i = 0; i <= n; i++) C[i] = cube(i);
    // There are at most ceil(p/2) unordered residue pairs per bucket,
    // with at most ceil(n/p)^2 distinct pairs in each.
    U q = (n + p - 1) / p;
    U limit = U(p + 1) / 2 * q * q;
    U power = 1;
    while (power < limit * 2 + 1) power *= 2;
    assert(power <= (1ull << 26));
    mask = power - 1;
    table.resize(power);
    fprintf(stderr, "n %d p %d table %llu\n", n, p, (unsigned long long)power);
  }
  inline void record(int a, int b, U v) {
    U hash = v * 11400714819323198485ull;
    U key = (hash & tag) | (U(a) << W) | b;
    U slot = (hash ^ (hash >> 33)) & mask;
    while (U q = table[slot]) {
      if (!((key ^ q) & tag)) {
        int s = (q >> W) & unit, t = q & unit;
        if (C[s] + C[t] == v) {
          assert(s != a && s != b && t != a && t != b);
          printf("%d %d %d %d\n", s, t, a, b);
          got++;
        }
      }
      slot = (slot + 1) & mask;
    }
    table[slot] = key;
  }
  void go(int start, int end) {
    end = min(end, p);
    for (int k = start; k < end; k++) {
      fill(table.begin(), table.end(), 0);
      for (int r = 1; r <= p; r++) {
        int s = inv[k >= rem[r] ? k - rem[r] : k + p - rem[r]];
        if (s < r) continue;
        // For r=s require a<b. For r<s do not constrain their magnitudes.
        for (int a = r; a <= n; a += p) {
          U x = C[a];
          int lo = r == s ? a + p : s;
          for (int b = lo; b <= n; b += p) {
            count++;
            record(a, b, x + C[b]);
          }
        }
      }
      if (k == 0 || k % max(1, p / 100) == 0 || k + 1 == end) {
        fprintf(stderr, "%d pairs %llu hits %llu sec %.3f\n", k, (unsigned long long)count,
                (unsigned long long)got, double(clock()) / CLOCKS_PER_SEC);
        fflush(stdout);
      }
    }
    if (!start && end == p) assert(count == U(n) * (n - 1) / 2);
  }
};
int main(int argc, char** argv) {
  assert(argc >= 2);
  int n = atoi(argv[1]);
  Pairs v(n, argc > 2 ? atoi(argv[2]) : max(11, n / 5));
  v.go(argc > 3 ? atoi(argv[3]) : 0, argc > 4 ? atoi(argv[4]) : v.p);
}
