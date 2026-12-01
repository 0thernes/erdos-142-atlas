// SPDX-License-Identifier: Apache-2.0
// Independent re-check of a grok_prefix dump (separate code path: sorted array + binary search,
// legality tested on explicit integer positions, successor history rebuilt from positions).
// Checks: (1) the initial history {latest one only} has label >= q-p; (2) for every stored history h
// with label s and every gap g with 1 <= g <= 1 + floor((s-1)/p) such that placing a one g sites
// after the latest one creates no k-term progression of difference <= D, the successor history is
// stored with label >= s + q - p*g. Then q*f_{k,D}(n) <= p*n + max label for all n.
// Build: g++ -O3 -std=c++17 verify_dump.cpp -o verify_dump ; Usage: verify_dump dumpfile
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
struct E { uint64_t hi, lo; int32_t s; };
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "rb"); if (!f) return 2;
  int hdr[4]; uint64_t n; if (fread(hdr, sizeof hdr, 1, f) != 1 || fread(&n, 8, 1, f) != 1) return 2;
  int K = hdr[0], D = hdr[1], P = hdr[2], Q = hdr[3], HB = (K - 1) * D;
  std::vector<E> v(n);
  for (uint64_t i = 0; i < n; i++) { uint64_t lo, hi; int32_t s; if (fread(&lo, 8, 1, f) != 1 || fread(&hi, 8, 1, f) != 1 || fread(&s, 4, 1, f) != 1) return 3; v[i] = {hi, lo, s}; }
  fclose(f);
  std::sort(v.begin(), v.end(), [](const E &a, const E &b) { return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo; });
  for (uint64_t i = 1; i < n; i++) if (v[i].hi == v[i - 1].hi && v[i].lo == v[i - 1].lo) { puts("DUPLICATE"); return 1; }
  auto get = [&](uint64_t hi, uint64_t lo) -> const E * {
    E key{hi, lo, 0};
    auto it = std::lower_bound(v.begin(), v.end(), key, [](const E &a, const E &b) { return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo; });
    if (it == v.end() || it->hi != hi || it->lo != lo) return nullptr; return &*it; };
  const E *init = get(0, 1);
  if (!init || init->s < Q - P) { puts("INITIAL FAILS"); return 1; }
  int mx = 0; uint64_t edges = 0;
  std::vector<int> pos; std::vector<char> occ;
  for (const E &e : v) {
    mx = std::max(mx, (int)e.s);
    // positions of ones, latest one at coordinate 0, earlier ones at negative coordinates
    pos.clear();
    for (int a = 0; a < HB; a++) { bool b = a < 64 ? (e.lo >> a) & 1 : (e.hi >> (a - 64)) & 1; if (b) pos.push_back(-a); }
    if (pos.empty() || pos[0] != 0) { puts("STATE WITHOUT LATEST ONE"); return 1; }
    occ.assign(HB + 1, 0); for (int x : pos) occ[-x] = 1;
    int gmax = 1 + (e.s - 1) / P;
    for (int g = 1; g <= gmax; g++) {
      // new one at coordinate g; forbidden iff g - j*d occupied for j = 1..K-1 for some 1 <= d <= D
      bool bad = false;
      for (int d = 1; d <= D && !bad; d++) {
        bool all = true;
        for (int j = 1; j < K; j++) { int c = g - j * d; if (c > 0 || -c > HB || !occ[-c]) { all = false; break; } }
        bad = all;
      }
      if (bad) continue;
      uint64_t nlo = 1, nhi = 0;  // successor: new one at age 0, old position x at age g - x
      for (int x : pos) { int age = g - x; if (age < HB) { if (age < 64) nlo |= 1ULL << age; else nhi |= 1ULL << (age - 64); } }
      const E *t = get(nhi, nlo);
      if (!t || t->s < e.s + Q - P * g) { printf("INEQUALITY FAILS\n"); return 1; }
      edges++;
    }
  }
  printf("VERIFIED k=%d D=%d %d/%d histories=%llu edges=%llu max_label=%d  =>  %d*f(n) <= %d*n + %d\n", K, D, P, Q,
         (unsigned long long)n, (unsigned long long)edges, mx, Q, P, mx);
  return 0;
}
