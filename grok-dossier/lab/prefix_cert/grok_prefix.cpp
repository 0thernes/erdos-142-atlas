// SPDX-License-Identifier: Apache-2.0
// Grok seat: positive-prefix upper certificate for beta_k(D), k in {3,4}, memory-lean.
// Same induction as lab/astra_prefix_crosscheck/check.cpp (weights q-p per one, -p per zero;
// a word is reduced to a suffix whose every nonempty prefix has positive weight; states are the
// last (k-1)D bits after each one; labels are post-fixed upper bounds on the surplus), written
// independently with an open-addressing table so that larger instances fit in memory.
// If the search closes, every state's label dominates all its successors, and the largest
// label M gives q*f_{k,D}(n) <= p*n + M for every n. The table is written to a dump file that
// the separate program verify_dump.cpp re-checks.
// Build: g++ -O3 -march=native -std=c++17 grok_prefix.cpp -o grok_prefix
// Usage: grok_prefix k D p q log2_capacity max_states [dumpfile]
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <chrono>
typedef unsigned __int128 u128;
static int K, D, P, Q, HB;  // HB = history bits = (K-1)*D
static uint64_t CAP, MASKI;
struct Slot { uint64_t lo; uint64_t meta; };  // meta: hi(46) | score(16)<<46 | pending<<62 | used<<63
static Slot *T;
static inline uint64_t mix(uint64_t x) { x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL; x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31); }
static inline uint64_t HI(const Slot &s) { return s.meta & ((1ULL << 46) - 1); }
static inline int SC(const Slot &s) { return (int)((s.meta >> 46) & 0xFFFF); }
static inline bool PEND(const Slot &s) { return (s.meta >> 62) & 1; }
static inline bool USED(const Slot &s) { return s.meta >> 63; }
static inline void setsc(Slot &s, int v) { s.meta = (s.meta & ~(0xFFFFULL << 46)) | ((uint64_t)v << 46); }
static inline void setpend(Slot &s, bool b) { s.meta = (s.meta & ~(1ULL << 62)) | ((uint64_t)b << 62); }
static uint64_t nstates = 0;
static uint64_t find_or_insert(u128 key, bool &ins) {
  uint64_t lo = (uint64_t)key, hi = (uint64_t)(key >> 64);
  uint64_t i = mix(lo ^ mix(hi)) & MASKI;
  while (true) {
    Slot &s = T[i];
    if (!USED(s)) { s.lo = lo; s.meta = hi | (1ULL << 63); ins = true; nstates++; return i; }
    if (s.lo == lo && HI(s) == hi) { ins = false; return i; }
    i = (i + 1) & MASKI;
  }
}
static inline bool legal(u128 h, int g) {  // new one at distance g after the latest one (age 0)
  for (int d = g; d <= D; d++) {
    bool all = true;
    for (int j = 1; j < K && all; j++) { int age = j * d - g; if (!((h >> age) & 1)) all = false; }
    if (all) return false;
  }
  return true;
}
int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage\n"); return 2; }
  K = atoi(argv[1]); D = atoi(argv[2]); P = atoi(argv[3]); Q = atoi(argv[4]);
  int lc = atoi(argv[5]); uint64_t maxst = strtoull(argv[6], 0, 10);
  HB = (K - 1) * D;
  if (K < 3 || K > 4 || HB > 110 || P <= 0 || Q <= P) { fprintf(stderr, "bad params\n"); return 2; }
  CAP = 1ULL << lc; MASKI = CAP - 1;
  T = (Slot *)calloc(CAP, sizeof(Slot));
  std::vector<uint32_t> ring(CAP); uint64_t qh = 0, qt = 0;
  u128 hmask = (HB == 128) ? ~(u128)0 : (((u128)1 << HB) - 1);
  auto t0 = std::chrono::steady_clock::now();
  bool ins; uint64_t i0 = find_or_insert(1, ins); setsc(T[i0], Q - P); setpend(T[i0], true); ring[qt++ & MASKI] = i0;
  int maxs = Q - P; uint64_t visits = 0; bool limited = false;
  while (qh != qt) {
    uint64_t si = ring[qh++ & MASKI]; Slot &s = T[si]; setpend(s, false); visits++;
    u128 h = ((u128)HI(s) << 64) | s.lo; int sur = SC(s);
    int maxg = 1 + (sur - 1) / P;
    for (int g = 1; g <= maxg; g++) {
      if (!legal(h, g)) continue;
      u128 nx = g >= HB ? (u128)1 : (((h << g) | 1) & hmask);
      int sc = sur + Q - P * g;
      uint64_t j = find_or_insert(nx, ins);
      Slot &t = T[j];
      if (!ins && sc <= SC(t)) continue;
      if (sc > 30000) { limited = true; break; }
      setsc(t, sc); if (sc > maxs) maxs = sc;
      if (!PEND(t)) { setpend(t, true); ring[qt++ & MASKI] = (uint32_t)j; }
    }
    if (limited || nstates >= maxst || nstates * 10 >= CAP * 8) { limited = true; break; }
    if ((visits & ((1ULL << 22) - 1)) == 0) {
      double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
      fprintf(stderr, "progress visits=%llu states=%llu queue=%llu max=%d t=%.0fs\n", (unsigned long long)visits, (unsigned long long)nstates, (unsigned long long)(qt - qh), maxs, el);
    }
  }
  uint64_t edges = 0; bool ok = !limited;
  if (ok) {  // closure sweep: every legal successor's label dominates
    for (uint64_t i = 0; i < CAP && ok; i++) {
      if (!USED(T[i])) continue;
      u128 h = ((u128)HI(T[i]) << 64) | T[i].lo; int sur = SC(T[i]);
      if (PEND(T[i])) { ok = false; break; }
      for (int g = 1; g <= 1 + (sur - 1) / P; g++) {
        if (!legal(h, g)) continue;
        u128 nx = g >= HB ? (u128)1 : (((h << g) | 1) & hmask);
        uint64_t lo = (uint64_t)nx, hi = (uint64_t)(nx >> 64);
        uint64_t j = mix(lo ^ mix(hi)) & MASKI; bool found = false;
        while (USED(T[j])) { if (T[j].lo == lo && HI(T[j]) == hi) { found = true; break; } j = (j + 1) & MASKI; }
        if (!found || SC(T[j]) < sur + Q - P * g) { ok = false; break; }
        edges++;
      }
    }
  }
  double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  printf("k=%d D=%d %d/%d %s states=%llu visits=%llu max_surplus=%d verified_edges=%llu secs=%.0f\n", K, D, P, Q,
         limited ? "LIMIT" : (ok ? "UPPER" : "FAILED_CLOSURE"), (unsigned long long)nstates, (unsigned long long)visits, maxs,
         (unsigned long long)edges, el);
  if (ok && argc >= 8) {
    FILE *f = fopen(argv[7], "wb");
    int hdr[4] = {K, D, P, Q}; fwrite(hdr, sizeof hdr, 1, f); fwrite(&nstates, 8, 1, f);
    for (uint64_t i = 0; i < CAP; i++) if (USED(T[i])) { uint64_t hi = HI(T[i]); int32_t sc = SC(T[i]); fwrite(&T[i].lo, 8, 1, f); fwrite(&hi, 8, 1, f); fwrite(&sc, 4, 1, f); }
    fclose(f);
  }
  return ok ? 0 : 1;
}
