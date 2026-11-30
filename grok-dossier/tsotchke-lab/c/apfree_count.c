/* Grok seat: r3(L) for L<=NMAX by branch and bound, then exact counts c_t(N) of 3-AP-free
   subsets of [0,N) of size t >= tmin (DFS with suffix bound r3(remaining)).
   usage: apfree_count NMAX N tmin   */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int r3[256]; static int N, TMIN; static u64 cnt[200];
static int best;
/* forbidden mask: bit x set if x is midpoint-completion forbidden */
static void bb(int i, int L, u128 S, u128 F, int sz) {
  if (sz > best) best = sz;
  if (i == L) return;
  if (sz + r3[L - i] <= best) return;
  if (!((F >> i) & 1)) {             /* include i */
    u128 F2 = F; u128 T = S;
    while (T) { int a = __builtin_ctzll((u64)T) ; if (!(u64)T) a = 64 + __builtin_ctzll((u64)(T>>64));
      int x = 2*i - a; if (x < L) F2 |= (u128)1 << x; T &= T - 1; }
    bb(i + 1, L, S | ((u128)1 << i), F2, sz + 1);
  }
  bb(i + 1, L, S, F, sz);
}
static void cnt_dfs(int i, u128 S, u128 F, int sz) {
  if (sz + r3[N - i] < TMIN) return;
  if (i == N) { cnt[sz]++; return; }
  if (!((F >> i) & 1)) {
    u128 F2 = F; u128 T = S;
    while (T) { int a = (u64)T ? __builtin_ctzll((u64)T) : 64 + __builtin_ctzll((u64)(T>>64));
      int x = 2*i - a; if (x < N) F2 |= (u128)1 << x; T &= T - 1; }
    cnt_dfs(i + 1, S | ((u128)1 << i), F2, sz + 1);
  }
  cnt_dfs(i + 1, S, F, sz);
}
int main(int argc, char **argv) {
  int NMAX = atoi(argv[1]); N = atoi(argv[2]); TMIN = atoi(argv[3]);
  r3[0] = 0;
  char *rf = getenv("R3FILE"); int have = 0;
  if (rf) { FILE *f = fopen(rf, "r"); char w[16]; if (f && fscanf(f, "%15s", w) == 1) { for (int L = 1; L <= NMAX && fscanf(f, "%d", &r3[L]) == 1; L++) have = L; fclose(f); } }
  for (int L = have + 1; L <= NMAX; L++) { best = r3[L-1]; r3[L] = r3[L-1] + 1; bb(0, L, 0, 0, 0); r3[L] = best; }
  printf("r3:"); for (int L = 1; L <= NMAX; L++) printf(" %d", r3[L]); printf("\n");
  if (N > 0) { cnt_dfs(0, 0, 0, 0);
    for (int t = TMIN; t <= r3[N]; t++) printf("N=%d c_%d=%llu\n", N, t, cnt[t]); }
  return 0;
}
