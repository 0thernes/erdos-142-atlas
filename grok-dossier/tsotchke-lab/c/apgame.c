/* Grok seat independent solver for positional games on the k-AP hypergraph of [1,n].
   Plain negamax over (P1 mask, P2 mask) with a transposition table; no threat heuristics.
   usage: apgame mb|ae k n first      first: 0 = Maker/Avoider moves first, 1 = Breaker/Enforcer first
   MB: Maker wins iff Maker owns a whole k-AP.  AE: Enforcer wins iff Avoider owns a whole k-AP
   (strict rules: one element per move, board played out). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
static int n, k, nap; static u32 ap[4096]; static int mb;
#define TB 25
static u64 *tk; static uint8_t *tv; static u64 nodes, filled;
static int full(u32 m) { for (int i = 0; i < nap; i++) if ((ap[i] & m) == ap[i]) return 1; return 0; }
static int alive(u32 mk, u32 br) { for (int i = 0; i < nap; i++) if (!(ap[i] & br)) return 1; return 0; }
/* returns 1 if the "special" player (Maker in MB / Enforcer in AE) wins from here;
   toMove: 0 = Maker/Avoider (owner of set A), 1 = the other (set B) */
static int solve(u32 A, u32 B, int toMove) {
  nodes++;
  u32 freem = ((n == 32) ? 0xffffffffu : ((1u << n) - 1)) & ~(A | B);
  if (mb) { if (full(A)) return 1; if (!alive(A, B) || !freem) return 0; }
  else { if (full(A)) return 1; if (!freem) return 0; }
  u64 key = ((u64)A << 32 | B) * 2 + toMove; u64 h = (key * 0x9E3779B97F4A7C15ull) >> (64 - TB);
  for (u64 p = h;; p = (p + 1) & ((1ull << TB) - 1)) {
    if (tk[p] == key + 1) return tv[p];
    if (tk[p] == 0) break;
  }
  int res;
  if (mb) {
    if (toMove == 0) { res = 0; for (u32 f = freem; f && !res; f &= f - 1) { u32 b = f & -f; res = solve(A | b, B, 1); } }
    else { res = 1; for (u32 f = freem; f && res; f &= f - 1) { u32 b = f & -f; res = solve(A, B | b, 0); } }
  } else { /* AE: Avoider (A) wants res=0 */
    if (toMove == 0) { res = 1; for (u32 f = freem; f && res; f &= f - 1) { u32 b = f & -f; res = solve(A | b, B, 1); } }
    else { res = 0; for (u32 f = freem; f && !res; f &= f - 1) { u32 b = f & -f; res = solve(A, B | b, 0); } }
  }
  if (filled < (9ull << TB) / 10) for (u64 p = h;; p = (p + 1) & ((1ull << TB) - 1)) {
    if (tk[p] == 0) { filled++; tk[p] = key + 1; tv[p] = res; break; }
    if (tk[p] == key + 1) { tv[p] = res; break; }
  }
  return res;
}
int main(int argc, char **argv) {
  mb = !strcmp(argv[1], "mb"); k = atoi(argv[2]); n = atoi(argv[3]); int first = atoi(argv[4]);
  for (int d = 1; (k - 1) * d < n; d++) for (int a = 0; a + (k - 1) * d < n; a++) { u32 m = 0; for (int j = 0; j < k; j++) m |= 1u << (a + j * d); ap[nap++] = m; }
  tk = calloc(1ull << TB, 8); tv = calloc(1ull << TB, 1);
  int r = solve(0, 0, first);
  printf("{\"game\":\"%s\",\"k\":%d,\"n\":%d,\"first\":\"%s\",\"special_player_wins\":%s,\"nodes\":%llu}\n",
         mb ? "maker_breaker" : "avoider_enforcer", k, n, first ? (mb ? "breaker" : "enforcer") : (mb ? "maker" : "avoider"),
         r ? "true" : "false", (unsigned long long)nodes);
  return 0;
}
