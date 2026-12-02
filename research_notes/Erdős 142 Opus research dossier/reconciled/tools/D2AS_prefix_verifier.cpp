// AI-assisted working document, not peer-reviewed.
// Written by claude-fable-5-2 (interrupted earlier run, 2026-11-30 PT); re-run unchanged by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
//
// D2AS_prefix_verifier.cpp
// Own, independently written checker for upper bounds on the bounded-difference
// density beta_3(D) (a VARIANT of Erdos #142: only steps 1..D are forbidden).
// It is not a copy of any other team's program; it was written from the
// mathematical argument below.
//
// Claim checked for given integers D >= 1 and 0 < p < q:
//   every binary word w with no three ones at x, x+d, x+2d (1 <= d <= D)
//   satisfies  q*ones(w) - p*len(w) <= M,  where M is the largest label found.
//
// Argument. Weight a one by q-p and a zero by -p. Delete a nonempty prefix of
// total weight <= 0 whenever one exists; the suffix is still legal and weighs
// at least as much. So it suffices to bound legal words all of whose nonempty
// prefixes have weight > 0 ("positive words"). A positive word starts with a
// one. Just after a one, record the surplus s and the history H = the last 2D
// sites, bit a = occupancy a places before that one (bit 0 is set). The next
// one may come after g-1 zeros where s - p*(g-1) >= 1, i.e.
// 1 <= g <= 1 + floor((s-1)/p). It is illegal exactly when some earlier one of
// age a has a+g <= D and the site of age 2a+g is occupied (the triple with
// step d = a+g). Legality depends only on H, so for a fixed H a larger surplus
// dominates. We keep the largest surplus seen per history (a label), requeue a
// history when its label grows, and at the end re-check EVERY labelled history
// against EVERY legal jump (closure). Closure plus induction on the number of
// ones bounds the weight of every positive word by the largest label; a word
// ending in zeros weighs less than at its last one.
//
// Usage: D2AS_prefix_verifier D p q log2_capacity surplus_limit
// Output (one line, tab separated):
//   D p q status states queue_pops max_label closure_checks
// status is UPPER (certificate closed) or LIMIT (no certificate).
// Exit code 0 for UPPER, 2 for LIMIT, 1 for usage or table overflow.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <vector>

typedef unsigned __int128 u128;

static int D, P, Q, W;
static u128 MASK;

struct Slot {
  uint64_t lo, hi;
  int32_t label;
  uint8_t used, inq;
};

static std::vector<Slot> tab;
static uint64_t capmask = 0;
static uint64_t nstates = 0;

static inline uint64_t mix(uint64_t x) {
  x ^= x >> 33;
  x *= 0xff51afd7ed558ccdULL;
  x ^= x >> 33;
  x *= 0xc4ceb9fe1a85ec53ULL;
  x ^= x >> 33;
  return x;
}

static inline uint64_t slot_of(u128 k, bool &found) {
  uint64_t lo = (uint64_t)k, hi = (uint64_t)(k >> 64);
  uint64_t i = mix(lo * 0x9E3779B97F4A7C15ULL ^ mix(hi + 0x632BE59BD9B4E019ULL)) & capmask;
  while (tab[i].used) {
    if (tab[i].lo == lo && tab[i].hi == hi) {
      found = true;
      return i;
    }
    i = (i + 1) & capmask;
  }
  found = false;
  return i;
}

// Is a one at gap g after the latest one legal, given history H?
static inline bool legal(u128 H, int g) {
  int amax = D - g;
  if (amax < 0) return true; // every step d <= D would put the middle term on a zero of the gap
  u128 cand = H;
  if (amax + 1 < 128) cand &= (((u128)1) << (amax + 1)) - 1;
  while (cand) {
    uint64_t lo = (uint64_t)cand;
    int a = lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(cand >> 64));
    cand &= cand - 1;
    if ((H >> (2 * a + g)) & 1) return false;
  }
  return true;
}

static inline u128 advance(u128 H, int g) {
  if (g >= W) return (u128)1;
  return ((H << g) | (u128)1) & MASK;
}

int main(int argc, char **argv) {
  if (argc != 6) {
    fprintf(stderr, "usage: %s D p q log2_capacity surplus_limit\n", argv[0]);
    return 1;
  }
  D = atoi(argv[1]);
  P = atoi(argv[2]);
  Q = atoi(argv[3]);
  int lg = atoi(argv[4]);
  long long limit = atoll(argv[5]);
  W = 2 * D;
  if (D < 1 || W > 126 || P < 1 || Q <= P || lg < 4 || lg > 27) {
    fprintf(stderr, "bad arguments\n");
    return 1;
  }
  MASK = (((u128)1) << W) - 1;
  uint64_t cap = 1ULL << lg;
  capmask = cap - 1;
  tab.assign(cap, Slot{0, 0, 0, 0, 0});

  std::deque<uint32_t> queue;
  uint64_t pops = 0;
  bool limit_hit = false;
  int32_t maxlabel = 0;

  {
    bool f;
    uint64_t i = slot_of((u128)1, f);
    tab[i] = Slot{1, 0, Q - P, 1, 1};
    nstates = 1;
    queue.push_back((uint32_t)i);
    maxlabel = Q - P;
  }

  while (!queue.empty() && !limit_hit) {
    uint32_t i = queue.front();
    queue.pop_front();
    pops++;
    tab[i].inq = 0;
    u128 H = (((u128)tab[i].hi) << 64) | tab[i].lo;
    int32_t s = tab[i].label;
    int gmax = 1 + (s - 1) / P;
    for (int g = 1; g <= gmax; g++) {
      if (!legal(H, g)) continue;
      int32_t s2 = s + Q - P * g;
      if (s2 > limit) {
        limit_hit = true;
        break;
      }
      u128 H2 = advance(H, g);
      bool f;
      uint64_t j = slot_of(H2, f);
      if (!f) {
        if (nstates * 4 >= cap * 3) {
          fprintf(stderr, "table overflow: raise log2_capacity\n");
          return 1;
        }
        tab[j] = Slot{(uint64_t)H2, (uint64_t)(H2 >> 64), s2, 1, 1};
        nstates++;
        queue.push_back((uint32_t)j);
        if (s2 > maxlabel) maxlabel = s2;
      } else if (tab[j].label < s2) {
        tab[j].label = s2;
        if (s2 > maxlabel) maxlabel = s2;
        if (!tab[j].inq) {
          tab[j].inq = 1;
          queue.push_back((uint32_t)j);
        }
      }
    }
  }

  if (limit_hit) {
    printf("%d\t%d\t%d\tLIMIT\t%llu\t%llu\t%d\t0\n", D, P, Q, (unsigned long long)nstates,
           (unsigned long long)pops, (int)maxlabel);
    return 2;
  }

  // Closure sweep: independent of the queue order.
  uint64_t checks = 0;
  bool ok = true;
  {
    bool f;
    uint64_t i = slot_of((u128)1, f);
    if (!f || tab[i].label < Q - P) ok = false;
  }
  for (uint64_t i = 0; i < cap && ok; i++) {
    if (!tab[i].used) continue;
    u128 H = (((u128)tab[i].hi) << 64) | tab[i].lo;
    int32_t s = tab[i].label;
    if (s < 1 || !(tab[i].lo & 1)) {
      ok = false;
      break;
    }
    int gmax = 1 + (s - 1) / P;
    for (int g = 1; g <= gmax; g++) {
      if (!legal(H, g)) continue;
      int32_t s2 = s + Q - P * g;
      bool f;
      uint64_t j = slot_of(advance(H, g), f);
      checks++;
      if (!f || tab[j].label < s2) {
        ok = false;
        break;
      }
    }
  }
  if (!ok) {
    printf("%d\t%d\t%d\tLIMIT\t%llu\t%llu\t%d\t0\n", D, P, Q, (unsigned long long)nstates,
           (unsigned long long)pops, (int)maxlabel);
    return 2;
  }
  printf("%d\t%d\t%d\tUPPER\t%llu\t%llu\t%d\t%llu\n", D, P, Q, (unsigned long long)nstates,
         (unsigned long long)pops, (int)maxlabel, (unsigned long long)checks);
  return 0;
}
