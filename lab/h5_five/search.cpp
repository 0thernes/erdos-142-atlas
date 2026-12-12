// Exhaustive completion test for five parallel sections of a 54-point blocker
// in AG(3,5).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U = unsigned;
constexpr U ALL = (1u << 25) - 1;
int pc(U x) { return __builtin_popcount(x); }
int bit(U x) { return __builtin_ctz(x); }
int pt(int x, int y) { return (x + 100) % 5 + 5 * ((y + 100) % 5); }
U line[30];
int ap(int u, int v, int t) {
  return pt(u % 5 + (v % 5 - u % 5) * t, u / 5 + (v / 5 - u / 5) * t);
}
int inv(int v) {
  constexpr int a[] = {0, 1, 3, 2, 4};
  return a[(v + 5) % 5];
}
using Perm = array<U, 25>;
vector<Perm> tr, gl;
U applyperm(U m, const Perm &p) {
  U r = 0;
  while (m) {
    r |= p[bit(m)];
    m &= m - 1;
  }
  return r;
}
U norm(U m) {
  U n = m;
  for (auto &p : tr)
    n = min(n, applyperm(m, p));
  return n;
}
vector<U> A, B, S;
vector<pair<U, U>> pairs;
bool blocks(U m) {
  for (auto j : line)
    if (!(m & j))
      return false;
  return true;
}
// Normalize A under translations and GL(2,5), then B under the residual
// stabilizer and its own translations. The shear is fixed after this.
void init() {
  for (int t = 0; t < 6; t++)
    for (int k = 0; k < 5; k++)
      for (int j = 0; j < 5; j++)
        line[5 * t + k] |= 1u << (t == 5 ? pt(k, j) : pt(j, t * j + k));
  for (int u = 0; u < 25; u++) {
    Perm p;
    for (int i = 0; i < 25; i++)
      p[i] = 1u << pt(i % 5 + u % 5, i / 5 + u / 5);
    tr.push_back(p);
  }
  for (int u = 0; u < 25; u++)
    for (int v = 0; v < 25; v++)
      if ((u % 5 * (v / 5) - u / 5 * (v % 5)) % 5) {
        Perm p;
        for (int i = 0; i < 25; i++)
          p[i] = 1u << pt(i % 5 * (u % 5) + i / 5 * (v % 5),
                          i % 5 * (u / 5) + i / 5 * (v / 5));
        gl.push_back(p);
      }
  for (U m = 1; m <= ALL; m++)
    if ((pc(m) == 9 || pc(m) == 10) && blocks(m)) {
      if (pc(m) == 9) {
        A.push_back(m);
        if (norm(m) == m)
          S.push_back(m);
      } else
        B.push_back(m);
    }
  for (U a : S) {
    if (any_of(gl.begin(), gl.end(),
               [&](const Perm &g) { return norm(applyperm(a, g)) < a; }))
      continue;
    vector<Perm> stab;
    for (auto &g : gl)
      if (norm(applyperm(a, g)) == a)
        stab.push_back(g);
    for (U b : S) {
      if (any_of(stab.begin(), stab.end(),
                 [&](const Perm &g) { return norm(applyperm(b, g)) < b; }))
        continue;
      pairs.emplace_back(a, b);
    }
  }
  printf("sizes %zu %zu %zu %zu\n", A.size(), B.size(), S.size(), pairs.size());
  fflush(stdout);
}
struct Map {
  U val[25];
};
// For each hole in section y store its neighbors in section x from
// transversals avoiding C at z. Both holes and neighbors are planar IDs.
vector<Map> makeMaps(const vector<U> &C, int z, int x, int y) {
  vector<Map> maps(C.size());
  int t = (x - z) * inv(y - z);
  for (int j = 0; j < (int)C.size(); j++) {
    U rem = ALL ^ C[j];
    Map &m = maps[j];
    for (int i = 0; i < 25; i++) {
      U r = 0;
      for (U a = rem; a; a &= a - 1)
        r |= 1u << ap(bit(a), i, t);
      m.val[i] = r;
    }
  }
  return maps;
}
U G[25], H[25];
U am, bm, cm;
long long checks = 0, hits = 0;
int tx, ty, tz, limit;
// Extend chosen holes while their neighbors (banned) still fit. A leaf
// survives when it passes necessary tests only. Any survivor requires review.
void solve(U mask, U banned, U chosen, int need) {
  if (need == 0) {
    for (U j : line)
      if (pc(j & chosen) > 3)
        return;
    if (pc(banned) == limit && !blocks(banned))
      return;
    printf("possible %d %d %d %d %u %u %u %u %u\n", tx, ty, tz, limit, am, bm,
           cm, banned, ALL ^ chosen);
    fflush(stdout);
    hits++;
    return;
  }
  U eligible = 0;
  for (U m = mask; m; m &= m - 1)
    if (pc(banned | G[bit(m)]) <= limit)
      eligible |= m & -m;
  while (pc(eligible) >= need) {
    int k = bit(eligible);
    eligible &= eligible - 1;
    solve(eligible, banned | G[k], chosen | 1u << k, need - 1);
  }
}
template <int D, int E> void test(const Map &m) {
  U tmp[25];
  for (int i = 0; i < 25; i++)
    tmp[i] = H[i] & m.val[i];
  constexpr int need = 25 - E;
  bool stored = false;
  // Every need-set contains a pair congruent modulo need-1. Use its
  // earliest such pair. Previously inspected partners can be skipped.
  U seen[25] = {};
  for (int i = 0; i < 25; i++)
    for (int j = i + (need - 1); j < 25; j += need - 1) {
      U mask = tmp[i] | tmp[j];
      seen[i] |= 1u << j;
      seen[j] |= 1u << i;
      if (pc(mask) > D)
        continue;
      U x = ALL ^ ((1u << i) | (1u << j) | seen[i] | seen[j]);
      int avail = 0;
      for (int k = 0; k < 25; k++)
        avail += pc(mask | tmp[k]) <= D;
      if (avail < need)
        continue;
      if (!stored) {
        for (int k = 0; k < 25; k++)
          G[k] = tmp[k];
        stored = true;
      }
      solve(x, mask, (1u << i) | (1u << j), need - 2);
    }
}
template <int D, int E> void search(int z, int x, int y, int start, int end) {
  static_assert(D + E == 27 || D + E == 26);
  auto &C = D + E == 27 ? A : B;
  auto maps = makeMaps(C, z, x, y);
  tx = x;
  ty = y;
  tz = z;
  limit = D;
  for (int j = start; j < (int)pairs.size() && j < end; j++) {
    am = pairs[j].first;
    bm = pairs[j].second;
    for (int i = 0; i < 25; i++) {
      H[i] = 0;
      for (int w = 0; w < 25; w++)
        if (!(am >> ap(i, w, -y * inv(x - y)) & 1) &&
            !(bm >> ap(i, w, (1 - y) * inv(x - y)) & 1))
          H[i] |= 1u << w;
    }
    for (int c = 0; c < (int)C.size(); c++) {
      cm = C[c];
      test<D, E>(maps[c]);
    }
    checks += C.size();
    if (j + 1 == end) {
      printf("job %d %d %d %d %d/%zu checked %lld candidates %lld\n", z, x, y,
             D, j + 1, pairs.size(), checks, hits);
      fflush(stdout);
    }
  }
}
int main() {
  init();
  if (A.size() != 28375 || B.size() != 252600 || S.size() != 1135 ||
      pairs.size() != 2759 || gl.size() != 480 || tr.size() != 25)
    return 2;
  // Triple nine. Use z=3 as the midpoint of z=0 and z=1.
  search<11, 16>(3, 2, 4, 0, 2759);
  search<10, 17>(3, 2, 4, 0, 2759);
  search<9, 18>(3, 2, 4, 0, 2759);
  // Two nines. Reversal of 0 and 1 exchanges 2 and 4, fixing 3.
  search<10, 16>(2, 3, 4, 0, 2759);
  search<10, 16>(2, 4, 3, 0, 2759);
  printf("complete %lld %lld\n", checks, hits);
  return (checks == 1628706675LL && hits == 0) ? 0 : 1;
}
