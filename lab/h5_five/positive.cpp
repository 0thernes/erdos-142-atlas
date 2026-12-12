// Exercise the same graph construction and branch code on a real completion.
// Translate Figure 4 by z' = z-1. The last section now has 19 blockers.
#define main run_full_sweep
#include "search.cpp"
#undef main

int main() {
  init();
  tx = 2;
  ty = 4;
  tz = 3;
  limit = 9;
  am = ALL ^ 32209826u;
  bm = ALL ^ 16686040u;
  cm = ALL ^ 32209826u;
  const U expected = ALL ^ 12450520u;
  const U holes = 4415744u;
  auto maps = makeMaps({cm}, tz, tx, ty);
  U forced = 0;
  for (int i = 0; i < 25; ++i) {
    H[i] = 0;
    for (int w = 0; w < 25; ++w) {
      if (!(am >> ap(i, w, -ty * inv(tx - ty)) & 1) &&
          !(bm >> ap(i, w, (1 - ty) * inv(tx - ty)) & 1))
        H[i] |= 1u << w;
    }
    if (holes >> i & 1)
      forced |= H[i] & maps[0].val[i];
  }
  if (pc(holes) != 6 || !blocks(expected) || (forced & ~expected))
    return 2;
  test<9, 19>(maps[0]);
  printf("positive control: %lld surviving leaves\n", hits);
  return hits > 0 ? 0 : 1;
}
