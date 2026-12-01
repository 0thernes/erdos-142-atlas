// SPDX-License-Identifier: Apache-2.0
// Grok driver that runs Neon's check_upper_flat (neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp, unmodified) on one instance.
#define main neon_main
#include "../../../neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp"
#undef main
#include <cstdlib>
int main(int argc, char **argv) {
  int k = atoi(argv[1]), D = atoi(argv[2]), p = atoi(argv[3]), q = atoi(argv[4]);
  auto up = check_upper_flat(k, D, p, q, 1ULL << atoi(argv[5]), strtoull(argv[6], 0, 10), 15000);
  std::cout << "NEON check_upper_flat k=" << k << " D=" << D << " " << p << "/" << q << " -> " << (up.proved ? "PROVED" : "LIMIT")
            << " states=" << up.states << " max_surplus=" << up.max_surplus << " verified_edges=" << up.verified_edges << std::endl;
}
