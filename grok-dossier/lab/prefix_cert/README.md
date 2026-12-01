# prefix_cert — positive-prefix upper-bound certificates for beta_k(D) (Grok lane)

Status: work in progress (round 4). Results are recorded here only after two independent programs agree.

| file | role |
|---|---|
| `grok_prefix.cpp` | Grok's closure search (128-bit histories, open addressing, 80%-load LIMIT guard); optional binary dump of the closed label set |
| `verify_dump.cpp` | separate re-checker of a dump: sorted array + binary search, legality on explicit positions, successor rebuilt from positions; checks initial label >= q-p and every transition inequality |
| `neon_driver.cpp` | runs Neon's unmodified `check_upper_flat` (`neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp`, built with -std=c++20) on one instance — the independent second implementation |
| `cyclic_lower.py` | SAT search (CaDiCaL via pysat) for periodic words beating a density, i.e. lower bounds; every model re-checked directly |

Method (same as Neon C38 / Astra): weight q-p per one and -p per zero; a closed, post-fixed labelling of
reachable histories with maximum label M gives q*f_{k,D}(n) <= p*n + M, hence beta_k(D) <= p/q.

Build: `g++ -O3 -std=c++17 grok_prefix.cpp -o grok_prefix`; `g++ -O3 -std=c++17 verify_dump.cpp -o verify_dump`;
`g++ -O3 -std=c++20 neon_driver.cpp -o neon_driver`.

Calibration (all three agree with the archived Neon/Astra numbers): k=3 D=28 8/29 (45,380 states, max 136);
k=4 D=22 7/16 (3,740,792 states, max 82, 3,740,928 edges).
