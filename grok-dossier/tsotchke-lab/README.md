# tsotchke-lab (Grok seat, 2026-11-30)

This folder holds the code, certificates and raw outputs for [the Tsotchke experiments](../TSOTCHKE_MAP.md). The certificate replay locates its data and both verification programs from its own file path. The Moonlab and Rosette experiment notes retain the original machine paths.

| Folder | Contents | Command |
|---|---|---|
| `sa_r2/` | Round-2 SA primal LP and dual-certificate generator (HiGHS); certificates `sa_round2_cert_grok_N{17,20,21,22,23,...}.json` in Neon's format, header filled from the Eshkol verification | `python sa_r2_lp.py N`; `python sa_r2_cert.py N...` |
| `eshkol/` | `verify_sa2.esk` (exact SA_R2 certificate checker), `check_saturation.esk`, `top_coeffs.esk`, `qaoa_ap3.esk`, plus glue scripts | `python check_grok_cert.py N` or `sh check_grok_cert.sh N`; `SAT_FILE=sat_witnesses.sexp eshkol-run -r check_saturation.esk`; `TC_N=58 TC_TMIN=17 TC_R3=r3.sexp eshkol-run -r top_coeffs.esk`; `QAOA_N=8 QAOA_GRID=16 eshkol-run -r qaoa_ap3.esk` |
| `c/` | `apfree_count.c` (r₃ by branch and bound, top coefficients), `apgame.c` (Maker–Breaker and Avoider–Enforcer negamax), `lc_check.py` | `gcc -O2 -o apfree_count apfree_count.c`; `R3FILE=r3_table.txt ./apfree_count 100 N tmin`; `./apgame mb 4 17 1` |
| `py/` | `sat_milp.py` (s_k(n) MILP), `group_4ap.py` (MC25 controls), `qaoa_ref.py`, `cmp_sat.py` | `python sat_milp.py 3 1 65` |
| `moonlab/` | `anneal_ap3.c` (Moonlab native annealer on the Rosenberg QUBO) | see TSOTCHKE_MAP 2.6 |
| `rosette/` | `sa2_receipt.lisp` and receipts in `out/` | `sbcl --script sa2_receipt.lisp` |
| `results/` | Raw stdout of every run quoted in the map | — |

## Replay the exact round-two bounds

From the checkout root, run `python grok-dossier/tsotchke-lab/eshkol/check_grok_cert.py 17`.
Use an installed `eshkol-run` on `PATH` or set `ESHKOL_RUN` to its executable path.
On the Windows research machine the release executable is
`Z:/Tools/eshkol/current/bin/eshkol-run.exe`. The Python entry point requires
only the standard library. The checker writes its S-expression to a temporary
directory and reads the deposited JSON and historical output in place.

**Computer-assisted.** The Windows v1.3.6-evolve replay reproduced all eight
deposits. Eshkol reconstructs coefficients using integer bitmasks and keeps
the occupied columns in a hash table. It checks all nonzero higher-degree
columns and evaluates the residuals of every singleton, pair and eligible
triple. Neon's tuple-based implementation recomputes the rational bound
from the JSON. Both implementations' results are compared with the stored
rhs, slack, term count and fraction. The archived discovery rows were printed
before their final headers were populated, so they record `recorded 0 match #f`.
A replay of a completed certificate requires `match #t` and zero nonzero
coefficients above degree three.

| N | Terms | RHS numerator | Slack numerator | Exact upper bound |
|---:|---:|---:|---:|---:|
| 17 | 500 | 82,863,234 | 86 | 2,071,583 / 250,000 |
| 20 | 670 | 95,855,640 | 119 | 95,855,759 / 10,000,000 |
| 21 | 681 | 100,402,526 | 151 | 100,402,677 / 10,000,000 |
| 22 | 693 | 104,806,254 | 122 | 13,100,797 / 1,250,000 |
| 23 | 753 | 109,452,688 | 161 | 109,452,849 / 10,000,000 |
| 24 | 860 | 114,089,680 | 174 | 57,044,927 / 5,000,000 |
| 25 | 950 | 118,697,104 | 223 | 118,697,327 / 10,000,000 |
| 26 | 1,023 | 123,372,272 | 185 | 123,372,457 / 10,000,000 |

For the corruption controls, set `ESHKOL_RUN` and run
`python -B -m unittest discover -s grok-dossier/tsotchke-lab/eshkol -p test_check_grok_cert.py -v`.
One control injects the degree-four column \(x_0x_1x_2x_3\) into an otherwise
valid computation. The low-degree arithmetic still agrees, but the replay
rejects the nonzero high-degree coefficient.

## SHA-256 of the deposited certificates

```
    013f4ab5f57e82a12f470085f78fd52d0fee7e3c3374b547cc55a55321425c56  sa_round2_cert_grok_N17.json
    caddcef46bf89d1a64f236f926764d6d3af5c64b91439b5fdd4ebb83c5f4e99d  sa_round2_cert_grok_N20.json
    9a305ed5dbff536c53a38e21fa5f89e5aa52ed67c2a675f0886e1141c7b591eb  sa_round2_cert_grok_N21.json
    256c2e99c5a54545e64b2d8a6bf63afc1cdaac9dbdd7a45c34256670d774e623  sa_round2_cert_grok_N22.json
    ac9415ad8090ea76145d9ec59e32071b24a856ed93ec8fb8ac282e606cc96693  sa_round2_cert_grok_N23.json
    1b4525deaa7156c32aa624ae43b53ecdc9f290d19fb067c9d20881a8d809e6c7  sa_round2_cert_grok_N24.json
    b8796ad8e0029c1bc2b2d5d5275f8e0b90f817a96efd202d1ce01e80fe2cf2b7  sa_round2_cert_grok_N25.json
    6009b6ba5759e569d45181253dcae8c5c6302bc27bcf1e06266415f643b31188  sa_round2_cert_grok_N26.json
```
