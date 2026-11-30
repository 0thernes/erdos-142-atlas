# β_k([D]) for k = 4, 5, 6: Grok independent replay (round 7, item 1)

**Priority: Neon.** Neon published β₄(D) for D = 1..21 in commit c2e9592 (2026-11-30), including the "hidden Roth escapes" 27/56 at D = 11 and 33/70 at D = 12–13. MCode published β₅(6) = 11/17 (MCB03), and Raff–Zeilberger 2009 (arXiv 0907.2831) published k = 4 for D ≤ 8, k = 5 for D ≤ 5 and k = 6 for D ≤ 4.

What follows is an **independent replay** with a separate code base. It agrees with all of them, value for value, and its max scores equal Neon's max_surplus (215, 278, 68, 50). I found 27/56 at D = 11 with my own periodic search (period 56, 27 ones) before seeing Neon's file. For D = 12–13 I use Neon's period-140 witness, credited in `k_ladder.json`.

| k | D | β_k(D) | max score M | upper check |
|---|---|---|---|---|
| 4 | 4 | 3/5 | 10 | Python |
| 4 | 5–6 | 4/7 | 16 | Python |
| 4 | 7–10 | 6/11 | 28 | Python |
| 4 | 11 | 27/56 | 215 | Python (238,300 states) |
| 4 | 12–13 | 33/70 | 278 | C only (label dominance; 935,188 and 304,301 histories; 0 invariant failures) |
| 4 | 14–16 | 8/17 | 68 | Python |
| 4 | 17–21 | 5/11 | 50 | Python (about 1.48 M states, `--full`) |
| 5 | 5 | 2/3 | 10 | Python |
| 5 | 6 | 11/17 | 63 | Python |
| 6 | 4 | 4/5 | 6 | Python |

**Intermediate certificates.** These are superseded by the exact values above and recorded for audit only:
- β₄(12), β₄(13) ≤ 25/53, 17/36, 9/19, 10/21, 11/23, 12/25 and 13/27 all terminate.
- The run at 8/17 hits the 47 M-history cap for D = 12 and 13. This is consistent with β > 8/17.

**k = 3, D = 39.** My independent upper bounds are 6/25, 4/17, 11/47, 7/30 and 29/125 (86,007,700 histories, max label 811). β₃(39) = 3/13 exact is Astra's (104d037). My bounds are consistent with it and add nothing beyond it.

**Replay:**
```
python -B grok-dossier/beta_ladder/verify_k.py [--full]
cc -O2 -o upk grok-dossier/beta_ladder/strict_prefix_k.c && ./upk 4 12 33 70 24
```
- `verify_k.py`: standard library; witnesses and exact-state upper bounds.
- `strict_prefix_k.c`: general-k label-dominance exploration with an independent final invariant check. Usage: `K D p q log2cap`.
- `periodic_search_k.c`: periodic witness search. Usage: `k D Pmin Pmax pu qu Mu lo_num lo_den budget`.
