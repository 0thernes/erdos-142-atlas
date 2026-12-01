# Cross-model register — Erdős #142

The sibling dossiers produced by the other model seats, with the dedupe status of each headline item. This is the working instance of `DEDUPE.md`: same object, independent implementations, merged only where the continuation matches.

| Sibling | What it is | Date |
|---|---|---|
| `erdos142-opus-computation/` | Opus computational-experiments track | 2026-11-29 |
| `erdos142-opus-computation/cross_model_audit/` | independent audit of the codex certificates (by a third agent) | 2026-11-29 |
| `neon4-dossier/` | Neon 4 conceptual-blockbusting dossier (Python + zero-Mathlib Lean 4.35) | 2026-11-29 |
| `mcode-lab/` | MiniMax-style lab: frontier classification + white paper | 2026-11-29 |
| `period19.py` (root) | period-p density check at step cutoff 19 (copy of the audit script) | 2026-11-29 |

---

## R1 — Exact values (Opus)

| Item | Sibling claim | Canonical status | Dedupe |
|---|---|---|---|
| `r_3(N)` exact to **N=152** (C bitset branch-and-bound, OpenMP; N=149 hardest, 101 s) | `results/k3_exact_raw.csv` | canonical table stays OEIS-to-211; Opus extends to 152 with witness re-checks in C and Python | **consistent** — no discrepancy with OEIS reported; keep both, cite `exact_values.csv` |
| `r_4` to N=109, `r_5` to N=107 | same pipeline | same | consistent |
| Max-set counts = OEIS **A262347** to N=108 | `k3_maxsets.csv` | new register: the number of *maximum* 3-AP-free sets (non-uniqueness data) | **new** — not in canonical tables; add as a linked sequence |
| Inductive fits of `L(N)=ln(N/r)`, out-of-sample tests | `inductive_fits.json` | matches canonical `defect` analysis | consistent |
| Uncanny bounds at N=10^10..10^10000 (mpmath) | `uncanny_bounds.json` | complements canonical `pre` table | consistent |

## R2 — Independent audit of the codex certificates (cross_model_audit)

| Item | Sibling claim | Canonical status | Dedupe |
|---|---|---|---|
| All 24 finite-range certificates re-verified independently | `results_*_independent.json` | canonical `finite_range.py verify` = 24/24 | **consistent** — two implementations, same densities |
| 54/202 lattice re-verified | `results_constraint_cores_independent.json` | canonical 54/202 | consistent |
| Half-extension re-run | `results_half_extension_independent.json` | canonical 50/50 | consistent |
| **D=19 period check**: no periodic word of period ≤ 68 beats **8/27**; 8/27 attained at period 27 | `results_period_check_D19.json`, `period19.py` | canonical says `8/27 ≤ α_{3,19} ≤ 875/2774` | **new** — strengthens the D=19 lower bound to an explicit periodic witness; the exact value stays open |
| Doubling defects, OEIS cross-check, prefix brute-force, uniqueness | `results_*.json` | consistent with canonical E3/E4 and the 56/177 uniqueness | consistent |

## R3 — Neon 4 dossier

| Item | Sibling claim | Canonical status | Dedupe |
|---|---|---|---|
| **I₃(N) for N≤24** (partition function Z_N(1), exact) | `probe_spinglass_fourier_games.json` P2A | canonical lab now extends to N=32 via DFS | **merged** — canonical `entropy.json` matches Neon4 at N≤24 exactly (`neon4_match: true`) |
| **I₃(N) extended to N=46/52** (`entropy_I3_1_46/52.jsonl`) | later Neon4 run | canonical DFS covers N≤32 | **triple-verified** — Neon4's extended table matches the canonical DFS on all 32 overlapping values, 0 mismatches |
| **State-space identity** (implicit in their counts) | their I₃ table equals the codex automaton vertex counts | canonical now states and proves $\lvert\operatorname{states}(\beta_3(D))\rvert=I_3(2D)$, verified D=1..16 by two implementations | **discovered by dedupe** — see below |
| Sprague–Grundy nimbers of the 3-AP-free game, N≤21; maker–breaker; online greedy matches r₃ to N=136 | P2D | new lens (game theory) | **new** — add as portal/game finding |
| Lee–Yang zeros of Z_N(z); spin-glass shattering (1-swap/2-swap), overlap-gap property at N=15,27 | P2A/P2B | new lens (statistical mechanics) | **new** |
| LP dual hierarchy **non-monotonic** at N=40; saturation s₃(N) vs cyclic sawtooth | `probe_opposite_duals` | canonical H01/M27 | **consistent, extends** — the non-monotonicity is a new data point against naive LP bounds |
| Exact integer Behrend horizon: d=11, m=14 → 9,194,279,765 > 2^33 at N=27^11 | `probe_behrend_horizon` | canonical §5 constants | consistent |
| Zero-Mathlib Lean 4.35 suite (`Core`, `Saturation`, `FormalAudit`, `Reductions`, `ExactWitnesses`) + `VerifyAxioms` + negative tamper test | `neon4-dossier/lean/` | complements canonical `FORMALIZATION.md` | consistent |
| 41-finding R7 audit incl. its own caught defects | `AUDIT_LEDGER_R7.md` | to be merged into `FINDINGS.tsv` | **pending merge** (P14) |

## R4 — mcode-lab

| Item | Sibling claim | Canonical status | Dedupe |
|---|---|---|---|
| Forbidden-family table for all 256 subsets of {1..8}, witnesses + certificates | `results/frontier.json` | canonical 54/202 (codex) | **consistent** — two implementations, same boundary |
| Frontier classification + `WHITE_PAPER_Erdos142.md` | `mcode-lab` | to be merged | **pending merge** (P14) |

## R5 — The state-space identity (new, from dedupe)

**Statement.** For k=3, the reachable state set of the bounded-difference automaton at cutoff D has exactly `I_3(2D)` elements — the number of 3-AP-free subsets of `[2D]`.

**Proof sketch.**
(⇒) A reachable window (the last 2D bits of a legal infinite word) contains no 3-AP of difference ≤ D: any 3-AP inside the window was completed when its largest element was appended, with the other two already present — contradicting legality. (Every 3-AP inside `[2D]` has difference ≤ D−1 < D, so it is inside the forbidden range.)
(⇐) Any 3-AP-free subset of `[2D]` is reachable: build it left to right; when appending position n ≤ 2D, every new 3-AP ends at n and has difference ≤ (n−1)/2 < D, hence ≤ D; the prefix is 3-AP-free by induction, so the append is legal. ∎

**Verification.** Three independent implementations agree:
- automaton states (codex `finite_range.py`, verified 24/24): 4, 13, 40, 106, 278, 705, 1760, 4151, 9526, 20944, 45589, 96847, 204380, 425859, 880288, 1794256;
- DFS counts of 3-AP-free subsets (canonical `lab/entropy_count.py`, matched against Neon4 for N≤24): identical at 2D = 2,4,…,32;
- Neon4's partition-function table (N≤24, later extended to N=52 in `entropy_I3_1_46/52.jsonl`): identical on all 32 overlapping values with the canonical DFS, 0 mismatches.

This is corecursive deduplication in action: three seats computed the same sequence under different descriptions, and the merge *discovered* the identity.

**Consequence.** The state explosion of the D-flow **is** the entropy growth: `|states(D)| = I_3(2D) ≈ exp(Θ(r_3(2D)))` (Morris–Ortega–Rué). The computational cost of the finite-range certificates is therefore governed by the counting function — a precise bridge between the entropy results and the D-flow program (P1/P4).

**Corollary (cost forecast).** Extending the exact β table by one more D multiplies the state space by ~1.44 (the observed per-N growth of I₃). D=17..20 will need ~3.6M–10M states — feasible with a compiled max-plus implementation, infeasible in pure Python beyond ~D=18.

## R6 — Merge actions (P14)

1. Merge the Neon4 41-finding audit and the mcode white-paper claims into `FINDINGS.tsv` (dedupe by the six-key rule).
2. Add A262347 (max-set counts) and the Sprague–Grundy/maker–breaker results as new portals.
3. Add the D=19 periodic witness (8/27, period 27, no better word up to period 68) to `BOUND_ZOO.csv`.
4. Keep the three canonical lanes separate: canonical (this repo), sibling dossiers (evidence), and the merge log.
