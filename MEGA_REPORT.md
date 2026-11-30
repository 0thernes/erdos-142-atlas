# ERDŐS #142 — THE MEGA REPORT
### For Abliterated Uncensored Heretic OpenCode Go

**Repo:** `0thernes/erdos-142-atlas` @ `3b8c17c` · **391 findings / 96 bounds** · 44/44 tests · CI green · manifest fixed point.
**Problem:** Erdős #142 — prove an asymptotic formula for `r_k(N)`, the largest `k`-AP-free subset of `[N]`. Prize $10,000. **Open.**
**Date:** 2026-12-01.

---

## 0. What this folder is

A self-correcting research atlas, not a paper and not a claimed solution. It contains: the prior work (Codex, Opus, Neon 4, Astra, Grok, MCode, MiniMax), the canonical synthesis (`ATLAS.md`), a 391-row error-correcting findings register, a 96-row bound register, a reproducible lab, a Lean lane, a multi-format white-paper pack, and an audit pipeline that hashes every file. The organising claim is that #142 is the commutation of three renormalisation flows — `N` (density increment), `D` (bounded differences), `k` (digital staircase) — and the honest finding is that **none of the finite work touches the asymptotic**.

---

## 1. The problem in one page

Write `G_k(N) = log(N/r_k(N))`. The published bounds give, for k=3:

`1/6 ≤ liminf log G_3/loglog N ≤ limsup log G_3/loglog N ≤ 1/2`

— the upper side is Raghavan's May 2026 preprint (arXiv 2603.27045), the lower side is Behrend–EHPS, improved by 555tery's kernel-checked constant `2√ln(250/73)=2.219010` (EHPS was `2.220039`). The 1/9 of Bloom–Sisask 2023 is historical. For k=4 the upper bound is `N/(log N)^c` (Green–Tao 2017); for k≥5, `N/exp((loglog N)^{c_k})` (LSS 2024), plus OpenAI 2026's paper-only `N exp(-c_k(log N)^{ε_k})` (its Lean proves the weaker `exp(-c(loglog N)^{1+η})`).

The four targets, which the literature routinely conflates: exponent → constant → multiplicative → relative `1+o(1)`. Astra's kernel-checked audit refutes the fixed-log-power (T2) shape as a ratio-1 formula for k=3. The five candidate truths remain: T1 Behrend-optimal (1/2), T2 log-power (dead for k=3 as a formula), T3 intermediate, T4 no limit, T5 ill-posed.

---

## 2. The inventory

| Folder | Files | Size | Role |
|---|---:|---:|---|
| `neon4-dossier` | 166 | 24.1 MB | Neon 4: Rust solvers, Lean 4.35 zero-Mathlib library, saturation, probes |
| `research_notes` | 167 | 12.4 MB | Opus 74-chapter research dossier |
| `erdos142-opus-computation` | 310 | 5.8 MB | Opus C solver, exact values, fits, cross-model audit |
| `opus-dossier` | 60 | 5.4 MB | Opus lab, Lean vacuity proof, sources |
| `white-paper` | 12 | 3.8 MB | 10-format pack + index + manifest |
| `lab` | 121 | 1.7 MB | canonical lab, tests, experiment batches, step-27, PSD, SA |
| `seats` | 38 | 0.85 MB | Astra, Grok, Neon, MCode, Opus, Fable charters and reports |
| `grok-dossier`, `mcode-lab` | 55 + 48 | 1.2 MB | hostile audit, MCode independent track |
| `google-ai-search` | 8 | 0.19 MB | the Google AI dump mine (59 blocks, 30 URLs, 26 claims audited) |
| root + docs + lean + scripts | ~120 | ~1.0 MB | registers, audit, Lean patch, CI, manifests |

At the last audit snapshot: **981 files, 51.85 MB, 282,355 text lines**; 937 tracked after the latest commit. The four registers are generated: `FINDINGS.tsv` (391), `BOUND_ZOO.csv` (96), `ZONES.csv` (80), `PORTALS.csv` (60). Tests: 44. CI: `gen_tables → analysis → dedupe → tests → finite_range (24 certificates) → constraint_cores (54/202) → verify_halves (50) → astra labs → mcode_verify → citation_integrity`.

---

## 3. The result ledger

### 3.1 Computer-verified with certificates (23; selected)

| Result | Status | Evidence |
|---|---|---|
| `β₃(D)=6/19` for D=13..18 | certificate | canonical graph/cycle-mean; D=18 has 7,207,773 states = I₃(36) |
| `β₃(D)=8/27` exactly for D=19..26, with the certified drop 6/19→8/27 at D=19 | certificate | Neon4 Rust (2 solvers) + Astra C++ replay: 14,273,328 vertices, 19,925,242 edges |
| `2/7 ≤ β₃(27) ≤ 384/1321` (also 25/86, 16/55, 517/1746 intermediate) — a **strict second drop** | certificate | Astra/Codex weighted-density and neighbour-conditioned potentials; lower witness mod 28 |
| `β₄(9)=β₄(10)=6/11`; `β₅(6)=11/17` | certificate | Neon4 Rust, MCode; beyond RZ 2009 (k=4 to D=8, k=5 to D=5) |
| `β₃(12)=56/177` extremizer contains a **step-13 triple**; D=12 is the unique Roth escape for D≤16 | certificate | MCode cyclic MILP; margin 56/177−6/19 = 2/3363 |
| `|states(β₃(D))| = I₃(2D)`, edges `= I₃(2D+1)`, D=1..19 | certificate | three implementations; dedupe reports 19/19 exact |
| `s₃(N) = Θ(√N)`; exact `s₃(1..36)`, `s₄(1..22)`; `√N ≤ s₄(N)`, `s₄(5^t) ≤ 3^t` | certificate + Lean | Neon4 base-4/base-5 constructions; Csajbók–Nagy 2024/2025 prior art for base-4 |
| First-round **Sherali–Adams optimum = 4N/7 for N≥11** (166/29 at N=10) | certificate | Astra: 15 exact rational primal/dual pairs; Dash 2001 has only the N/2 LS barrier |
| First **PSD lift = LP for N≤14, strictly smaller for every N≥15**; limiting density 1/2 | certificate | Astra: moment witnesses + 7 rational separating bounds; Burer–Vandenbussche 2006 numerics only |
| 3-AP Maker–Breaker: Maker-first wins iff N≥5; Maker-second iff N≥10; k=4 Breaker-first 17 | certificate | Neon4; Grok independent exhaustive minimax N≤13 |
| Behrend beats Salem–Spencer first at `N = 27^11 = 5,559,060,566,555,523` | certificate | Neon4 exact Kronecker DP |
| `I₃(N)` exact to N=60 (I₃(60)=14,052,658,778) | certificate | Neon4 Rust `entropy_sat`, run here for 53..60; matches OEIS A051013 |

### 3.2 Lean kernel-checked, no `sorry` (9)

The tautology `answer := r`; the OAI/FormalConjectures API agreement for k≥2 (differ at k=0,1); the quadratic saturation bound; `s₃=Θ(√N)` and the base-4 construction; the base-5 k=4 sandwich; the carry-free product; SA feasibility (7,4,2) and the `4N/7` barrier; the SoS2+SA2 blindness barrier; LocalWindows (7-window/periodic certificates). Axioms ⊆ `{propext, Classical.choice, Quot.sound}`; the Neon4 library rebuilds from scratch.

### 3.3 Derived / paper-level (7)

The **opposite-regime theorem** `r_k(N)=N−1` for `k≥⌈(N+1)/2⌉`, `N` for `k>N`; **T2 refuted** for k=3; the **diagonal-limits** non-commutation (0 vs 1) and the `k(N)=o(log N)` schedule hitting all densities; the PSD window bounds `(N+1)/2 ≤ G(N) ≤ (N+L−1)(L+1)/(2L)`; the sparse-core bounds `r_k(s)/(4s−2) ≤ γ_k(s) ≤ r_k(s)/s`; the pair formulas `γ_k(2)=(k−1)²/(k²−k+1)` for prime k; the `r₃/r₆₅ → 0` separation (liminf some j).

### 3.4 Reported external (4)

555tery's constant (kernel-checked externally, replayed by Astra); Raghavan 1/6 (unrefereed); OpenAI's quasi-polynomial paper (paper-only; Lean weaker); the white-whale page's Fekete obstruction and opposite-regime casework claim.

### 3.5 Refuted (4)

The **ripple** `ψ(√log N)` (rounding loss ≤ 0.102/√ln N → 0, so not a log-periodic correction); Neon's C19 "LP = 2N/3 identically" (false at N=4,5); MCode's `(5,5)=4/5` (true 2/3); the Google dump's `r₃(100)=30` (27), "nobody knows r₃(150)" (35), k=4 exponent 1/3 (1/2).

### 3.6 Open computations (2)

`β₃(27)` exact (needs 16–30 GB; the Rust 8 GB allocation failed twice); `r₃(212) ∈ {43,44}` (MILP 600 s: bound 44, incumbent 37).

---

## 4. Novelty — what is genuinely 1/1

Grok's prior-art audit classifies the 53 ledger results: **6 new as far as we can tell, 14 new only as computation/formalization, 15 known/rediscovered, 18 unclear**. The six:

1. The `β₃(19..26)=8/27` plateau with the certified 6/19→8/27 drop (RZ 2009 stops at D=17).
2. `2/7 ≤ β₃(27) ≤ 384/1321` — the second strict drop (no prior D=27 computation found).
3. The **full first-round Sherali–Adams optimum = 4N/7** (N≥11) — Dash 2001 has only the LS N/2 barrier; no closed form found.
4. The **first PSD lift** equals LP through N=14 and separates strictly at N≥15 — no prior threshold statement found.
5. The **ripple refutation** (rounding loss ≤ 0.102/√ln N → 0) — a negative result; independently corroborated by Neon NT04.
6. The **OAI/FormalConjectures Lean API agreement** for k≥2 (differ at k=0,1) — trivial mathematics, new library fact.

The honest counterweight: **29 of 53 are rediscoveries, re-verifications or formalizations.** The finite β ladder cannot by itself say anything about the asymptotic; β₃(D)→0 is Szemerédi, and the rate is a different problem. The SA/PSD results show low-level relaxations stuck at density ≥ 1/2 — barriers, not progress.

---

## 5. The mathematics in detail

### 5.1 The state identity
A reachable window of the cutoff-D automaton is exactly a 3-AP-free subset of `[0,2D)`; hence `|states| = I₃(2D)` and `|edges| = I₃(2D+1)`. Verified 19/19. Corollary: the D-flow's state explosion **is** the entropy growth, and its decay is locked to the N-flow up to an additive constant `log(k/(k−1))`.

### 5.2 The Roth escape (D=12)
For D≤16 except D=12 the certified β₃(D) extremizer is a genuine 3-AP-free set. At D=12 the 56/177 word has a step-13 triple; the best fully AP-free density at any period ≥13 is `cap₃(Z₁₉)/19 = 6/19`; margin `2/3363`. The local density is a **shadow**, not a rescaled copy.

### 5.3 The opposite-regime theorem
For `N≥3`, `k≥⌈(N+1)/2⌉`: `r_k(N)=N−1`; for `k>N`: `N`. Proof: no `d≥2` AP fits; the `d=1` intervals intersect in `[N−k+1,k]`; delete the midpoint. The white-whale page's "mod-2/mod-6 casework" is not visible at the top; if it exists it is at `k≈N/2`.

### 5.4 SA = 4N/7 and the PSD onset
The full first-round Sherali–Adams relaxation on the 3-AP hypergraph has exact optimum `4N/7` (N≥11); 15 rational primal/dual pairs verify the small cases. The first PSD lift equals the LP for N≤14 and is strictly smaller from N=15; the limiting density is 1/2. Both are *barriers*: low-level convex relaxations cannot see the sub-1/2 density.

### 5.5 Saturation
`s₃(N) = Θ(√N)` (base-4 digits {2,3}); the k=4 base-5 sandwich `√N ≤ s₄(N)`, `s₄(5^t) ≤ 3^t` is a new-ish computation. Csajbók–Nagy 2024/2025 is the prior art for k=3; the Lean formalization is new.

### 5.6 Salem–Spencer and the crossover
`count(N)/N^{log₃2}` has limit-point set the **interval** `[1, 1.548563]` (not two points). Behrend first beats Salem–Spencer at `27^11 = 5,559,060,566,555,523`. The old "two limits" text was an error (CP02/E15), now fixed.

### 5.7 T2 and diagonal limits
No fixed log-power `N/(log N)^A` is ratio-1 for r₃ (Astra, kernel-checked). The bare density `a(k,N)=r_k(N)/N` has iterated limits 0 and 1 in opposite orders; a single nondecreasing `k(N)=o(log N)` attains every density in [0,1] as a subsequential limit (ADL1–ADL3). "Commutation" is a fixed-k statement.

### 5.8 Entropy to 60 and log-concavity
`I₃(60)=14,052,658,778`; `log₂I₃/r₃` oscillates 1.60–1.81 with no trend to 1. The **independence polynomial is not log-concave at N=58,59** (index 18), holds for N≤56 and at N=60 — a concrete counterexample to a natural hope, single implementation, needs replay.

### 5.9 Maker–Breaker and the 312 CNF traces
Maker-first wins the 3-AP game iff N≥5, Maker-second iff N≥10 (independent minimax); k=4 Breaker-first 17; 312 nontrivial CNF proof traces regenerated and hash-verified.

### 5.10 The closest item to #142
`r₃/r₆₅ → 0` and hence `liminf r_j/r_{j+1}=0` for some fixed j∈{3..64} — a two-line combination of Raghavan (1/6, unrefereed) with the Rankin/O'Bryant lower bound. It is partial (liminf, unnamed j), not an answer to Erdős's ratio question.

---

## 6. Errata (consolidated)

| # | Erratum | Fix |
|---|---|---|
| E01 | Priority claims for β₃(13..17), β₄(7..8), β₆(1..4): RZ 2009 v2 already has them | open (language) |
| E02 | I₃ "extended to 52" behind OEIS A051013 (n=80) | open |
| E03 | cap₃(Z_n) known (OEIS A304884, n≤79) | open |
| E04 | "counts extend A262347 to 108" false (n=140) | open |
| E05 | Neon's "Θ(√N) resolution" is Csajbók–Nagy; formalization only | open |
| E06 | "order of magnitude unknown" is not a myth; Θ-level is open | open |
| E07 | ripple carried as a lead but refuted | **fixed** (this pass) |
| E08 | Gaussian tilt/annuli is not EHPS's mechanism | open |
| E09 | GA rows referenced but absent | fixed in 0c0638d |
| E10 | "EHPS 2.219010" — that is 555tery; EHPS 2.220039 | **fixed** (this pass) |
| E11 | x.com post "not verified" out of date | fixed (fetched) |
| E12 | 27^11 printed as a 31-digit integer | **fixed** (5,559,060,566,555,523) |
| E13 | twin sets require disjoint equal size | **fixed** (GA13; sandwich r₃(⌊N/2⌋) ≤ m ≤ r₃(N)) |
| E14 | FIDELITY row 14 listed 11 values for 17 N | open |
| E15 | Salem "two limits" stale in two spots | **fixed** (interval) |
| MC1 | MCode finite density definition; (5,5)=4/5→2/3; all-period Roth proof | fixed/derived |
| NE1/NE2 | Neon C19 2N/3 false; SA implementation omitted outside multipliers (full lift 4 vs 14/3 at N=7) | refuted/derived |

Still open: E01–E06, E08, E14; Mathlib Lean drafts carry 18 sorries and are not in CI.

---

## 7. The engineering and science

- **Lab:** 121 files; exact solvers (Python/C/Rust), graph/max-plus certificates, DFS entropy, ILP/MILP (scipy), Lean, SAT/DRAT, 312 CNF traces; all rerunnable.
- **CI:** informational, no gates; every certificate re-verified; 44 tests; dedupe fixed point (19/19 state identity; 54/202 lattice; 13 minimal sufficient families).
- **Audit:** every file hashed (`AUDIT_INVENTORY.csv`), every document titled (`AUDIT_DOC_MAP.md`), duplicate groups, TODO/sorry hotspots, 12 audit findings; fresh-clone manifest fixed point.
- **Pack:** 10 formats + INDEX + MANIFEST; PDF typeset; Appendix I is the Google-AI mine; the paper is built from live registers.
- **Seats:** Astra 6.2, Fable 5.2/Opus 5.5, Neon 4, MiniMax 3.1 Pro/MCode, Grok 4.7/Composer 3.0, GLM 5.3; 53 conflict rows; merge protocol; provenance; hostile audit.

---

## 8. The big picture

The three flows: N (density increment), D (bounded differences), k (digital staircase). The D-flow is computable and now has the deepest exact ladder anywhere (to D=26, two-sided at 27). The N-flow has the 1/6 window. The k-flow has the digital staircase. **The commutation is fixed-k only; the bare density limits do not commute.** The bridge from the finite ladder to the asymptotic is still a hole: the ladder's decay rate is unmeasured beyond four plateaus, and β₃(D)→0 is Szemerédi.

**What would change our mind:** a β₃(D) decay exponent < 1/2; a construction with constant < 2.219010; a proof of slow variation; an all-N entropy ratio; a no-limit theorem; a verified Kıral claim; a formal proof of 1/2; an accepted `3≤k` patch.

---

## 9. Reading guide

1. `seats/grok-state-of-atlas.md` — the best bird's-eye (53 results, 15 errata, novelty).
2. `ATLAS.md` — the canonical synthesis (defect exponent, three flows, D-flow, Roth escape, entropy, countermodel, formal audit).
3. `FINDINGS.tsv` — 391 rows, ten classes, 90 error/bug rows.
4. `lab/EXPERIMENTS_2026-11-30.md` — E1–E8, including the negatives.
5. `CROSS_MODEL.md`, `FORMALIZATION.md`, `DEDUPE.md`, `SELF_MODEL.md`.
6. `white-paper/ERDOS_142_ATLAS.pdf` — the readable paper (Appendix I = the Google AI mine).
7. `seats/` — the seats' reports; `CONFLICTS.tsv`; `MERGE_LOG.md`.

---

## 10. Bottom line

**Erdős #142 is open.** The atlas does not prove an asymptotic formula, an order of magnitude, or an exponent limit. What it does have: the deepest exact bounded-difference ladder (β₃(D) to 26, two-sided at 27), the first SA/PSD relaxation thresholds, a zero-Mathlib Lean core, a reproducible CI that re-verifies every certificate, and an honest, error-correcting register. **Most of it is consolidation** — 29 of 53 ledger results are rediscoveries, re-verifications or formalizations. The finite frontier is real; the bridge to the asymptotic is the hole. The atlas is the map of the answer's absence — with the errors kept, the priorities checked, and the next move written down.
