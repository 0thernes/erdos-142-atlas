# ERDŐS #142 — THE MEGA REPORT
### For Abliterated Uncensored Heretic OpenCode Go

**Repo:** `0thernes/erdos-142-atlas` @ `main`, 2026-12-01 · **[current findings](FINDINGS.tsv) and [bounds](BOUND_ZOO.csv)**. The verification and publication records are revision-specific. [Scientific review](docs/research/SCIENTIFIC_REVIEW.md).
**Problem:** Erdős #142 — prove an asymptotic formula for `r_k(N)`, the largest `k`-AP-free subset of `[N]`. Prize $10,000. **Open.**
**Date:** 2026-12-01 (second pass, Manila).

---

## 0. What this folder is

A self-correcting research atlas, not a paper and not a claimed solution. It contains: the prior work (Codex, Opus, Neon 4, Astra, Grok, MCode, MiniMax), the canonical synthesis (`ATLAS.md`), a 418-row error-correcting findings register, a 100-row bound register, a reproducible lab, a Lean lane, a multi-format white-paper pack, and an audit pipeline that hashes every file. The organising claim is that #142 is the commutation of three renormalisation flows — `N` (density increment), `D` (bounded differences), `k` (digital staircase) — and the honest finding is that **none of the finite work touches the asymptotic**.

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

At the last audit snapshot: **981 files, 51.85 MB, 282,355 text lines**; 1,063 tracked at the earlier 0.3.0 release. The current counts are recorded in the generated [paper index](white-paper/INDEX.md). Test results apply to their respective source revisions. CI: `gen_tables → register fixed point → analysis → dedupe → tests → finite_range (24 certificates) → constraint_cores (54/202) → verify_halves (50) → astra labs → mcode_verify → citation_integrity`.

**New in this pass (2026-12-01).** Five Astra lab folders landed and are registered: `lab/astra_entropy_tail` (independent C++ replay of the log-concavity failure), `lab/astra_psd_cut` (25/3 ≤ G(15) ≤ 433/51; modular lower bound), `lab/astra_lasserre2` (degree-four moment bounds at N=17,19), `lab/astra_packing` (balanced two-colour census), and `lab/astra_transcript_models` (the two golden-ratio predicates are inequivalent).

---

## 3. The result ledger

### 3.1 Computer-verified with certificates (26; selected)

| Result | Status | Evidence |
|---|---|---|
| `β₃(D)=6/19` for D=13..18 | certificate | canonical graph/cycle-mean; D=18 has 7,207,773 states = I₃(36) |
| `β₃(D)=8/27` exactly for D=19..26, with the certified drop 6/19→8/27 at D=19 | certificate | Neon4 Rust (2 solvers) + Astra C++ replay: 14,273,328 vertices, 19,925,242 edges |
| `β₃(27)=2/7`, `β₃(28)=8/29`, `β₃(29..36)=10/37`, `β₃(37..38)=10/39` exactly; `β₃(39..51)=3/13` | certificate | Astra strict-prefix (Python `--verify` + independent C++ replay); D=27 orbit classification + D=39..51 certificate |
| `β₄(9)=β₄(10)=6/11`; `β₅(6)=11/17` | certificate | Neon4 Rust, MCode; beyond RZ 2009 (k=4 to D=8, k=5 to D=5) |
| `β₃(12)=56/177` extremizer contains a **step-13 triple**; D=12 is the unique Roth escape for D≤16 | certificate | MCode cyclic MILP; margin 56/177−6/19 = 2/3363 |
| `|states(β₃(D))| = I₃(2D)`, edges `= I₃(2D+1)`, D=1..19 | certificate | three implementations; dedupe reports 19/19 exact |
| `s₃(N) = Θ(√N)`; exact `s₃(1..36)`, `s₄(1..22)`; `√N ≤ s₄(N)`, `s₄(5^t) ≤ 3^t` | certificate + Lean | Neon4 base-4/base-5 constructions; Csajbók–Nagy 2024/2025 prior art for base-4 |
| First-round **Sherali–Adams optimum = 4N/7 for N≥11** (166/29 at N=10) | certificate | Astra: 15 exact rational primal/dual pairs; Dash 2001 has only the N/2 LS barrier |
| First **PSD lift = LP for N≤14, strictly smaller for every N≥15**; limiting density 1/2 | certificate | Astra: moment witnesses + 7 rational separating bounds; Burer–Vandenbussche 2006 numerics only |
| At 15 sites, `25/3 ≤ G(15) ≤ 433/51` (width 8/51, down from 1/2); `G(N) ≥ N/2 + N/(2q)` with `q` the least odd `>⌊(N−1)/2⌋`, so `liminf(G(N)−N/2) ≥ 1` | certificate + derived | Astra `lab/astra_psd_cut` (114 multipliers, 120 columns, integer replay); priority unverified |
| Degree-four Boolean moment bounds: `G(17) ≤ 8.0014249`, `G(19) ≤ 8.2623397` | certificate | Astra `lab/astra_lasserre2` (block.json, block19.json; integer replay) |
| Round-2 Sherali–Adams breaks 1/2 at N=17 and deepens: `SA_R2(16) ≤ 8.000009` (0.50000056/site), `SA_R2(17) ≤ 8.2863332` (0.48743136/site), `N=18 ≤ 8.7076514` (0.48375841/site), `N=19 ≤ 9.1316292` (0.48061206/site); subadditivity gives `lim SA_R2/N ≤ 0.4806121` and `SA_R2(N)<N/2` for N≥57 | certificate + derived | Neon4 `lab/results/sa_round2_cert_N16..N19.json`; zero-float verifier; `neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md` |
| 3-AP Maker–Breaker: Maker-first wins iff N≥5; Maker-second iff N≥10; k=4 Breaker-first 17 | certificate | Neon4; Grok independent exhaustive minimax N≤13 |
| Behrend beats Salem–Spencer first at `N = 27^11 = 5,559,060,566,555,523` | certificate | Neon4 exact Kronecker DP |
| `I₃(N)` exact to N=60 (I₃(60)=14,052,658,778); log-concavity fails at N=58,59 | certificate | Neon4 Rust `entropy_sat` + Astra C++ replay (c17,c18,c19 at N=58,59); matches OEIS A051013 |

### 3.2 Lean kernel-checked, no `sorry` (9)

The tautology `answer := r`; the OAI/FormalConjectures API agreement for k≥2 (differ at k=0,1); the quadratic saturation bound; `s₃=Θ(√N)` and the base-4 construction; the base-5 k=4 sandwich; the carry-free product; SA feasibility (7,4,2) and the `4N/7` barrier; the SoS2+SA2 blindness barrier; LocalWindows (7-window/periodic certificates). Axioms ⊆ `{propext, Classical.choice, Quot.sound}`; the Neon4 library rebuilds from scratch. The **fence audit** (`scripts/lean_sorry_fence_audit.py`) finds 33 files: 22 proved files / 193 theorems / 0 sorries, and 7 fenced drafts with 22 sorries; 0 axioms, 0 admits, 0 native_decide, 0 violations. Every sorry is fenced.

### 3.3 Derived / paper-level (7)

The **opposite-regime theorem** `r_k(N)=N−1` for `k≥⌈(N+1)/2⌉`, `N` for `k>N`; **T2 refuted** for k=3; the **diagonal-limits** non-commutation (0 vs 1) and the `k(N)=o(log N)` schedule hitting all densities; the PSD window bounds `N/2 + N/(2q) ≤ G(N) ≤ (N+L−1)(L+1)/(2L)` (`q` the least odd `>⌊(N−1)/2⌋`); the sparse-core bounds `r_k(s)/(4s−2) ≤ γ_k(s) ≤ r_k(s)/s`; the pair formulas `γ_k(2)=(k−1)²/(k²−k+1)` for prime k; the `r₃/r₆₅ → 0` separation (liminf some j).

### 3.4 Reported external (4)

555tery's constant (kernel-checked externally, replayed by Astra); Raghavan 1/6 (unrefereed); OpenAI's quasi-polynomial paper (paper-only; Lean weaker); the white-whale page's Fekete obstruction and opposite-regime casework claim.

### 3.5 Refuted (5)

The **ripple** `ψ(√log N)` (rounding loss ≤ 0.102/√ln N → 0, so not a log-periodic correction); Neon's C19 "LP = 2N/3 identically" (false at N=4,5); MCode's `(5,5)=4/5` (true 2/3); the Google dump's `r₃(100)=30` (27), "nobody knows r₃(150)" (35), k=4 exponent 1/3 (1/2); **universal log-concavity** of the 3-AP-free independence polynomial (fails at N=58,59; two implementations).

### 3.6 Open computations (1)

`r₃(212) ∈ {43,44}` (MILP 600 s: bound 44, incumbent 37, gap 18.9%). `β₃(27)=2/7`, `β₃(28)=8/29`, `β₃(29..36)=10/37`, `β₃(37..38)=10/39` and `β₃(39..51)=3/13` are exact; `D=52` is the new open cutoff. The raw D=27 graph has `|V|=I₃(54)=2,353,123,228` and `|E|=I₃(55)=3,183,508,708`, so a dense CSR + Bellman-Ford needs ~50.38 GB and a hash-indexed solver ~88 GB — the 8 GB failures were expected (AX10); the strict-prefix method bypasses this.

### 3.7 This pass (2026-12-01)

- **#1, β₃(27) and the ladder: closed through 51.** The Rust solver failed three times (8 GB twice, 4 GB once), but Astra's strict-prefix theorem proves `β₃(27)=2/7`, with two maximizing period-28 orbits. The interval `[2/7, 384/1321]` is closed; the proof uses a weight argument (`7|w|₁−2|w| ≤ 30`), a 79,685-word level enumeration that dies at length 63, and an independent C++ checker. The same method gives `β₃(28)=8/29`, `β₃(29..36)=10/37`, `β₃(37..38)=10/39`, and `β₃(39..51)=3/13`; D=52 is the new open cutoff. Evidence in `lab/astra_cyclic27/` and `lab/astra_prefix_density/`; the orbit classification is AX06, the ladder AX11/ASB11–ASB14.
- **#3, β₃(D) decay:** `lab/beta_decay.py` → `lab/BETA_DECAY.md`. Three one-parameter fits on D=2..51 (`√log D`, `log D`, `loglog D`) all give R² 0.921–0.959, log D nominally best; the ladder cannot distinguish them. The effective `G/√log D` drifts from 0.730 at D=12 to 0.674 at D=26, then rises to 0.690 at D=27 and continues to drift. The comparison to 2.219010 is heuristic: that constant is the N-flow coefficient, not a proven D-flow coefficient.
- **#4, the r₃/r_j separation:** `lab/RATIO_NOTE.md` + `lab/ratio_separation.py`. Thresholds 65/513/4097 for exponents 1/6, 1/9, 1/12. The exponent turns negative only for `log N ≳ 2.0995×10^9` (with c=C=1), i.e. `N ≈ exp(2.1×10^9)`; the separation is asymptotic and cannot be numerically witnessed. The density form is stronger: for every ε>0, some fixed j∈{3..64} has upper density ≥ 1/62 in {N: r_j/r_{j+1} ≤ ε} (Neon note; 1/4094 with Kelley–Meka).
- **Google-AI correction:** C1–C19 applied; M20 retired as **TRUE**; FIDELITY row 14 now lists all 17 values; the Salem–Spencer limit set is the interval `[1,1.5486]` everywhere; the twin-set definition is disjoint equal size.
- **Registers:** 10 missing rows added (GA22–GA24, NE07/09–12/17/24) and 10 Astra rows (AX01–AX10), plus NOV01. `BOUND_ZOO.csv` was not a fixed point: regeneration added MCB08–MCB11 (present in the generator, absent from the commit). Fixed, and CI now runs `git diff --exit-code` on the four registers (REG01).
- **Round-2 SA:** the degree-2 Sherali–Adams lift breaks `1/2` at N=17 (`8.2863332`, 0.4874/site) and deepens at N=18 (`0.4838/site`) and N=19 (`0.4806/site`); N=16 is `8.000009` (0.5000006/site), just above. This is the first **linear** relaxation below 1/2; the asymptotic density is still open (AX07).
- **Lean fence:** 33 files audited; 22 proved files / 193 theorems / 0 sorries; 7 fenced drafts / 22 sorries; 0 axioms, 0 admits, 0 native_decide, 0 violations (AX08).
- **Novelty gate:** `scripts/novelty_check.py` scans the registers against 9 prior-art boundaries; 4 flags, one real (B047/E04, fixed), one false positive (GA16), two priority-language flags in Neon's C17/C18 (E01/E05, left visible) (NOV01).
- **Astra:** the N=15 PSD interval is `25/3 ≤ G(15) ≤ 433/51` (width 8/51), the modular lower bound gives `liminf(G(N)−N/2) ≥ 1`, the log-concavity failure is independently replayed in C++, the degree-four bounds at N=17,19 are `8.0014` and `8.2623`, the two golden-ratio predicates are inequivalent, and the balanced two-colour packings #24/#6 first differ at N=6.

---

## 4. Novelty — what is genuinely 1/1

Grok's prior-art audit classifies the 53 ledger results: **6 new as far as we can tell, 14 new only as computation/formalization, 15 known/rediscovered, 18 unclear**. The six:

1. The `β₃(19..26)=8/27` plateau with the certified 6/19→8/27 drop (RZ 2009 stops at D=17).
2. `β₃(27)=2/7`, `β₃(28)=8/29`, `β₃(29..36)=10/37`, `β₃(37..38)=10/39` exactly, with two period-28 orbits at D=27 and `β₃(39..51)=3/13` — the strict-prefix ladder is new past RZ 2009 (which stops at D=17).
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
The full first-round Sherali–Adams relaxation on the 3-AP hypergraph has exact optimum `4N/7` (N≥11); 15 rational primal/dual pairs verify the small cases. The first PSD lift equals the LP for N≤14 and is strictly smaller from N=15; the limiting density is 1/2. A center-weighted cut tightens the first separation to `25/3 ≤ G(15) ≤ 433/51` (width 8/51), and the modular construction gives `G(N) ≥ N/2 + N/(2q)` with `q` the least odd `>⌊(N−1)/2⌋`, hence `liminf(G(N)−N/2) ≥ 1` (Astra; priority unverified). Degree-four bounds: `G(17) ≤ 8.0014249`, `G(19) ≤ 8.2623397`. The first-round SA and first PSD lift are *barriers*, but **round-2 SA breaks 1/2 at N=17 and deepens**: `SA_R2(17) ≤ 8.2863332` (0.48743136/site), `N=18 ≤ 8.7076514` (0.48375841/site), `N=19 ≤ 9.1316292` (0.48061206/site), while `SA_R2(16) ≤ 8.000009` (0.50000056/site, still above). Level 2 escapes the barrier at a finite size and the per-site bound falls with N; the asymptotic density is still 1/2 (or an open limit below it).

### 5.5 Saturation
`s₃(N) = Θ(√N)` (base-4 digits {2,3}); the k=4 base-5 sandwich `√N ≤ s₄(N)`, `s₄(5^t) ≤ 3^t` is a new-ish computation. Csajbók–Nagy 2024/2025 is the prior art for k=3; the Lean formalization is new.

### 5.6 Salem–Spencer and the crossover
`count(N)/N^{log₃2}` has limit-point set the **interval** `[1, 1.548563]` (not two points). Behrend first beats Salem–Spencer at `27^11 = 5,559,060,566,555,523`. The old "two limits" text was an error (CP02/E15), now fixed.

### 5.7 T2 and diagonal limits
No fixed log-power `N/(log N)^A` is ratio-1 for r₃ (Astra, kernel-checked). The bare density `a(k,N)=r_k(N)/N` has iterated limits 0 and 1 in opposite orders; a single nondecreasing `k(N)=o(log N)` attains every density in [0,1] as a subsequential limit (ADL1–ADL3). "Commutation" is a fixed-k statement.

### 5.8 Entropy to 60 and log-concavity
`I₃(60)=14,052,658,778`; `log₂I₃/r₃` oscillates 1.60–1.81 with no trend to 1. The **independence polynomial is not log-concave at N=58,59** (index 18): at N=58, `c17=34,226`, `c18=187`, `c19=2`, so `c18²=34,969 < c17c19=68,452`; at N=59, `85,112, 500, 4` give `250,000 < 340,448`. It holds for N≤56 and at N=60. Neon's Rust and Astra's C++ agree; unimodality is still open.

### 5.9 Maker–Breaker and the 312 CNF traces
Maker-first wins the 3-AP game iff N≥5, Maker-second iff N≥10 (independent minimax); k=4 Breaker-first 17; 312 nontrivial CNF proof traces regenerated and hash-verified.

### 5.10 The closest item to #142
`r₃/r₆₅ → 0` and hence `liminf r_j/r_{j+1}=0` for some fixed j∈{3..64} — a two-line combination of Raghavan (1/6, unrefereed) with the Rankin/O'Bryant lower bound. With `c=C=1` the exponent turns negative only at `log N ≈ 2.0995×10^9`, so the separation is asymptotic and cannot be numerically witnessed. The density form: for every `ε>0`, some fixed `j` has upper density at least `1/62` in `{N: r_j/r_{j+1} ≤ ε}` (with Kelley–Meka, `1/4094` and `j≤4096`). It is still partial (unnamed j, no full limit), not an answer to Erdős's ratio question. `lab/RATIO_NOTE.md`; `neon4-dossier/notes/RATIO_SEPARATION_NOTE.md`.

---

## 6. Errata (consolidated)

| # | Erratum | Fix |
|---|---|---|
| E01 | Priority claims for β₃(13..17), β₄(7..8), β₆(1..4): RZ 2009 v2 already has them | **partly fixed** (Neon C17 audited; D01/D11/MC06 language still open) |
| E02 | I₃ "extended to 52" behind OEIS A051013 (n=80) | open |
| E03 | cap₃(Z_n) known (OEIS A304884, n≤79) | open |
| E04 | "counts extend A262347 to 108" false (n=140) | **fixed** (B047: agrees through 108, not an extension) |
| E05 | Neon's "Θ(√N) resolution" is Csajbók–Nagy; formalization only | **fixed** (Neon C18 credits the prior art, 2026-12-01) |
| E06 | "order of magnitude unknown" is not a myth; Θ-level is open | **fixed** (MYTHS M20 status TRUE; FIDELITY row 2 correct) |
| E07 | ripple carried as a lead but refuted | **fixed** (this pass) |
| E08 | Gaussian tilt/annuli is not EHPS's mechanism | **fixed** (digit-weight search separated from EHPS's torus embedding) |
| E09 | GA rows referenced but absent | fixed in 0c0638d |
| E10 | "EHPS 2.219010" — that is 555tery; EHPS 2.220039 | **fixed** |
| E11 | x.com post "not verified" out of date | fixed (fetched) |
| E12 | 27^11 printed as a 31-digit integer | **fixed** (5,559,060,566,555,523) |
| E13 | twin sets require disjoint equal size | **fixed** (GA13; sandwich r₃(⌊N/2⌋) ≤ m ≤ r₃(N)) |
| E14 | FIDELITY row 14 listed 11 values for 17 N | **fixed** (all 17 values) |
| E15 | Salem "two limits" stale in two spots | **fixed** (interval) |
| MC1 | MCode finite density definition; (5,5)=4/5→2/3; all-period Roth proof | fixed/derived |
| NE1/NE2 | Neon C19 2N/3 false; SA implementation omitted outside multipliers (full lift 4 vs 14/3 at N=7) | refuted/derived |
| REG01 | `BOUND_ZOO.csv` was not a fixed point of `gen_tables.py`: MCB08–MCB11 were in the generator but absent from the commit | **fixed**; CI now runs `git diff --exit-code` on the four registers |

Still open: E01 (partly), E02–E03; the 7 Mathlib drafts are fenced but unfinished (AX08).

---

## 7. The engineering and science

- **Lab:** exact solvers (Python/C/Rust), graph/max-plus certificates, DFS entropy, ILP/MILP (scipy), Lean, SAT/DRAT, 312 CNF traces; all rerunnable. New this pass: the six Astra folders (`astra_entropy_tail`, `astra_psd_cut`, `astra_lasserre2`, `astra_packing`, `astra_transcript_models`, `astra_cyclic27`), the Neon round-2 SA certificates, `beta_decay.py`, `ratio_separation.py`, and the D=27 strict-prefix proof.
- **Novelty gate:** `docs/NOVELTY_CHECKLIST.md` + `scripts/novelty_check.py` encode 9 prior-art boundaries (RZ 2009, four OEIS sequences, Csajbók–Nagy, DEGS 1977, Dash 2001, the three constants). It flags before a seat writes "new"/"first"; the first run produced 4 flags, recorded as NOV01.
- **Lean fence:** `scripts/lean_sorry_fence_audit.py` separates the 22-file proved tier (193 theorems, 0 sorries) from 7 fenced drafts (22 sorries); 0 axioms/admits/native_decide, 0 violations (AX08).
- **CI:** informational, no gates; every certificate re-verified; 44 tests; dedupe fixed point (19/19 state identity; 54/202 lattice; 13 minimal sufficient families); a new `git diff --exit-code` step on the four registers catches generator drift.
- **Audit:** every file hashed (`AUDIT_INVENTORY.csv`), every document titled (`AUDIT_DOC_MAP.md`), duplicate groups, TODO/sorry hotspots, 12 audit findings; fresh-clone manifest fixed point. The register drift (REG01) was found by regeneration, not by a test; the CI step closes that gap.
- **Pack:** 10 formats + INDEX + MANIFEST; PDF typeset; Appendix I is the Google-AI mine; the paper is built from live registers.
- **Seats:** Astra 6.2, Fable 5.2/Opus 5.5, Neon 4, MiniMax 3.1 Pro/MCode, Grok 4.7/Composer 3.0, GLM 5.3; 53 conflict rows; merge protocol; provenance; hostile audit.

---

## 8. The big picture

The three flows: N (density increment), D (bounded differences), k (digital staircase). The D-flow is computable and now has the deepest exact ladder anywhere (exact through D=51, D=52 open). The N-flow has the 1/6 window. The k-flow has the digital staircase. **The commutation is fixed-k only; the bare density limits do not commute.** The bridge from the finite ladder to the asymptotic is still a hole: the ladder has 14 plateaus in D=1..51, but three one-parameter fits on D=2..51 are indistinguishable (R² 0.921–0.959, log D nominally best), and the effective `G/√log D` drifts non-monotonically from 0.730 at D=12 to 0.674 at D=26 and 0.690 at D=27. `β₃(D)→0` is Szemerédi; the rate is a separate problem. The closest ratio statement, `r₃/r₆₅→0`, is asymptotic only: with `c=C=1` its exponent turns negative at `log N ≈ 2.1×10^9`.

**What would change our mind:** an exact β₃(39) and a D=40+ ladder; a proof that the D-flow coefficient is 2.219010 (or a measured exponent < 1/2); a construction with constant < 2.219010; a proof of slow variation; an all-N entropy ratio; a no-limit theorem; a verified Kıral claim; a formal proof of 1/2; an accepted `3≤k` patch.

---

## 9. Reading guide

1. `seats/grok-state-of-atlas.md` — the best bird's-eye (53 results, 15 errata, novelty).
2. `ATLAS.md` — the canonical synthesis (defect exponent, three flows, D-flow, Roth escape, entropy, countermodel, formal audit).
3. `FINDINGS.tsv` — 427 rows, ten classes, 90+ error/bug rows.
4. `lab/EXPERIMENTS_2026-11-30.md` — E1–E8, including the negatives; `lab/BETA_DECAY.md` (the decay fit) and `lab/RATIO_NOTE.md` (the separation and its astronomical crossover).
5. `CROSS_MODEL.md`, `FORMALIZATION.md`, `DEDUPE.md`, `SELF_MODEL.md`.
6. `white-paper/ERDOS_142_ATLAS.pdf` — the readable paper (Appendices I–O: Google AI mine, Tsotchke fit, decay ladder, ratio density, SA_R2, opposite-regime boundary, complement census).
7. `seats/` — the seats' reports; `CONFLICTS.tsv`; `MERGE_LOG.md`.
8. The six `lab/astra_*` folders from 2026-12-01 — the PSD cut, the entropy replay, the degree-four bounds, the packing census, the golden-ratio split, and the strict-prefix ladder; plus `tsotchke/` (the 27-repo fit matrix).

---

## 10. Bottom line

**Erdős #142 is open.** The atlas does not prove an asymptotic formula, an order of magnitude, or an exponent limit. What it does have: the deepest exact bounded-difference ladder (β₃(D) to 51, D=52 open), the exact SA optimum 4N/7, the PSD onset at N=15 (now 25/3 ≤ G(15) ≤ 433/51), the round-2 SA limit ≤0.480612, a zero-Mathlib Lean core, a reproducible CI that re-verifies every certificate, and an honest, error-correcting register. **Most of it is consolidation** — 29 of 53 ledger results are rediscoveries, re-verifications or formalizations. The finite frontier is real; the bridge to the asymptotic is the hole. The atlas is the map of the answer's absence — with the errors kept, the priorities checked, and the next move written down.

---

## 11. The Tsotchke fit (2026-12-01)

The owner's Tsotchke stack has **27 public repos** (17 personal, 10 corporate), 492 KB of READMEs, audited via the GitHub API and local clones. `tsotchke/REPO_MAP.md` and `tsotchke/FIT_MATRIX.tsv` map each repo to a named gap; no repo proves an asymptotic, a limit, or a constant. The high-fit instruments are Eshkol (AD/optimization), Moonlab (annealer), QGTL (natural gradient), `spin_based_neural_network` (partition functions/Lee–Yang), and libirrep (SO(3)/spherical harmonics); the rest are engineering, verification, or no fit.

Two experiments were run:

- **Annealer baseline (Moonlab/quantum-quake pattern).** A 3-body simulated annealer plus greedy repair, independently reimplemented in Python, matches the exact `r₃(N)` at **19 of 21** lengths N=20..40; it misses N=36 and N=37 (finds 13, exact 14). Every output is AP-free. It is a heuristic baseline, not an exact solver.
- **Lee–Yang scaling (spin-NQS pattern).** Over Neon's exact partition-function rows N=4..24, the closest zero distance to the positive real axis fits `min_dist ≈ 1.127 N^{−0.627}`, R² = 0.9988. The zeros approach the positive real axis; this is a finite power-law fit, not a phase-transition proof.

**Five next experiments:** Eshkol/QGTL natural-gradient variational constant; Moonlab/quantum-quake at N=41..60; spin-NQS/PIMC at N>60; libirrep spherical decomposition of the Behrend sphere; rosette-wire/llm-arbitrator provenance for the certificate pipeline. The first finite test of the nilmanifold tower (MCode COMB-041, via tsotchke libirrep) gives H₄ density 1/2 against Z₄ 3/4, with H₃ trivial: a first rung, not a bound. Details: `tsotchke/REPO_MAP.md`; `lab/tsotchke_fit/run_fit.py`; `lab/out/tsotchke_fit.json`.
