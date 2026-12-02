# Idea mine — Erdős #142 from the Google AI dump

The dump's value is **breadth of analogy**, not correctness. Below, every lead is labelled: **[load-bearing]** (already in the canonical atlas or a direct research programme), **[new]** (not yet in the atlas), **[speculative]** (frame only), **[caution]** (a claim to distrust). First experiments are deliberately small and reproducible.

---

## A. Ten load-bearing leads

### A1. The formula class is the problem [load-bearing]
The dump's Lean-loophole section is correct: the formal statement is satisfied by `f := r`. Its "elementary function" fix (constants, N, +, ×, exp, log) is the right *direction*; the repo's `Formula` grammar and Astra's `FormulaAudit` make it precise. **The dump misses the diagonalization theorem**: no countable grammar captures every sequence, so the class is a *choice*, not a discovery.
**First experiment.** Compare the `Formula` grammar against FormulaAudit on three candidates: `N/log N`, `N exp(-c√log N)`, `N exp(-c(log N)^{1/6})`; check which are expressible and which are excluded by the T2 refutation.

### A2. The defect is a four-target hierarchy [load-bearing]
The dump separates "shape", "constant", "sub-leading correction", "1+o(1)" in block 6/10. That is the repo's four targets (exponent, constant, multiplicative, relative). It correctly notes that a factor 2 or a `log N` fails the ratio test.
**First experiment.** For each published bound, tag the target it reaches; no row may claim more than it proves.

### A3. The integer-dimension ripple `ψ(√log N)` [refuted by GR97/98 — kept as a lesson]
The dump's most original idea: the optimal Behrend dimension `d*(N)` is real, but the construction uses an integer `d`; rounding creates a bounded log-periodic correction `ψ(√log N)`. If `ψ` has no limit, no smooth formula exists (T4). **Refuted (GR97/98):** the rounding loss is ≤ 0.102/√ln N → 0, so no log-periodic `ψ` survives. **Refuted (GR97/98):** the rounding loss is ≤ 0.102/√ln N → 0, so no log-periodic `ψ` survives.
**First experiment.** Compute the Behrend/annulus construction size for all integer `(d, M)` with `M^d ≤ N` for `N ≤ 10^9`; plot `log(size) − (−c√log N)` vs `√log N mod 1`; look for periodic structure. Use `lab/behrend.py` or Neon4's exact sphere counts.

### A4. The variational constant [new]
The dump frames the optimal Behrend constant as an infinite-dimensional convex optimization over probability measures (maximize entropy for fixed second moment; the sphere is the unique `L²` optimum). This is a *constructive* route to the constant, not just a bound.
**First experiment.** Solve the finite-dimensional version: optimize a probability vector on `{0,…,M−1}^d` with fixed `∑x_i²` and maximize entropy; compare the resulting constant with 2.219010. This is a convex program (or a Bregman projection) at small `d`.

### A5. Gaussian tilt / annuli / asymmetric mixed-radix [speculation]
Not EHPS's mechanism: they use a random torus embedding with a 2-D block of measure 7/24 (arXiv 2406.12290; GR99). Keep as an independent search space, labelled speculation: truncated-Gaussian digit weights, thickened shells, asymmetric carry control.
**First experiment.** For `d ≤ 8`, `M ≤ 64`, search digit-weight vectors (Gaussian tilt, two-block asymmetry) and compute the AP-free size; compare to the uniform sphere.

### A6. Slice rank is a finite-field phenomenon [load-bearing]
The `F_3^n` proof (`T(a,b,c)=∏(1−(a_i+b_i+c_i)²)`, slice rank ≤ 2.756^n) is correct for the finite field; it does **not** transfer to `Z` because there is no bounded-degree tensor decomposition over the integers (the carry/Archimedean obstruction).
**First experiment.** State the precise obstruction as a lemma: any degree-2 polynomial identity over `Z` that vanishes on the diagonal must have a term with a large coefficient; test at `n=3,4` by exhaustive rank computation.

### A7. Ruzsa's classification: `x+z=2y` is the singular equation [load-bearing]
The dump's block 12 says the AP equation is the degenerate translation-invariant equation; the repo's `PORTALS` and `ATLAS` §3.5 say the same (the D-flow is a local shadow; the generic Ruzsa power-law does not apply).
**First experiment.** Build the crosswalk: sum-free (solved), Sidon (`√N`), AP (open), polynomial progressions (O'Bryant), and mark which are translation-invariant, which are degenerate, and which have a Behrend-type construction.

### A8. The nilsequence / inverse-theorem tower [load-bearing]
`U²` (quadratic) for k=3, `U³` (nilsequence) for k=4, `U^{k−1}` for general k; each level has a quantitative inverse theorem with a different loss. The dump's tower is a good map of *why* k≥4 is harder.
**First experiment.** Tabulate the loss at each level (Manners, LSS, OpenAI) vs the construction exponent; identify the first level where the loss is worse than the target.

### A9. The statistical-physics analogy [speculative]
3-APs as a frustrated antiferromagnet; the overlap-gap property (Neon4 already probed it at N=15,27); the Parisi/Replica heuristic. Useful for *conjectures*, not proofs.
**First experiment.** Compute the 1-swap/2-swap overlap distributions for `N ≤ 40` (Neon4's probe) and test whether the extremizers cluster (OGP) or form a single connected component.

### A10. The Lean/AI benchmark layer [load-bearing]
The Left to Solve episode and Bloom's loophole are a *sociological* fact: the problem is now a benchmark for formalization. The repo's `FORMALIZATION.md` and `lean/` are the artifact.
**First experiment.** Submit the `3≤k` patch upstream; record the acceptance/rejection and the reviewer's wording. That is the real test of the benchmark's specification.

---

## B. The 25 unorthodox variants (block 26–33)

The dump's "25 genuinely unstudied objects" are mostly **metaphors with a formalizable core**. List them, with a one-line verdict; none is in the literature as stated, and none is a theorem.

| # | Variant | Core object | Verdict |
|---:|---|---|---|
| 1 | Klein-bottle APs | reflection-twisted midpoint `(2N+2)−(a+c)=2b` | formalizable; test small N |
| 2 | Zeckendorf / golden-ratio spheres | Fibonacci numeration + sphere | formalizable; carries explode — test size |
| 3 | Holographic boundary | avoid midpoints from `A` and `A^c` | formalizable; likely tiny |
| 4 | Hurwitz quaternion spheres | 4-square theorem + non-commutative order | formalizable; `Θ(N^{1/2})` packing |
| 5 | Self-deleting dynamic APs | cellular automaton removing midpoints | simulation |
| 6 | Twin sets | mutual blindness: `2B ∩ (A+A)=∅`, `2A ∩ (B+B)=∅` | formalizable; new extremal pair |
| 7 | Stern–Brocot mediants | Farey mediants instead of `(a+c)/2` | formalizable |
| 8 | Chameleon moduli | avoid APs mod every large prime | formalizable; smoothness constraint |
| 9 | Parity-locked APs | alternating parity progressions | formalizable |
| 10 | LP relaxation gap | `r_3^{LP}(N)` vs `r_3(N)` | **already in the repo** (H01/M09) |
| 11 | Digit-mirror palindromes | `a + rev_b(c) = 2b_mid` | formalizable |
| 12 | AM–GM hybrid | multiplicative-additive midpoint | formalizable |
| 13 | Self-encoding sets | gap sequence also 3-AP-free | formalizable; fixed point |
| 14 | Collatz-orbit APs | `3x+1` preimage progressions | simulation |
| 15 | Persistence barcode entropy | topological persistence of `r_3` | speculative |
| 16 | Cantor dual-complement | self-dual dust | formalizable |
| 17 | Spectral-gap Laplacian | regularized extremal sets | formalizable (SDP) |
| 18 | Surreal / nim-value APs | Conway game values | speculative |
| 19 | Fibonacci-shift dynamics | golden-mean shift | formalizable |
| 20 | Self-avoiding order-dependent APs | permutation-dependent | formalizable |
| 21 | Braid-word APs | non-abelian progressions | speculative |
| 22 | CF-convergent Diophantine APs | convergents as steps | formalizable |
| 23 | Quantum-walk amplitudes | interference progressions | speculative |
| 24 | Asymmetric hypergraph Ramsey | `r_3^{asym}(N,p)` | formalizable |
| 25 | Gödel prime-exponent APs | `Ω(n)` dual progressions | formalizable |

**Recommended first three:** #6 (twin sets: the dump requires disjoint `A, B` of equal size `m`; `A ⊆ [1,⌊N/2⌋]` and `B = A + ⌈N/2⌉` give `r₃(⌊N/2⌋) ≤ m(N) ≤ r₃(N)`, so the Behrend-growth question is answered and only exact finite values remain), #10 (LP gap — already in the lab), #24 (asymmetric Ramsey — connects to the Maker–Breaker game).

---

## C. The "monster hybrid" (block 34–35)

The dump's best synthetic proposal: **Lasserre/SoS relaxation + sliding-window local-density inequalities + shell-symmetry constraints**, intended to force the pseudo-expectation to "discover" the Behrend sphere.

**Verdict.** Speculative, but the first experiment is concrete: for `N ≤ 20`, solve the level-2/3 Lasserre relaxation with and without sliding-window constraints `∑_{x∈I} x_x ≤ r_3(|I|)` for windows `I`; compare the bound to `r_3(N)`. If the window constraints close part of the gap, the hybrid has content.
**Connection.** The repo's H01/M09 says the level-1 LP is linear (useless); this is the natural next rung.

---

## D. New portals from the white-whale page

| Portal | Claim | Status | First experiment |
|---|---|---|---|
| **Fekete obstruction** | subadditivity cannot guarantee the constant at the `√log N` scale | reported/derived (Opus 5) | write the Fekete lemma at scale; identify exactly which limit it gives and which it does not |
| **Opposite regime** | `N` bounded in terms of `k`: exact `r_k(N)` but arithmetic (mod-2, mod-6) casework | reported/derived | compute exact `r_k(N)` for `N ≤ 20`, `k ≥ N`; classify the casework |
| **Szekeres 1936** | a conjectured formula was disproven six years later; no candidate in print since | reported | find the primary 1936/1942 sources; add to `MYTHS.md` |
| **5/41** | Bloom–Sisask announced a 5/41 exponent | reported | locate the announcement; if real, it is a historical step between 1/9 and 1/6 |

---

## E. Cautions (do not carry these as facts)

- `r_3(100)=30` — false (27).
- "Nobody knows `r_3(150)`" — false (35).
- k=4 lower exponent 1/3 — false (1/2).
- 1/12 as current — outdated (1/6 up to log-log).
- "Order of magnitude unknown" — coarse vs fine.
- "ZFC independence / Gödelian uncomputability" — speculation, no evidence.
- "The monster hybrid is lethal" — a hypothesis, not a result.

---

## G. First-experiment outcomes (2026-11-30)

| Experiment | Outcome | Status |
|---|---|---|
| E1 opposite regime | **Theorem:** `r_k(N)=N−1` for `k≥⌈(N+1)/2⌉`; `r_k(N)=N` for `k>N`. ILP confirms `N≤20`. The page's "mod-2/mod-6 casework" is not visible at the top. | derived |
| E2 twin sets | Trivial as stated (`A=B` → `2r₃`); **disjoint** version nontrivial: `N=24` gives 16 vs 20. | computer-assisted |
| E3 monster hybrid | LP + all local windows (full interval excluded) is **not tight** at many `N≤30` (gaps +0.67..+1.0); Lasserre/SoS needed. | computer-assisted |
| E4 sphere scan | No-carry digits `0..⌊m/2⌋−1`: effective `c` in **[2.14, 2.46]** for `N≤10¹⁵`, non-monotone, crossing below 555tery’s construction coefficient 2.219010. The earlier EHPS coefficient is 2.220039. The asymptotic constant is invisible at computational scales. | computer-assisted |
| E5 D=27 | Rust solver failed on an 8 GB allocation under load (twice); `β₃(27) ∈ [2/7, 384/1321]` stands. | problem |
| E6 entropy | **Exact to N=60** (Neon4 Rust run here for 53..60): I₃(60)=14,052,658,778; `log₂I₃/r₃` = 1.80, 1.73, 1.75, 1.77 for N=57..60 — still no trend to 1. **Log-concavity of the independence polynomial fails at N=58,59 (index 18).** | computer-assisted |
| E7 mixed radix | Per-decade best `c`: 1.749 (10³) → 2.328 (10¹²); 2.1933 at 10⁹ (below 2.219), 2.2355 at 10¹⁰ (above); no asymptotic improvement, the finite-size crossing repeats. | computer-assisted |

Details: `lab/EXPERIMENTS_2026-11-30.md`; raw: `lab/out/experiments*.json`.


1. It **confirms** the formula-class and Lean-loophole analysis (already canonical).
2. It **adds** four leads: the ripple `ψ(√log N)` (**refuted** in P1 Proposition 5.15 / `BehrendRounding.lean`: nearest-integer rounding loss is `≤ 0.1020149 / √(log N) → 0`), the variational constant, the Gaussian/annulus construction search (finite-scale heuristic only; asymptotic constant invisible at computational scales), and the monster hybrid.
3. It **contributes** two new portals from its own sources: the Fekete obstruction and the opposite regime (N bounded by k).
4. It **supplies** a cautionary set of stale numbers that the fidelity audit now blocks.

*The dump is a quarry; the atlas is the building.*
