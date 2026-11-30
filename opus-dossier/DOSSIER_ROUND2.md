# Erdős #142 — Opus lane, Round 2 ("keep going")

**Date:** 2026-11-29 (late session) · **Seat:** Fable/Opus (Claude Opus 5.5 via Antigravity) · **Status:** NOT peer reviewed; #142 OPEN; 0/1 retired.
**Labels:** [K] kernel-checked here · [X] exact computation · [N] float64 numerical_approximation · [P] paper proof here · [L] literature verified from primary source · [C] external claim · [R] recalled.

Round 1 (`DOSSIER.md`) is not modified except for cross-references. This file adds results and deduplicates against the shared atlas (`ATLAS.md`, `FRONTIER.md`, `FINDINGS.tsv` v0.1.0).

---

## 0. Dedup against the shared atlas (corecursive pass)

| Round-1 item | Already in atlas? | Disposition |
|---|---|---|
| O3 r₃ = o(r_k), k ≥ 65 | Yes: FRONTIER §"separation", plus "∃ j ∈ [3,64], liminf r_j/r_{j+1} = 0" | **Subsumed**; strengthened below (O6) |
| O4 step-bounded sandwich | Yes: D06 / ATLAS §3.1, with a sharper constant (1 + D/L_D) | **Subsumed** by the atlas version; keep ours as an independent derivation |
| Vacuity (F1) | Yes: S02, S22, ATLAS §10 (cites our Lean) | merged |
| G39 EHPS constant | Resolved by FRONTIER: 2√(log₂(24/7)) in base-2 form | **closed** |
| G40 O'Bryant | Resolved by FRONTIER (primary source link) | **closed** |
| G44 BLS "infinitely many n" | Superseded: Morris–Ortega–Rué (Jul 2026) give Θ for all N (FRONTIER) | **closed** (see SOURCE_AUDIT for verbatim) |
| O1 sparse defect / log density | Not stated for r_k in the atlas. Related: SCALE_COMPARISON's log-density-one cutoff theorem and the Pollard–Codex log-density-one counting theorem. **Audit (§9): Pollard–Codex uses the same engine (windowed)** | Method credit to Pollard–Codex and the classical literature. Our additions: the uniform-λ statement O1′ and the **kernel-checked** ℕ form |
| Ramp countermodel (atlas N01) | atlas | **Used** below to prove the no-go N02 |

---

## 1. O1′ — Regular variation holds at log-almost every scale  [P]

**Theorem O1′.** Let s: ℕ → ℕ be non-decreasing, 1-Lipschitz (s(N+1) ≤ s(N)+1), subadditive, with s(N) = N^{1−o(1)}. Then there is a set E ⊂ ℕ of **logarithmic density 0** such that for every compact K ⊂ (0, ∞),
$$\sup_{t\in K}\left|\frac{s(\lfloor tN\rfloor)}{t\,s(N)}-1\right|\longrightarrow 0\qquad (N\to\infty,\ N\notin E).$$
In particular this holds for **every r_k, k ≥ 3** (O'Bryant's lower bound gives N^{1−o(1)}). It also holds for the bounded-difference extremal functions f_{k,D}, which are subadditive.

**Proof.**
1. *Base 2.* Let g = log(N/s(N)) = o(log N). By subadditivity, D(N) := g(2N) − g(N) = log(2s(N)/s(2N)) ≥ 0. The parity-folding computation of DOSSIER §4 (which needs only Σ 1/(N s(N)) < ∞) gives Σ_{N≤X} D(N)/N = Σ_{X<M≤2X} g(M)/M + O(1) = o(log X). So E₂(ε) = {N : s(2N) < (2−ε)s(N)} is log-null.
2. *Base u = 2^a.* Write s(uM)/s(M) as a product of a doubling factors, each ≤ 2. If all are ≥ 2 − ε′, the product is ≥ u − ε. The exceptional set lies in ⋃_{i<a} {M : 2^i M ∈ E₂(ε′)}. Dilation by a fixed 2^i preserves log-nullity (the log weight grows by at most a factor 2^i), so E_u(ε) is log-null.
3. *All multiples at once.* Off E_u(ε), for every 1 ≤ m ≤ u:
   s(mM) ≥ s(uM) − s((u−m)M) ≥ (u−ε)s(M) − (u−m)s(M) = (m−ε)s(M), and also s(mM) ≤ m·s(M).
4. *Arbitrary N and t ∈ (0, 1].* Put M = ⌊N/u⌋ and m = ⌊tu⌋. Then tN ∈ [mM, (m+1)M + u). Monotonicity and 1-Lipschitz give s(⌊tN⌋) ∈ [s(mM), s((m+1)M) + u] and |s(N) − s(uM)| ≤ u. Since s(M) → ∞, the ratio s(⌊tN⌋)/s(N) lies within (1+2ε)/(u−ε) + o(1) of t, uniformly in t ∈ (0,1]. The preimage of a log-null set under N ↦ ⌊N/u⌋ is log-null.
5. *t > 1.* Write t = 2^b·σ with σ ≤ 1 and factor s(⌊tN⌋)/s(N) = [s(⌊σ·2^bN⌋)/s(2^bN)]·[s(2^bN)/s(N)]. Apply step 4 at the dilated scale 2^bN and step 2 with u = 2^b.
6. *One exceptional set for all ε and K.* Diagonal lemma for log density: given nested log-null sets E₁ ⊂ E₂ ⊂ …, choose X_j with Σ_{n≤X, n∈E_j} 1/n ≤ (log X)/j for X ≥ X_j, and set E = ⋃_j E_j ∩ (X_j, X_{j+1}]. Then E is log-null and each E_j \ E is finite. Use E_j := exceptional set for ε = 1/j and K = [1/j, j]. ∎

**Meaning for #142.** H1 (pointwise regular variation, round-1 O2) is *necessary* for every natural formula. O1′ shows it holds **except on a logarithmically negligible set of scales**, unconditionally. The remaining content of H1 is exactly the exceptional set.

**Novelty (G38 partial).** Two web searches (2026-11-29) found no statement of O1′ for r_k. The *method* is classical "pigeonholing in scales": the logarithmic-density exceptional sets of Tao-style entropy-decrement and "almost all scales" arguments, and Karamata-theory quantifier weakening (Bingham–Goldie–Teugels). Label: **specific statement not found; method classical; treat as likely folklore-level.**

## 2. N02 — The no-go: "log density" cannot be upgraded to "natural density"  [P] + [N]

**Claim.** Natural-density versions of O1/O1′ cannot be proved from the elementary properties (monotone, 1-Lipschitz, subadditive, almost multiplicative, deficit ≪ (log N)^γ).

**Proof.** Use the atlas ramp countermodel U(n) = ⌈n·e^{−Φ(log n)}⌉, Φ(t) = a((1+t)^γ − 1) + b·Σ_i min(1, max(0, t − 2^i)). Take ε = 0.3 and b = 0.5. Once the a-part is negligible, U(2n) ≤ 1.7·U(n) exactly when the window [log n, log n + log 2] overlaps the ramp [2^i, 2^i + 1] by at least ln(1/0.85)/b ≈ 0.325. That holds for n ∈ [0.692·e^{2^i}, 1.964·e^{2^i}]. At X = 1.964·e^{2^i} the bad set therefore has natural density ≥ 1 − 0.692/1.964 ≈ **0.648** for every i: upper natural density > 0. Its log density is ≈ 1.04·i/2^i → 0, consistent with O1′. ∎

**Numerics** (`lab/round2_lab.py`, [N]): U is monotone with increments ≤ 1 up to 4·10⁶, and subadditivity holds on all pairs ≤ 2500 and on 2·10⁶ random pairs. Bad-set natural density at X ≈ 1.96·e^{2^i} is **0.688** (ramp at t = 8) and **0.665** (t = 16); log density falls 0.43 → 0.30. Prediction: 0.648 (the earlier ramps add a little).

**Conclusion.** Within the elementary class, the exceptional scales are log-null and *cannot* be shown to be natural-null. Any upgrade must use the actual structure of AP-free extremizers. This sharpens the atlas's "no-go countermodel" (N01) into a statement about which density notion is attainable.

## 3. Sparse-defect theorem, kernel-checked  [K]

`Opus142.sparse_defect` in `lean/Opus142Vacuity.lean` (upstream verbatim definitions):
$$\forall a,b,J:\quad b^{\,\mathrm{bad}}\cdot r_k(2^J)\ \le\ a^{\,\mathrm{bad}}\cdot 2^J,\qquad \mathrm{bad}=\#\{j<J:\ b\,r_k(2^{j+1})\le a\cdot 2r_k(2^j)\}.$$
It needs only subadditivity (`maxCard_two_mul_le`) and r_k(1) ≤ 1 (`maxCard_le`). Combined with any lower bound r_k(2^J) ≥ 2^J·e^{−C·J^{1/n}}, it gives bad ≤ C·J^{1/n}/log(b/a). `#print axioms`: `[propext, Classical.choice, Quot.sound]`, exit 0, zero warnings.

## 4. O6 — An adjacent ratio tends to 0 along a set of positive upper density  [P from L]

Let L_N = log(r₆₅(N)/r₃(N)). Raghavan + O'Bryant give L_N → ∞. Write L_N = Σ_{j=3}^{64} ℓ_j(N) with ℓ_j = log(r_{j+1}/r_j) ≥ 0, and let j(N) be an index maximizing ℓ_j(N), so ℓ_{j(N)} ≥ L_N/62. The sets E_j = {N : j(N) = j} partition ℕ. Upper natural density is subadditive, so **some fixed j ∈ [3, 64] has d̄(E_j) ≥ 1/62**, and on E_j
$$\frac{r_j(N)}{r_{j+1}(N)}\le \exp\!\Big(-\tfrac{1}{62}\big(c(\log N/\log\log N)^{1/6}-C(\log N)^{1/7}\big)\Big)\to 0.$$
The same argument works with upper logarithmic density (possibly for a different j). This strengthens FRONTIER's "liminf = 0 along a subsequence" to **convergence to 0 along a set of upper density ≥ 1/62**. The identity of j is unknown.

**Conditional extension [C].** If OpenAI's Theorem 1.1 holds with exponent ε_k, then for every k there is K(k) = 2^{n−1}+1 with n > 1/ε_k such that r_k = o(r_{K(k)}). The same pigeonhole gives, for **every** k, some j ∈ [k, K(k)) whose ratio r_j/r_{j+1} → 0 along a set of upper density ≥ 1/(K(k) − k). Erdős's [Er80] remark would then be "answered on positive-density subsequences, at unknown indices, for every k". The consecutive question at a *named* index stays open.

## 5. A non-vacuous statement library  [K-typechecked]

`lean/Opus142Variants.lean` defines, against the verbatim upstream definitions, `RatioQuestion`, `SomeAdjacentLiminfZero`, `ExponentExists`, `LogAsymptotic`, `OrderOfMagnitudeBehrendType`, `ParametricAsymptotic` (a 4-parameter non-vacuous #142), and `RegularVariation` (H1). They are `Prop` targets only, with no `sorry`. Two sanity theorems are kernel-checked: `ParametricAsymptotic → ∃ f, r ~ f` and `ParametricAsymptotic → OrderOfMagnitudeBehrendType`. This is offered as a candidate upstream fix for F1/F7 (formal-conjectures issue not yet filed; owner's decision).

## 6. Metacognitive / adversarial notes (recursive self-audit)

- **Convergent re-derivation.** Three lanes independently reached log-density-zero exceptional sets: the scale-comparison cutoffs, Pollard–Codex counting, and our O1′. The common engine appears to be "a non-negative increment whose weighted sum telescopes to an o(log X) potential". When independent agents converge like this, the conclusion is probably real, but it is also a sign that the field's elementary tools have reached their limit: **log density is the natural ceiling of telescoping**, and N02 proves it is a hard ceiling within the elementary class.
- **What would break the ceiling:** pointwise information about extremizers (structure theorems), an AP-specific *superadditivity* (r(2N) ≥ 2r(N) − o(r(N)) for all N), or an independent approximant f with verified scales spaced so that f(n_{j+1})/f(n_j) → 1 (FRONTIER's spacing remark).
- **Self-check of round 1:** two of my round-1 items (G39, G40) were closed faster by other lanes, and O3/O4 were found independently elsewhere. Lane overlap was larger than predicted (round-1 G45 confirmed).
- **Lane map (for the merge):** Codex: δ_k(D) certificates and the half-extension game. MiniMax / OpenCode (`mcode-lab/`, now including MiniMax 3.1 Pro): cyclic-cap reformulation α_{k,D} = max_p cap_{k,D}(ℤ_p)/p. Neon 4 (`neon4-dossier/`): lattice-gas partition functions, Lee–Yang zeros, Maker–Breaker, Sprague–Grundy. GLM (root atlas): synthesis and FINDINGS. This lane: formal audit, Lean, density-notion boundaries, primary-source fidelity. **Unclaimed:** an AP-specific superadditivity inequality (G50), identifying O6's index, a heuristic model predicting β₃ (round-1 G42), and the reverse portal G62.

## 7. New ledger items (continuing round-1 numbering)

| ID | Class | Finding |
|---|---|---|
| G48 | gap | Pointwise H1 (regular variation) is exactly O1′'s exceptional set; open |
| G49 | blindspot | Natural-density upgrades of any telescoping result are impossible from elementary properties (N02); prior notes did not separate log vs natural density |
| G50 | gap | No AP-specific superadditivity inequality is known; it is the missing ingredient for upgrading O1′ |
| G51 | problem | O6's index j ∈ [3,64] is not identified; even its parity or power-of-two position is unknown |
| G52 | concern | O6's conditional all-k extension depends on the unrefereed OpenAI ε_k (paper-only) |
| G53 | issue | Upstream formal-conjectures has no non-vacuous variant; the Opus142Variants library is a candidate fix, not yet proposed upstream |
| G54 | concern | All Lean here is single-kernel, Mathlib-based, Lean v4.33.1 (upstream toolchain), not the six-kernel zero-Mathlib v4.35.0 standard |
| G55 | dilemma | Seat bookkeeping: the merge protocol assigns prefix `F` to the Fable seat, shared by Fable 5.2 and Opus 5.5; this lane uses `FO` ids in `seats/opus-report.md` to avoid collisions |
| G56 | gap | The O1′ framework applies verbatim to f_{k,D} (step-bounded) and to any subadditive N^{1−o(1)} extremal function; not yet cross-checked against SCALE_COMPARISON's proof for constant agreement |

## 8. Files added in round 2
- `lean/Opus142Vacuity.lean` (extended: `maxCard_le`, `badCount`, `sparse_defect`), `lean/lean_output.txt`
- `lean/Opus142Variants.lean`, `lean/variants_output.txt`
- `lab/round2_lab.py`, `lab/round2_results.json`
- `round2/SOURCE_AUDIT.md` (primary-source audits: Kıral, Raghavan, Pollard–Codex, MOR, BLS, LeanAPAP) — by a delegated auditor, see §9
- `seats/opus-report.md` (seat claims for the GLM merge)

## 9. Source audit results
Full report: `round2/SOURCE_AUDIT.md` (315 lines, 21 findings R2-K/R/P/B/L). Sources and text extracts are in `round2/sources/` with SHA-256; the Kıral PDF's MD5 matches Zenodo's.

| Source | Verdict | Key facts |
|---|---|---|
| **Kıral**, Zenodo 24643030 (2026-11-29) | **unverified** | Thm 1.2: r₃(N) ≤ C·N·exp(−c(log N)^{1/6}). It removes Raghavan's (log log N)^{−1/6}; exponent unchanged. New step: split on the spectral L²-mass Q (local Chang lemma vs L² increment), giving total rank O(L⁵/log L) and log N ≤ C·L⁶. A line-by-line audit of the new lemma (3.2), Prop 5.1 Step 4, and §6 constants found **no error**. Blockers: AI-generated with no human check; Raghavan's core sifting Lemma 4.5 used as a black box; Remark 4.7 cites a missing repository |
| **Raghavan** v3 | [L] verified statement | Thm 1.4 has (log log N)^{−1/6}; the abstract says the weaker (log log N)^{−1} (MOR cite the weaker form). No explicit exponent constant. **Printed errors:** Thm 4.9 as printed is false (trivial counterexample; easy fix); Lemma 4.4 uses u∗u for u∘u; O(L(σ)) is ill-typed for σ > 1 |
| **Pollard–Codex** (2026-11-27) | **unverified** (AI-written, awaiting review) | Main claim: log-density-one set where log₂I_k = (1+o(1))r_k, for all k ≥ 3; mean excess ≪ loglog X/(log X)^{1−α}. **Engine = the dyadic telescoping of our O1**, run over windows of ~40k·log₂T doublings, powered only by the Behrend–Rankin *lower* bound. It gives no information about the size of r_k |
| **Morris–Ortega–Rué** 2607.17746 | [L] quoted | Thm 1.3 (k ≥ 5, sharp count, infinitely many n); Thm 1.4 (k ≥ 3, 2^{O(r_k)} for all n); Question 7.1; flags a k = 3 obstacle |
| **Balogh–Liu–Sharifzadeh** 1605.03172 | [L] | "Infinitely many n" comes from Lemma 3.2, a smoothness condition C·r(n)/n ≥ r(M(n))/M(n) with M(n) = n·log^{3k}n·(r/n)^{k+2}, proved only along a sequence. MOR Thm 1.4 removes it for 2^{O(r_k)}; the sharp count is still sequence-only. **Round-1 G44 is confirmed: the obstruction was irregularity of r_k across scales** |
| **LeanAPAP** (HEAD b401f6e) | [L] | Integer theorem `int` is `sorry`, targeting exponent 1/12 although the README says 1/9. Finite-field `ff` imports a file with 14 `sorry` positivity lemmas (axioms unknown). Mathlib has only qualitative Roth and Behrend N·exp(−4√log N) |

### 9.1 Consequences for this lane (corecursive dedup, honest credit)
- **O1 credit.** The single-doubling telescoping (O1) and its Lean ℕ form are a special case of the engine already used by **Pollard–Codex (27 Nov 2026, [C])**, and the method is classical (§1 novelty note). FO06 stays as a *kernel-checked* instance (the first in Lean that we know of). FO07 (O1′: uniform-in-λ, general subadditive s, single exceptional set) stays as a distinct statement on the same engine.
- **O1′ vs Pollard's window.** O1′ handles *bounded* ratios λ. Pollard–Codex needs the *growing* ratio (log n)^{20k}, which costs a log log factor; their mean-excess bound loglog X/(log X)^{1−α} is exactly the windowed version of our Σ D(N)/N ≤ max g.
- **New conditional bridge (from the audit, R2-P04, [D]).** A #142-type formula r_k(N) = N·exp(−(c+o(1))(log N)^β) with β < 1 implies Pollard–Codex's sufficient condition ρ(n/(log n)^{20k})/ρ(n) → 1. That would give Cameron–Erdős counting log₂I_k(n) = (1+o(1))r_k(n) at **every** n. So #142 (even rung L4, a log-asymptotic) ⟹ the all-n counting asymptotic, conditional on Pollard–Codex. A positive answer to #142 would settle the entropy question as a corollary.
- **Kıral.** If correct, the k = 3 deficit becomes Θ-shaped up to constants on the upper side: G₃(N) ≥ c(log N)^{1/6}, with no log log loss. The exponent window [1/6, 1/2] is unchanged (R2-K04).

### 9.2 Ledger additions from the audit
| ID | Class | Finding |
|---|---|---|
| G57 | conflict | Raghavan v3 abstract vs Theorem 1.4 log log powers (−1 vs −1/6); downstream papers cite the weaker one |
| G58 | bug | Raghavan v3 Theorem 4.9 false as printed (fixable); Lemma 4.4 u∗u/u∘u typo; ill-typed O(L(σ)) |
| G59 | concern | Kıral's proof depends on unaudited Raghavan black boxes, including the very lemma family with the printed errors in G58 |
| G60 | issue | LeanAPAP README (1/9) vs Lean statement (1/12) mismatch; integer theorem still `sorry` |
| G61 | gap | No kernel-checked quasipolynomial upper bound on r₃ exists anywhere (Mathlib, LeanAPAP); the only kernel-checked all-k bound is OpenAI's (log log N)^{1+η} [C] |
| G62 | derived-gap | #142 (L4 or stronger) ⟹ all-n Cameron–Erdős counting, via Pollard–Codex [C]: an unexplored reverse portal |
| G63 | dilemma | Credit and priority among AI-generated 2026 manuscripts (Pollard–Codex, Kıral, OpenAI) and this lane's re-derivations: all unreviewed, all overlapping |
