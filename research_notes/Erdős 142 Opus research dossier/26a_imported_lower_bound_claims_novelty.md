AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-opus-5-5 (workflow 2, IL: checker of imported lower-bound claims and of construction-side novelty), 2026-11-30 PT.

# 26a · Imported lower-bound claims (555tery, Strjker, EHPS) and the novelty of the dossier's construction-side results

**What this note does.** It checks the two non-arXiv claims that lower the k = 3 lower-bound constant (555tery, Strjker), puts them in one table with EHPS, and runs novelty searches on the construction-side results of note 24. It is also the digest for the four CSV files `reconciled/IL_claims.csv`, `reconciled/IL_gaps.csv`, `reconciled/IL_conflicts.csv` and `reconciled/IL_nulls.csv`. The banner and author line above apply to those CSV files.

**Headline.**
- **555tery: Partly.** The pinned Lean file states exactly the claimed bound: r_3(N) ≥ N·exp(−C√ln N) for all large N, for every C > 2√ln(250/73) = **2.219010119**. The author's CI passed at the pinned commit, and another model replayed it locally. Nobody in this workflow replayed it, and the Cairn platform still lists the claim as "proof unverified".
- **Strjker: Partly.** My own exact code reproduces μ(T′) from the 18-cell certificate, and **2.219927 (2.219926852) follows** from it. I could not prove the block condition, but 25,345 exact random triples showed no violation. A Lean v2 appeared on 30 Nov at 02:25 PT, after notes 21 and 24. Its main theorem is weaker than the headline number.
- **New derived observation.** 555tery's own 2-D block has continuum area 14119/48000. Its theorem uses only the rounded finite density 73/250. If the block lemma is right, the same block supports any C > **2.212401**, and c < 0.542352 for F_p^n. Nobody has proved or formalised this. [derived, unverified]
- **Novelty.**
  - W1, the reflection bound μ ≤ 1/2, is **not new**. Strjker's public notes prove it for weak blocks in every dimension (Lemma H), about 12 hours before note 24 was written.
  - The generic transfer is **partly anticipated**: in 2-D by EHPS p. 3, and in d dimensions over the integers by Strjker's Lemma A.
  - The centred-sphere construction with an even number of digit values appears in Elsholtz–Pach (2019/2020), but only in Z_m^n.
  - I found no prior source for these: the 2-D wall 2/5, the rigorous Ellenberg–Gijswijt efficiency cap, the integer crossover numbers, the bounds r_3(F_7^n) ≥ 4.3589^n, r_3(Z_8^n) ≥ 5.1962^n and r_3(Z_9^n) ≥ 5.3852^n, or the GGK Theorem 4.18 error. GGK is still v1 only and has no erratum.

---

## 0. Scope, method, evidence, deviations

**Inputs read.**
- From this workflow's notes and ledgers:
  - note 03 (Q1–Q6 lower-bound items, Contradictions);
  - note 21 (Q0 table B, rows L0–L5; Q1; Inferences; Gaps; weird angles);
  - note 24 (all);
  - `V_k3-lower.md`, `V_extra-construction-frontier-compute.md`, and rows C11–C14 plus omission 6 of `V_extra-frontier-scan-2026.md`;
  - `reconciled/LO_*.csv` and `reconciled/R_k3-lower_digest.md`, only to align with the other reconciler;
  - standards `00_user_playbook_standards.md` §0 and §(a).
- Read-only as data (another model's record, a lead, never a source): `seats/astra-constant-replay.md`.

**Primary sources read on 2026-11-30 PT.** No downloaded code was executed. Files were saved to the session scratchpad and read as data.

| Object | How | Status |
|---|---|---|
| 555tery `Geometry.lean` at b5741cbf | raw.githubusercontent.com (unauthenticated curl) | HTTP 200; 76,695 bytes; SHA-256 `35af684c9ea5c85d3d745ca10ddd6c5d94a0c643961156c769760a4a65ce1ba0`, the same hash the seat file records |
| 555tery commit, tree, branches, repo metadata, the two Erdős-142 workflow YAMLs, `lean/AGENTS.md`, `lean-toolchain`, `lakefile.toml` | GitHub REST API and raw files | all HTTP 200; `lake-manifest.json` is HTTP 404 (not committed) |
| 555tery CI runs 46033218604, 46033218659, 46033218671 and their jobs and steps | GitHub REST API (status only; logs need authentication) | HTTP 200 |
| Cairn Commons claim C-58 | WebFetch summary, then Tavily raw extract to confirm | read twice, consistent |
| Strjker Zenodo record 24664164 and its versions | Zenodo REST API | HTTP 200; one version (v1.0.0) |
| Strjker GitHub repo, commits 46106fa0 and ee2f77f4, both trees, README (v1 and v2), certificate `certs/d4_glued_v1.json`, notes (phase1-d4-gluing, phase1-lemmas, phase1-d4-verified, lean-plan-d4, adversary notes), Lean files (`Block/Defs`, `Block/Main`, `Cert/Dim4`, `Cert/Block4`, `Cert/Measure`, `Audit`), `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `out/check_L3.txt` | raw files and GitHub REST API | all HTTP 200; certificate SHA-256 `4863f65a45613628b96f28c0f6b6ad1bc0ac84f4811344f1d5032fcf71e15288` |
| EHPS arXiv:2406.12290v1; EPS arXiv:2401.12802v1; Hunter arXiv:2401.16106v3; Elsholtz–Pach arXiv:1903.08266v1; Elsholtz–Klahn–Lipnik arXiv:2211.02588v1; Elsholtz–Lipnik arXiv:2211.09772v1; Croot–Lev–Pach arXiv:2408.02328v1; O'Bryant arXiv:0811.3057v3 | alphaXiv full-text reader (targeted queries) | read |
| GGK arXiv:2501.01634 abstract page; GGK author draft PDF on Gasarch's site; a Gasarch Spring 2026 slide deck | WebFetch; alphaXiv reader; own stdlib text extraction (no PDF library installed) | read |
| Semantic Scholar citation lists (EHPS, GGK, Elsholtz–Pach by DOI, EPS) | public API | three answered; EPS returned HTTP 429 twice (failure recorded) |

**Grades** follow 00 §(a): Verified / Partly / Unverified / False, with what the primary source actually says. **Tags** in the CSVs: `kernel-checked | certificate-checked | paper proof | numerical | conjecture | documentary`. "documentary" is the agreed extension of 00 §(a) and is recorded here as a deviation.

**What I did not do.**
- I installed no toolchain and ran no Lean.
- I ran neither 555tery's nor Strjker's code (policy, and the task says read only).
- I did not contact anyone.
- I did not fetch erdosproblems.com (robots.txt).

**Compute.** About 3 minutes of CPU in total, all stdlib Python 3.12.10 except one SciPy/HiGHS LP sweep. Memory stayed well under 1 GB. The scripts and their hashes are listed in §5.

---

## 1. Task 1 — 555tery

### 1.1 Locating the source
- **Repository.** `github.com/555tery/quandle-orbit-series`. It was created 2026-10-06 (07:33 PDT). Its description concerns quandle orbit-series questions. **No licence file** is present (GitHub reports `license: null`). The default branch is `main`.
- **Branch.** The Erdős-142 work lives on branch `lean/erdos142-leading-constant`. Its head was still **b5741cbf519bfdd39a075be5c543ffe9eed05ffa** at my fetch.
- **Commit.** b5741cbf was authored and committed **2026-11-27 08:23:34 PST**. Its message says the conditional case split was made explicit for Lean 4.33 and 4.36 compatibility. It modifies only `lean/QuandleResearch/Proofs/Erdos142/Geometry.lean` (+4/−3).
- **Pins.**
  - `lean/lean-toolchain` is `leanprover/lean4:v4.36.0`.
  - `lean/lakefile.toml` requires Mathlib at rev `v4.36.0`, a tag.
  - **No `lake-manifest.json` is committed.**
- **Snapshot.** The repository's `pushed_at` was 2026-11-30 02:22 PST, on other branches.
- **Policy file.** `lean/AGENTS.md` says the project formalises *problem statements only, not solutions*. The Erdős-142 file contradicts this (issue).
- **Documentation.** Neither README mentions Erdős #142. The Lean file is the only documentation at the pin.
- **Missing index.** Ledger V_extra-frontier-scan C13 cites a `RESULTS_INDEX.md` row C-96 at this commit. **No `RESULTS_INDEX.md` exists in the tree at b5741cbf.** That row lives somewhere else, and I did not locate it (open, IL-X-014).

### 1.2 What is claimed (statement fidelity)
The final theorem `erdos142_cairn_target` is also the exact target text in the repository's Cairn preflight workflow. It says, in my paraphrase: for every real C > 2√ln(250/73) there is N₀ such that for every N ≥ N₀ there is a finite A ⊆ {1,…,N} such that
- x + z = y + y with x, y, z ∈ A forces x = z, and
- |A| ≥ N·exp(−C·√ln N), with the natural log (`Real.log`).

Other statements in the file:
- `erdos142_leading_constant_improvement` is the existential corollary: some C with 0 < C < 2√ln(24/7) works for Mathlib's `rothNumberNat`.
- `rothNumberNat_eq_interval` bridges `rothNumberNat N` to the interval {1,…,N}.
- `leading_constant_strict` proves 2√ln(250/73) < 2√ln(24/7) without numerical evaluation.

**Fidelity check (mine).**
- In ℕ, "x + z = 2y ⇒ x = z" excludes exactly the non-trivial 3-APs.
- The ground set is {1,…,N}.
- The bound is a lower bound on r_3(N) with k = 3 fixed.
- It is a quantified "for all large N" statement and is not vacuous: the empty set fails the size bound for large N.

So the statement matches the claim. It is a **lower bound for the k = 3 variant**, not an asymptotic formula for #142.

The Cairn record's formal statement is the `rothNumberNat` form of the same claim.

### 1.3 The block and its measure
Coordinates (s, a) are torus coordinates with real lifts. Paraphrasing the definitions:
- **Lower:** 0 < s ≤ 1/2, |a| < 1/4, |a| < 1/20 + (3/5)s.
- **Upper(c), c ∈ {1/4, 3/4}:** with u = a − c, require 1/2 + 1/240 ≤ s < 5/6, |u| < 1/8, |u| < 1/10 + (3/5)(s − 1/2) and |u| < 1/5 − (3/5)(s − 1/2).
- The block is Lower ∪ Upper(1/4) ∪ Upper(3/4). The band 1/2 < s < 1/2 + 1/240 is the fixed "gap".
- **Potential.** f(s, u) = 10⁶s² + 2u², which takes values in [0, 1000001].
- **Gap inequality (`potential_gap`).** For lifts with 2s_y = s_x + s_z + k and a_x + a_z − 2a_y = j (k, j integers), (s_x − s_z)² + (a_x − a_z)² ≤ f(x) + f(z) − 2f(y).
  - This is an EHPS-type block condition: quadratic gap, bounded potential, any torus midpoint.
  - The "upward" case k ≥ 1 is excluded (`no_upward`, `midpoint_s_le`) because the slope-3/5 sides of Lower and Upper are complementary.

**Measure.** The file proves only rational facts about the measure.
- `rational_area_comparison`: 71/240 − 1/480 = 47/160 > 7/24. Its docstring says this is an arithmetic comparison only.
- `rectangle_area_units`: 210,720 + 126,948 units of 1/(480·2400), proved by kernel `decide`. That gives an inner-rectangle area of **28139/96000 ≈ 0.293115 > 7/24**. I recomputed both sums independently.
- `finite_block_density`: 73p² ≤ 250·|finiteBlock p| for every p ≥ 2,400,000. The proof uses q = ⌊(p−1)/480⌋ and r = ⌊(p−1)/2400⌋, so |block| ≥ 337668·q·r ≥ 0.29253p². I checked the margin at six values of p; the minimum was 0.292763 at p = 2,400,000.
- **Exact continuum area (mine): 14119/48000 ≈ 0.2941458.**
  - The lower region contributes 11/60.
  - Each upper copy contributes 9/160 without the gap band.
  - The band removes 27/16000 in total.
  - A Monte Carlo check with 400,000 samples gave 0.29382 ± 0.00072.

### 1.4 How the EHPS-type machinery turns the block into a constant
The file runs a single-modulus, Green–Wolf-type transfer, not EHPS's CRT route. All of it is formalised:
1. Take a prime p ≥ max(N, 2.4·10⁶, 8t) (`Nat.exists_infinite_primes`).
2. Form the product block B = (finiteBlock p)^m ⊂ (Z_p²)^m with total potential F = Σ f. Pick a potential shell of width w by pigeonhole (`exists_potential_shell`).
3. Progressions inside a thin shell have short differences (`product_shell_shortBox`, the tensorised gap inequality).
4. Choose a slope d ∈ [1, N) whose multiples avoid the short box (`exists_avoiding_slope`). Average over shifts (`shift_large_preimage`). This gives a 3-AP-free preimage in [N] (`roth_of_avoiding_slope`, `roth_finite_parameters`).
5. Parameter form (`roth_integer_parameters`): if N < t^{2m}, then N·(73/250)^m < 128·(1000001·m + 1)·t²·(r_3(N) + 2).
6. Optimise with m = ⌊√ln N / √ln(250/73)⌋ + 1 (`roth_sqrt_bound`). This gives N·exp(−(2√ln(250/73)·√ln N + ln(250/73))) < 512·(1000001(√ln N/√ln(250/73) + 1) + 1)·(r_3(N) + 2). Then `roth_eventual_of_constant` absorbs the polynomial factor for every C > 2√ln(250/73).

In short: a 2-D block of finite density μ gives C = 2√(ln(1/μ)), and here μ = 73/250.

### 1.5 The constant, recomputed (60-digit `decimal`, exact fractions)
- 2√ln(250/73) = **2.219010119** (2.2190101186915…). The base-2 form is 2√log₂(250/73) = 2.665302779.
- Strict ordering: 250·7 = 1750 < 1752 = 24·73.
- ΔC against EHPS is 0.0010292335. A factor of 2 in density over EHPS appears only when √ln N = 673.5, i.e. log₁₀N ≈ 1.96973·10⁵.

### 1.6 What was kernel-checked, and by whom
| Who | What | Evidence available to us | Weight |
|---|---|---|---|
| **The author's CI** (GitHub Actions, push to the branch at b5741cbf, 2026-11-27 08:23–08:28 PST) | Run 46033218604 "Erdos 142 leading constant": success. Steps: compile; axiom and warning audit (only propext, Classical.choice, Quot.sound allowed); "Replay all declarations with six kernels" (`lake comparator --paranoid`, then a grep for acceptance by Lean default, Lean paranoid, lean4lean, nanoda, con-leche, con-ron). Run 46033218659 "Erdős 142 Cairn preflight": both jobs succeeded. One builds, replays with `leanchecker` and audits the axioms of `erdos142_cairn_target`; the other runs Cairn's official scripts (runner `DominikVladar/cairn-commons-verify` @062cde97) against an **exact** target statement with Mathlib-only imports | job and step conclusions from the API (documentary). Logs not read | strong evidence that the kernel accepted it, but self-run and not replayed by us |
| Caveats on that CI | The comparator config sets **challenge module = solution module**, so the six-kernel step replays the file but does not check a separate trusted statement. Statement fidelity comes from the Cairn exact-target step and from §1.2. The "Lean statements" full-library build **failed** at the same commit (run 46033218671, other modules) | documentary | issue |
| **Another model** (Astra seat, `seats/astra-constant-replay.md`) | Local replay with the stock checker against Lean 4.33.1 and Mathlib 0df444a. Prints axioms [propext, Classical.choice, Quot.sound] for `erdos142_cairn_target` and `erdos142_leading_constant_improvement`. Reports one initial file-read error, then success | another model's file (lead only) | not a source; a different toolchain from upstream v4.36.0 |
| **Cairn Commons** (claim C-58) | Submitted 2026-11-27 07:49 PST, "with ChatGPT-6.2 Chat", labelled AI-generated. The platform's **Lean check failed** at 11:22 PST. A curator set it aside as a toolchain mismatch (`dite_eq_right` is missing in pinned Mathlib v4.33.1) on the *submitted* revision, 21274b81 per the review text. Status shown: **"proof unverified"**. One approval came at 2026-11-30 00:13 PST from an AI-assisted reviewer (OpenAI GPT-6.2), who did not rerun Lean in Cairn's environment | platform record, read 2026-11-30 | the fixed revision b5741cbf was not re-uploaded as of the fetch |
| **This workflow** | **Nothing kernel-checked.** No toolchain; installing one is outside policy | — | — |

### 1.7 My own checks (not proofs)
- **Forbidden tokens.** None in the file: no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe` or `opaque`. The only `set_option` lines raise `maxRecDepth`, plus one `maxHeartbeats 0` for the kernel `decide` of the rectangle sums. These do not affect soundness.
- **Rectangle sums and density margin** recomputed (§1.3).
- **Random exact spot check** of the gap inequality, using the block as defined in the file: **98,649 triples, 0 violations**, minimum slack 0.
  - The triples were 21,978 uniform pairs, 37,137 with small symmetric differences, and 12,016 straddling the gap band or with x = z.
  - 27,519 cases were exactly tight. Equality is expected in same-band cases with s_x = s_z, and when x = z.
- **Consistency with note 24's walls:**
  - area 0.29415 ≤ 2/5 ≤ 1/2;
  - efficiency √0.29415 = 0.5424 < J_∞ = 0.8414;
  - the s-lift range is (0, 5/6), width 5/6 > 3/4. So Strjker's conditional "Theorem W" (7/24 ceiling for width ≤ 3/4) does not apply. There is no contradiction.

### 1.8 Grade: **Partly**
- **Verified:**
  - the source exists at the pin with the recorded hash;
  - the statement says exactly what is claimed;
  - the constant is 2.219010119, below EHPS;
  - the certificate arithmetic is right;
  - the author's CI jobs passed at the pin;
  - the block passes a random exact spot check.
- **Not verified:**
  - the proof itself (no independent kernel replay outside AI seats; the Cairn record is still "proof unverified");
  - human review (none);
  - refereeing (none).
- **Provenance.** AI-generated (ChatGPT-6.2 credited).
- **Label.** Keep `reported` (GLM vocabulary) until a replay by a human or by a different model family. See IL-X-001 for the disagreement with the "proof-checked" labels elsewhere.

### 1.9 Derived observation: the theorem undersells its own block [derived; unverified]
The final constant depends only on a rational lower bound μ_fin for the finite density, and the theorem rounds 0.29253 down to 73/250. As p → ∞ the finite block density tends to the continuum area 14119/48000. The gap inequality in `potential_gap` is a continuum statement (arbitrary real lifts). So either of these routes would give any C > 2√ln(48000/14119) = **2.212401051** (base 2: 2.657364480):
- a finer inner certificate inside the same Lean pipeline;
- EHPS's block-generic deduction (Prop. 2.1 ⇒ Thm 1.1, with a bounded potential instead of 100/ε²).

Intermediate values:
- with the inner rectangles alone (28139/96000): **2.215573675**;
- with the file's own bound 47/160: **2.213618046**.

For F_p^n, EHPS's Theorem 1.3 route would give c < √(14119/48000) = **0.542352** for every prime p. The finite block itself is non-mid-point reducible, because a strictly convex potential implies reducibility (note 24). So EPS Prop. 2.4 already gives c < √(73/250) = 0.540370 for p ≥ 2.4·10⁶.

None of this is proved or formalised. It all depends on the 555tery block lemma (unreplayed) and on EHPS's deduction (preprint, accepted per an author page). The lead is cheap: refine the rectangle certificate (IL-G-008).

---

## 2. Task 2 — Strjker's 4-D block

### 2.1 Sources and timeline
- **GitHub `dhrstrijker/erdos-142-d4-block`** (MIT). Created 2026-11-29 13:56:51 PST.
  - Commit **46106fa0** (2026-11-29 13:55:11 PST) is "v1.0.0": 15 files, including the certificate, Python verifiers and notes.
  - **New since notes 21 and 24:** commit **ee2f77f4** (2026-11-30 02:25:55 PST) is "v2.0.0". It adds a Lean 4 / Mathlib formalisation (46 files changed). Pushed at 02:26 PST.
- **Zenodo 24664164.** "Software" v1.0.0, created 2026-11-29 14:00:25 PST.
  - Creator "Dylan Strjker", affiliation "DS Technologies". The README spells the name "Strijker".
  - MIT licence; one zip of 55,018 bytes (md5 `292e04c9f240f47c731a536513080a62`).
  - Snapshot: 9 views (7 unique), 1 download.
  - Only v1.0.0 exists; there is no Zenodo record for v2.
- **AI disclosure.** Claude and Gemini research agents.

### 2.2 What is claimed
- **v1 (Zenodo and the README at 46106fa0).** An explicit 4-D torus block T′ ⊂ [0,1)⁴. Its 18 closed rational polytope cells lie inside [0,1)⁴ after translation by −v, with v = (1/8, 1/2, 1/8, 1/2). It has a piecewise-quadratic potential f′ satisfying the strong block condition f′(x) + f′(z) ≥ 2f′(y) + |x − z|² whenever x + z ≡ 2y (mod 1).
  - μ(T′) = 44111015246018168349116613089 / 518400000000000000000000000000 ≈ 0.0850906930 > 49/576.
  - ρ = μ^{1/4} ≈ 0.54009545.
  - Base-2 constant 2.666539 → 2.666404.
  - r_3(F_p^n) ≥ (cp)^n for c < 0.540095, "via" EHPS.
  - Verification is an exact-rational Python verifier, with Lean planned.
- **Construction** (my paraphrase of `notes/phase1-d4-gluing.md`).
  - In T_EHPS × T_EHPS, written in coordinates (a, s = a + b), the "flat × flat" zone s₁, s₂ ∈ [13/12, 7/6] has fibre [1/2, 1)² in (a₁, a₂).
  - This fibre is replaced by a 2-D weak block G with 3 cells and limit area 73/288 = 1/4 + 1/288. G is placed by Ψ(a, b) = (a + 1/12, a + b − 1/3) mod 1 inside a box of side 7/12.
  - The added volume is (1/144)(1/288) = 1/41472, so the limit is 49/576 + 1/41472.
  - The certificate has 15 product cells Ti × Tj (T1 split at s = 13/12, without T1b × T1b) and 3 new cells N1–N3. Each new cell is a G-cell in (a₁, a₂) times s-intervals ≈ [13/12 + 10⁻⁶, 7/6 − 10⁻⁶].
  - Parameters: ε = 10⁻⁶, η = 10⁻⁷, g = 10⁻⁶, ε_G = 10⁻³, η_G = 10⁻⁴, K = 10²².
- **v2 (GitHub ee2f77f4).** Lean 4.33.1, Mathlib v4.33.1 (manifest commit 0df444a), 24 modules.
  - `roth_lower_bound_of_block` ("Lemma A") is generic for any finite dimension d: a block of volume μ > 0 gives N·2^{−C√log₂N} ≤ rothNumberNat N eventually, for every C > 2√((2/d)·log₂(1/μ)).
  - The main theorem `roth_lower_bound_d4` is **existential**: some C < 2√log₂(24/7) works. It does not state C ≈ 2.666404.
  - The README says an explicit C = 5333/2000 = 2.6665 (natural log 2.2200069) was kernel-checked "in the adversarial audit".
  - Evidence: the author's log `lean/out/check_L3.txt` reports a forbidden-construct scan, a clean rebuild, an axiom audit of 452 declarations within the three standard axioms, statement fingerprints, and a `leanchecker` replay of 24 modules. **There is no CI workflow in the repository.**

### 2.3 Does ~2.219927 follow from the stated parameters? **Yes.**
- **Volume.** My own exact code (stdlib `fractions`; half-plane clipping of each factor polygon; product of factor measures; sum over cells) reproduces μ(T′) **exactly**:
  - μ(T′) − 49/576 = 2.12485…·10⁻⁵;
  - μ(T′) < 3529/41472 (the one-cell limit), as it should be.
- **Constant.** For a d-dimensional block of volume μ, C_nat = 2√((2/d)·ln(1/μ)). With d = 4 this is √(2 ln(1/μ)) = **2.219926852** (base 2: **2.666403888**). ρ = 0.540095446.
- **Gaps to the others.**
  - ΔC against EHPS = 0.0001124998, so the factor-2 scale is √ln N = 6161.3, i.e. log₁₀N ≈ 1.64866·10⁷.
  - Strjker minus 555tery = +0.000916734, so Strjker is weaker.
- **Limit of this mechanism:** 3529/41472 gives 2.219911690 (base 2: 2.666385677).

### 2.4 What was checked, and by whom
- **The author:** the exact Python verifier for v1 and the Lean log for v2. Both are self-reported, and neither was replayed by us.
- **Another model:** none in this project.
- **Us** (own code, reading the certificate as data):
  1. Exact volume, as above.
  2. A floating LP (SciPy HiGHS) Chebyshev-ball test of every pair of cells modulo Z⁴, with shifts in {−1, 0, 1}⁴ and self-translates. 13,833 LPs; the largest inscribed radius of any intersection was **0**, so there are no interior overlaps [numerical_approximation].
  3. Containment: after −v all coordinates lie in [0.12500055, 0.95833333] ⊂ [0,1).
  4. A random exact spot check of the strong block condition: **25,345 triples, 0 violations**, minimum slack 0. They were 8,576 random cell pairs, 11,411 small symmetric differences, and 5,358 with x in a new N-cell.
  5. Teeth: replacing K = 10²² by 1 produces **3,262 violations**, so the spot check is sensitive.
- **Not checked by us:** the block condition as a theorem (all 3,078 cell triples), the Lean proof, and the transfer Lemma A.

### 2.5 Grade: **Partly**
- **Verified:** the numbers are internally consistent; 2.219927 follows from μ; the volume, disjointness and containment hold on our independent checks; the block passes a sensitive random spot check.
- **Not verified:** the block condition as a theorem; the v2 Lean (author log only, no CI); the F_p^n claim (stated "via EHPS", not proved in the repository).
- **Status:** unrefereed and AI-assisted.
- **Wording:** the "kernel-verified" headline applies to an existential theorem, not to the advertised constant (IL-X-004).

---

## 3. Task 3 — One table: EHPS, 555tery, Strjker (and context rows)
Bound shape: r_3(N) ≥ N·exp(−(C + o(1))√ln N) = N·2^{−(C₂ + o(1))√log₂N}, with C₂ = C/√ln 2. Smaller is better.

| Construction | Block | C (natural log) | C₂ (base 2) | What it needs | Status (2026-11-30 PT) |
|---|---|---|---|---|---|
| Behrend 1946 | 1-D, density 1/2 | 2√(2 ln 2) = 2.354820045 | 2√2 = 2.828427125 | — | refereed, classical |
| Hunter 2024 (arXiv v1–v3) | 2-D, 9/32 | 2√ln(32/9) = 2.252564162 | 2.705605292 | his Prop. 1.3 | preprint; merged into EHPS |
| **EHPS 2024** | 2-D, 7/24 (−ε) | **2√ln(24/7) = 2.220039352** | **2.666539014** | Prop. 2.2 block ⇒ Prop. 2.1 slice ⇒ Thm 1.1 (paper proof) | arXiv v1 only; "Duke Math. J., to appear" per Sauermann's page (ledger C08; not re-checked today); the accepted record |
| **Strjker** (v1 29 Nov, v2 30 Nov 2026) | 4-D, μ = 0.0850906930 | √(2 ln(1/μ)) = **2.219926852** | **2.666403888** | 18-cell certificate satisfying (⋆) + Lemma A (d-dim transfer); for F_p^n, EHPS's transfer | Zenodo v1 + GitHub; Lean v2 per author log only; unrefereed; AI-assisted; **grade Partly** |
| Strjker one-cell limit (not claimed as a theorem) | 4-D, 3529/41472 | 2.219911690 | 2.666385677 | ε, η, g → 0 | derived |
| **555tery** (commit 27 Nov 2026) | 2-D finite block, density ≥ 73/250 for p ≥ 2.4·10⁶ | **2√ln(250/73) = 2.219010119** | **2.665302779** | Lean proof (author CI passed; Cairn "proof unverified"); single-prime Green–Wolf transfer | unrefereed; AI-generated (ChatGPT-6.2); **grade Partly** |
| 555tery block, inner rectangles (derived) | 28139/96000 | 2.215573675 | 2.661175189 | a finer finite certificate (not done) | derived lead |
| 555tery block, continuum area (derived) | 14119/48000 | **2.212401051** | 2.657364480 | EHPS deduction with 555tery's continuum gap lemma | derived, unverified |
| Croot–Lev–Pach survey misprint | — | 2√(ln(24/7)·ln 2) = 1.848304 | — | — | normalization slip in arXiv:2408.02328v1 p. 3; the correct natural value is 2.220039 (C5) |

**F_p^n constants** (r_3(F_p^n) ≥ (cp)^n for every c below the value):
- EHPS √(7/24) = 0.540061725;
- Strjker μ^{1/4} = 0.540095446;
- 555tery finite block √(73/250) = 0.540370243, for p ≥ 2.4·10⁶ only [derived];
- 555tery continuum √(14119/48000) = 0.542352130 [derived].

---

## 4. Task 4 — Novelty (assume known, then try to find it)
Every search is logged in §4.7 and in `reconciled/IL_nulls.csv`. "To our knowledge" means only the sources and searches listed. MathSciNet, zbMATH and Google Scholar were not accessible (blindspot, IL-G-011).

### 4.1 Reflection bound μ(T) ≤ 1/2 (note 24, W1) — **not new**
- Strjker's public repository (`notes/phase1-lemmas.md`, commit 46106fa0, 2026-11-29 13:55 PST) contains **Lemma H**: no weak block has measure above 1/2.
  - Its proof is note 24's argument: take a near-maximum point y of f; the reflection x ↦ 2y − x preserves measure, so T ∩ (2y − T) has measure ≥ 2μ − 1; the block inequality then forces a small torus distance; contradiction.
  - It uses only one coordinate, so it holds in every dimension.
  - Weak blocks (torus distance) include all EHPS blocks, so Lemma H implies W1.
  - The notes attribute Lemmas H, S, K and Theorem W to an adversarial AI subagent.
- Note 24 was written about 01:59 PST on 30 Nov, roughly 12 hours later and without knowledge of the repository. This is an **independent near-simultaneous rediscovery**.
- The discrete 1-D consequence, D₁(m)·m = ⌊m/2⌋ + 1, is consistent with:
  - Elsholtz–Klahn–Lipnik (DCC 2023), whose Table 1 for k = 3 computes maximal admissible digit sets of size (p+1)/2 for p ≤ 19 (a larger class than reducible sets);
  - the "half-range barrier" remarks in EPS and EHPS.
- Likely folklore. Note 24's G5 and headline 2 should say "anticipated" (IL-C-017, IL-X-005).

### 4.2 2-D wall μ ≤ 2/5 (D₂(5) = 10) and the 2-D capacity window — **no prior found**
- **Where I looked:**
  - EPS (which gives the easy reducible set {0..⌊m/2⌋}², 9 points in Z₅², and invites computer search);
  - EHPS; Hunter v1 and v3; Elsholtz–Pach; EKL; Elsholtz–Lipnik; the Croot–Lev–Pach survey; O'Bryant;
  - three web engines; alphaXiv discovery (2024 onward); Semantic Scholar citers of EHPS (24) and of Elsholtz–Pach (8);
  - Strjker's notes.
- **What Strjker's notes do contain** is a different, *conditional* 2-D ceiling, **Theorem W**: 7/24 under a "level-1 rule" for blocks whose s-lift has width ≤ 3/4 and a monotone potential. This does not imply 2/5 and is not implied by it.
- **Window update (conditional).** If 555tery's block lemma holds, the best 2-D area is at least 14119/48000 ≈ 0.294146 > 7/24. The window becomes **[0.294146, 0.4]**. Moreover 555tery's block uses s-width 5/6 > 3/4, consistent with Theorem W (IL-C-019, IL-X-011).
- **Blindspot.** Lipnik's 2023 TU Graz thesis, Chapter 5 (Elsholtz–Lipnik–Siebenhofer computer searches in Z₅^d), was not found or read. It may contain the Z₅² maximum (IL-G-009).
- **Verdict:** new to our knowledge, novelty unverified. The mathematics was reproduced by ledger V11.

### 4.3 Rigorous generic block transfer to F_p^n (W3) and the efficiency cap — **partly anticipated**
- **2-D blocks:** EHPS p. 3 says any larger-area 2-D block automatically improves Theorems 1.1 and 1.3, and Thm 1.3 covers Z_m^n and F_p^n (V_extra omission 10).
- **d-dimensional integer transfer:** Strjker's "Lemma A" (notes, 29 Nov) and its Lean v2 version `roth_lower_bound_of_block` (30 Nov 02:25 PST). Strjker's README states the F_p^n consequence for its 4-D block "via" EHPS, without proof.
- **Efficiency barrier:** Hunter v1/v3 §5.1, stated as a heuristic "natural barrier".
- **Not found anywhere:** the rigorous statement that every fixed admissible block of any dimension has efficiency μ^{1/d} ≤ J_p for every odd prime p, hence ≤ J_∞ = 0.8414344. This is W3's Ellenberg–Gijswijt cap as a theorem.
- **Caveat** (V_extra overclaim 1): the induced constant cap C ≥ 1.1752 for the slice class is heuristic; the efficiency cap is the rigorous part.
- **Verdict:** the transfer is anticipated in 2-D (EHPS) and in d dimensions over the integers (Strjker). The rigorous EG cap is new to our knowledge, unverified (IL-C-020, IL-X-006).

### 4.4 Centred spheres with an even number of digit values ("parity trick") — **construction partly known; integer results new to our knowledge**
- **Elsholtz–Pach** (arXiv:1903.08266, DCC 2020), proofs of Thm 3.10 and 3.11: Behrend spheres in Z_m^n centred at (m−1)/4 (odd m) or m/4 (even m). These centres are half-integral when m ≡ 3 (mod 4) or m ≡ 2 (mod 4), and then the digit set has an even number of values. Their analysis is Chebyshev only; there is no lattice or shell-spacing effect and no integer crossover.
- **Petrov–Pohoata** (arXiv:1805.05549, Z₈^n): digits {0..4}, integer centre 2.
- **GGK:** balanced odd digit sets {−d..d}, base 4d+1. The author draft also has a base-5 {−1, 0, 1} variant.
- **O'Bryant and Green–Wolf:** continuous torus boxes centred at 0.
- **Not found:** the use of an even number of digit values with a half-integer centre in **[N]**, the mod-8 spacing of Σ(2a − (m−1))², and any crossover with the base-3 set. The crossover is first won at 52,406 per note 24, or **51,219** with translates per V20, and won permanently on (249,794,167, 10¹⁸] for the two window placements searched.
- **Verdict:** source-dependent. The construction exists in Z_m^n (EP); the integer-[N] analysis and numbers are new to our knowledge, unverified (IL-C-021, IL-X-007).

### 4.5 r_3(F_7^n) ≥ 4.3589^n, r_3(Z_8^n) ≥ 5.1962^n, r_3(Z_9^n) ≥ 5.3852^n — **new to our knowledge (unverified)**
- **Mathematics re-checked.** I ran a third, independent greedy peel check of the explicit sets listed in V_extra, using EPS Def. 2.1–2.3. The check is complete because reducibility is hereditary.
  - Z₇²: 19 points, reducible, base √19 = 4.358899.
  - Z₈²: 27 points, base √27 = 5.196152.
  - Z₉²: 29 points, base √29 = 5.385165.
  - Teeth: adding (0,0) to the Z₇² set makes it non-reducible.
- **Best previous** (all read today):
  - 4ⁿ for F₇ (EP Thm 3.10);
  - 5ⁿ for Z₈ (EP Thm 3.11; Petrov–Pohoata Thm 6.1);
  - 5ⁿ for Z₉ (EP Thm 3.10).
  - EPS and EHPS (2024) restate these as the best previous bounds for odd and even m. Their own √(7/24)·m is smaller: 3.780, 4.320, 4.861.
- **Neighbouring results that do not beat these:**
  - caps in AG(n, 7): Edel's (p⁴ + p² − 1)^{1/6} = 3.671 (Elsholtz–Lipnik Table 1);
  - EKL's one-dimensional digit sets for k = 3: 4 at p = 7;
  - for Z₉, my own product observation r_3(Z₉ⁿ) ≥ r_3(F₃ⁿ)², which gives only about 4.93–4.97ⁿ even with the 2026 unrefereed cap-set claims [derived].
  - Petrov–Pohoata expected cartesian *product* constructions to give c < 5 for Z₈. The 27-point set gives 5.196 through EPS's frequency lift, which is not a cartesian product, so there is no conflict (IL-X-008).
- **2024–2026 searches** (arXiv discovery, three web engines, Semantic Scholar citers of EHPS and of EP) found no improvement for these moduli.

### 4.6 GGK Theorem 4.18 — **no v2, no erratum, not flagged anywhere found**
- The arXiv abstract page (fetched today) lists **only v1** (3 Jan 2025 04:58 UTC = 2 Jan 2025 20:58 PST) and no journal reference.
- The author draft on Gasarch's site, dated 22 Dec 2024 (affiliations still "FILL IN"), has the same statement/proof mismatch:
  - the statement puts the non-zero condition on level s+1;
  - the proof uses it on level s;
  - §4.5.4 has the same wording;
  - its §4.5.3 states the valid version, as V15 found for arXiv p. 42.
- Semantic Scholar lists one citing work, an unrelated cryptography paper.
- No erratum turned up in web searches.
- A Spring 2026 Gasarch slide deck concerns W(3,c) and does not mention it.
- The minimal counterexample is 4, 5, 6 in base 5 with d = 1, k = 2. I recomputed it: 5 = (0,1) lies on level 1; 4 = (−1,1) and 6 = (1,1) lie on level 2 with all digits non-zero.
- **Verdict:** the error appears unflagged; note 24 and V15–V17 seem to be the first to identify it. Notifying the authors is the user's call (IL-G-016).

### 4.7 Search log (2026-11-30 PT; all results read the same day)
| ID | Where | Query or target | Result |
|---|---|---|---|
| IL-N-001 | WebSearch | "non-mid-point reducible" subsets Z_m^2 computer search progression-free | EPS, EKL, EP only; no Z₅² maximum; no blocks in Z₇², Z₈², Z₉² |
| IL-N-002 | WebSearch | Lipnik thesis Graz 2023 progression-free caps "35" Z_5^3 | thesis not found |
| IL-N-003 | WebSearch | Laura Proske thesis three-term progression free building blocks | no thesis found |
| IL-N-004 | alphaXiv, arXiv:1903.08266 | small-m lower bounds; reducible-set maxima; centred spheres | bounds (m+1)/2, (m+2)/2; centres (m−1)/4, m/4 (half-integral cases); no maxima; no integer crossover |
| IL-N-005 | alphaXiv, arXiv:2401.12802 | Z₅²/Z₅³ searches; block upper bounds; §4 suggestions | only the Z₅³ 35-point search; no μ ≤ 1/2; easy ⌊(m+2)/2⌋² example; invites searches |
| IL-N-006 | alphaXiv, arXiv:2406.12290 | block-area upper bound; generic transfer; EG link | only "larger 2-D blocks carry over"; no upper bound |
| IL-N-007 | alphaXiv, arXiv:2408.02328 | small-p lower bounds; block limits | none; confirms the 1.848 normalization slip |
| IL-N-008 | alphaXiv, arXiv:2211.02588 | k = 3 results for m = 7, 8, 9; digit-set maxima | k = 3: (p+1)/2 (4 at p = 7); no 2-D blocks |
| IL-N-009 | alphaXiv, arXiv:2211.09772 | caps for p = 7; comparisons | p = 7: Edel 3.671, own method 3; nothing above 4 |
| IL-N-010 | WebSearch | lower bound three-term progression-free F_7^n / Z_7^n 2025–2026 | nothing |
| IL-N-011 | WebSearch | progression-free Z_8^n lower bound 5^n improvement | Petrov–Pohoata 5ⁿ; nothing better |
| IL-N-012 | WebSearch | AlphaEvolve / FunSearch progression-free Z_m^n building block 7/24 | nothing relevant |
| IL-N-013 | alphaXiv discover (≥ 2024-01-01) | new lower bounds for progression-free sets in Z_m^n / F_p^n, small moduli | nothing relevant (12 unrelated hits) |
| IL-N-014 | Tavily (advanced) | progression-free subsets of Z_9^n lower bound | nothing beyond EP, EPS, Pach's survey |
| IL-N-015 | Parallel web_search (3 queries) | F_7^n / Z_8^n / reducible Z_7² | nothing new; Petrov–Pohoata's product remark |
| IL-N-016 | WebFetch, arXiv abs 2501.01634 | versions, journal reference | v1 only; none |
| IL-N-017 | WebSearch | GGK survey II erratum / correction / Theorem 4.18 | none |
| IL-N-018 | WebSearch | 3-AP building block "measure at most 1/2" | none (only Hunter's "density 1/2" description) |
| IL-N-019 | alphaXiv, arXiv:2401.16106v3 | μ ≤ 1/2 theorem; barrier status | none; barrier heuristic; half-period remark |
| IL-N-020 | WebFetch + own text sniffing | Gasarch S26 slides `3freetalk.pdf` | about W(3,c); nothing on Thm 4.18 |
| IL-N-021 | WebSearch | Behrend half-integer centre "odd squares" even base digits | nothing beyond EP and Elkin |
| IL-N-022 | Tavily (advanced) | Behrend small N beats base 3, centred sphere crossover | GGK, lecture notes; nothing on even digit counts |
| IL-N-023 | Parallel web_search (3 queries) | half-integer centre / mod 8 / outperform base 3 | nothing |
| IL-N-024 | alphaXiv, arXiv:0811.3057 | centre of sphere or annulus; parity | torus box centred at 0; no parity |
| IL-N-025 | Tavily (advanced) | "non-mid-point reducible" maximum Z_5^2 | nothing |
| IL-N-026 | WebSearch | 2-D building block area upper bound "2/5" | nothing |
| IL-N-027 | Semantic Scholar API | citers of EHPS | 24 citers; none on small-m bounds or block upper bounds |
| IL-N-028 | Semantic Scholar API | citers of GGK | 1 unrelated citer |
| IL-N-029 | Semantic Scholar API (DOI) | citers of Elsholtz–Pach | 8 citers; no improvement for 7, 8, 9; list incomplete (EPS and EHPS missing) |
| IL-N-030 | Semantic Scholar API | citers of EPS | **failed: HTTP 429 twice** |
| IL-N-031 | alphaXiv, GGK author draft (Gasarch site) | Thm 4.18 wording, date | dated 22 Dec 2024; same error; no correction |
| IL-N-032 | local grep of other models' files | 4.3589, 5.1962, 5.3852, 52,406, 51,219, 249,794,167, reflection bound, D_2(5), NMP-reducible | no hits outside this dossier |
| IL-N-033 | Strjker repo notes (grep) | Ellenberg–Gijswijt, Hunter barrier, J_p, 0.841, 2/5 | none: W2 and the rigorous W3 cap are absent; Lemma H **found** (§4.1) |
| IL-N-034 | 555tery READMEs at pin (grep) | Erdős / 142 | none |
| IL-N-035 | 555tery tree at b5741cbf | `RESULTS_INDEX.md` (row C-96) | absent at the pin |

---

## 5. Task 5 — Arithmetic recomputed, and run record
All values come from 60-digit `decimal` or exact `fractions` with my own code.
- **EHPS:** 2√ln(24/7) = 2.220039352167 (C₂ 2.666539014276).
- **555tery:** 2√ln(250/73) = 2.219010118692 (C₂ 2.665302778884).
- **Strjker:** √(2 ln(1/μ)) = 2.219926852378 (C₂ 2.666403888257); limit 2.219911690152 (C₂ 2.666385676569).
- **Behrend:** 2.354820045031 (C₂ 2.828427124746). **Hunter:** 2.252564161540 (C₂ 2.705605291655).
- **ΔC against EHPS:**
  - 555tery 0.0010292335 → √ln N = 673.5, log₁₀N = 1.96973·10⁵;
  - Strjker 0.0001124998 → 6161.3 and 1.64866·10⁷;
  - Strjker limit 0.0001276620 → 5429.5 and 1.28030·10⁷.
- **555tery block:**
  - continuum area 14119/48000 = 0.294145833…;
  - inner rectangles 28139/96000 = 0.293114583…, from my own sums 210,720 and 126,948;
  - density margin ≥ 0.29276 at p = 2.4·10⁶;
  - derived constants 2.212401051 (continuum), 2.213618046 (47/160), 2.215573675 (rectangles).
- **Efficiencies:** √(7/24) = 0.540061725; √(73/250) = 0.540370243; √(14119/48000) = 0.542352130; Strjker μ^{1/4} = 0.540095446.
- **Other values:**
  - 5333/2000 in natural-log form is 2.220006871 (Strjker's audit constant).
  - The CLP misprint 2√(ln(24/7)·ln 2) evaluates to 1.848304.
  - F₃-squared values for Z₉: 2.2202² = 4.929, 2.22921² = 4.969, 2.22964² = 4.971.

Run record (session scratchpad; ephemeral; not in the project). Interpreter: Python 3.12.10 (tags/v3.12.10). SciPy is used only by `strjker_overlap.py`.

| Script | SHA-256 | Output |
|---|---|---|
| `constants.py` | 706b71bd6a38ef8627fcef50a9bddd10de0a052cc0710b4090190c5efd4c64b9 | constants table above |
| `spot555.py` (seed 20261130) | 4f425844a0f42ed059efe4065f69e6e72967cca3a3c03e727785a64b1dcd8d3e | 98,649 triples, 0 violations; MC area 0.29382 ± 0.00072 |
| `strjker_volume.py` | 994170a5283e75a87983beedfcd40b1b399373b328bfced358a7ee63470c13a3 | exact μ(T′) equals the claimed fraction |
| `strjker_overlap.py` | 4d9f9a216b12668655168db9366b64677e4cb026dc30fa536c0cb3dfd8de6d0f | 13,833 LPs; max radius 0; coordinates in [0.12500055, 0.95833333] |
| `spot_strjker.py` (seed 20261130) | be5ce60e22e1f55164b8e9f7b98d1edeb2835ee70bac412e7bef03599cee0343 | 25,345 triples, 0 violations; teeth run 3,262 violations |
| `peel_blocks.py` | 8ee2c4f731b0556fe7f60d9c3f4e6af31b9e2ab52d0942b8647b8781a62bdbfe | 19 / 27 / 29-point sets reducible; teeth OK |
| `pdftext.py` | 27a796148d8bad4100bd0378fa2ebe38ccc97618bda8dec67e988dfcaeced5ea | slide-deck text (49,475 characters) |

Inputs read as data: Geometry.lean (`35af684c…ce1ba0`), the Strjker certificate (`4863f65a…5288`), Strjker `Cert/Dim4.lean` (`dc47fb7b…dc18`) and `out/check_L3.txt` (`1a459c45…fce`).

---

## 6. Digest of the IL CSV files
These files carry this note's banner and author line.

| File | Rows | Content |
|---|---|---|
| `reconciled/IL_claims.csv` | 39 | one row per imported claim (grade in `correction_note`), each novelty verdict, the derived observations and the computed checks |
| `reconciled/IL_gaps.csv` | 30 | holes, gaps, issues, concerns, dilemmas and blindspots from this check |
| `reconciled/IL_conflicts.csv` | 16 | labels, revisions, novelty, snapshots, notation |
| `reconciled/IL_nulls.csv` | 35 | the full search log of §4.7, including one failed query |

Cluster tags: `k3-lower` (imported claims and constants) and `construction-novelty` (note 24 items).

---

## Gaps, holes and blindspots
Class labels follow 00 §0. Each item is mirrored in `reconciled/IL_gaps.csv`.
1. **[hole] No independent kernel replay of 555tery.**
   - The evidence is the author's CI status (documentary) and another model's local replay (lead). The Cairn record is "proof unverified".
   - Next step: a sandboxed replay at b5741cbf under Lean v4.36.0 and v4.33.1, by a human or a non-Claude model. This needs the user's approval because it downloads a toolchain (IL-G-001; LO-G-097; XCA-G-083).
2. **[hole] Strjker's block condition is not proved by us.** We have random spot checks only. The author's `exact4.py` and Lean v2 were not run (IL-G-002, IL-G-003).
3. **[issue] 555tery's six-kernel replay compares the file with itself** (challenge = solution). Statement fidelity rests on the Cairn exact-target job and on our reading (IL-G-004).
4. **[issue] Toolchain and pins.** 555tery commits no `lake-manifest.json`. Upstream CI uses Lean v4.36.0, the seat replay used 4.33.1, and Cairn pins Mathlib v4.33.1 (IL-G-005, IL-X-016).
5. **[issue] The Cairn record is stale.** It is tied to revision 21274b81, which failed in Cairn's environment; the fixed revision was not re-uploaded (IL-G-006, IL-X-002).
6. **[concern] Correlated AI verification.**
   - 555tery: ChatGPT-6.2 author, a GPT-6.2 reviewer, a GPT-family project seat.
   - Strjker: Claude and Gemini authors.
   - This checker: a Claude-family model.
   - There is no human check anywhere (IL-G-007).
7. **[gap] The 555tery block's continuum constant (2.212401) and F_p^n value (0.542352) are unproved** (IL-G-008).
8. **[blindspot] Lipnik's 2023 TU Graz thesis (Ch. 5) was not read**; it may hold Z₅^d search data (IL-G-009).
9. **[gap] Citation lists incomplete.** Semantic Scholar refused the EPS citation list (HTTP 429), and Elsholtz–Pach's list is incomplete (IL-G-010).
10. **[blindspot] Literature databases.** MathSciNet, zbMATH and Google Scholar were not searched, although the playbook (DC-15) asks for them (IL-G-011).
11. **[gap] No specialist confirmation of any novelty verdict** (IL-G-012).
12. **[issue] Note 24's novelty wording needs correction.** W1 is anticipated; the transfer is partly anticipated (IL-G-013).
13. **[gap] The 2-D capacity window needs a conditional update** to [14119/48000, 2/5] (IL-G-014).
14. **[issue] Claims living outside arXiv.** Both imported claims sit on GitHub, Zenodo or Cairn, so arXiv-only sweeps miss them (IL-G-015; LO-G-096).
15. **[dilemma] Whether to notify the GGK authors.** This is the user's call, and the user writes any outreach (IL-G-016).
16. **[blindspot] Strjker's Theorem W** (a conditional 7/24 ceiling) was not analysed against W2 beyond the width check on 555tery's block (IL-G-017).
17. **[gap] CI logs and artifacts were not read** (they need authentication); only job and step conclusions were (IL-G-018).
18. **[issue] Full-library build.** The "Lean statements" full-library build failed at b5741cbf (IL-G-019).
19. **[gap] Elsholtz–Pach and the mod-8 gain.** Whether Elsholtz–Pach knew the mod-8 shell-spacing gain is unresolved (IL-G-020).
20. **[hole] Untargeted spot checks.** Both spot checks are random; there was no targeted boundary search (IL-G-021).
21. **[gap] D₂(7), D₂(8), D₂(9) are not exact**, so the bases 4.3589, 5.1962 and 5.3852 are lower bounds (IL-G-022).
22. **[dilemma] Which constant to call "the record"** (IL-G-023; LO-G-104).
23. **[concern] "555tery's constant" is not a property of the block.** It is a rounded consequence of the finite density (IL-G-024).
24. **[issue] Licence and policy.** 555tery has no licence and an AGENTS.md that contradicts the file's content. The Cairn copy is CC BY 4.0 (IL-G-025).
25. **[gap] V_extra C13's "RESULTS_INDEX row C-96" was not found at the pin** (IL-G-026, IL-X-014).
26. **[issue] Strjker's Lean main theorem is existential**, weaker than the headline (IL-G-027, IL-X-004).
27. **[concern] Moving target.** Strjker v2 appeared after notes 21 and 24, so citations must pin commits (IL-G-028).
28. **[gap] Ephemeral scripts.** My scripts live in an ephemeral scratchpad; only their hashes are recorded (IL-G-029).
29. **[blindspot] Other imported claims not re-read today:** Gad-Allah's constant-factor claim, Korsky's harmonic-triple transfer, Hunter's unpublished k-AP improvements (IL-G-030).

## Contradictions / disputed points
- **Label of the 555tery constant (open).**
  - "proof-checked" in the seat file, GLM B050 and `reconciled/LO_claims.csv` (LO-C-142);
  - "proof unverified" on Cairn;
  - "keep reported" in XG1-X-008.
  - This note grades it Partly with GLM label `reported` (IL-X-001).
- **Which 555tery revision (source-dependent).** Cairn's C-58 and its review refer to 21274b81. The seat, the atlas and this note refer to b5741cbf (IL-X-002).
- **Strjker's verification status (moving target).** v1: Python verifier, Lean planned. v2 (30 Nov 02:25 PST): "fully kernel-verified" (IL-X-003).
- **Strjker headline vs Lean (equivocation).** The headline C₂ ≈ 2.666404; the Lean main theorem is only ∃C < 2.666539; the explicit 5333/2000 appears in the audit only (IL-X-004).
- **Novelty of W1 (resolved: anticipated)**, by Strjker's Lemma H (IL-X-005).
- **Generic transfer (resolved, partly anticipated).** EHPS p. 3 and Strjker's Lemma A; the rigorous EG cap was not found elsewhere (IL-X-006).
- **Parity trick (source-dependent).** Known in Z_m^n (EP 2019); the integer analysis was not found (IL-X-007).
- **Petrov–Pohoata's c < 5 expectation vs 5.1962 (resolved).** Different construction type (IL-X-008).
- **"Recurring 73" (resolved: coincidence).** 73/250 = 0.292 is the rounding of 0.29253; 73/288 = 1/4 + 1/288 (IL-X-009). This settles note 21's speculation.
- **555tery stated 2.219010 vs block-supported 2.212401 (resolved: compatible).** The stated value is a weaker valid consequence (IL-X-010).
- **2-D window (moving target).** [7/24, 2/5] vs a block area of 14119/48000 if 555tery holds (IL-X-011).
- **Snapshots (moving target).**
  - Strjker went from one commit to two, and from 4 to 7 unique views and 0 to 1 download (IL-X-012).
  - 555tery's last push went from 09:37 / 09:58 UTC to 10:22 UTC (IL-X-013).
- **RESULTS_INDEX row C-96 (open).** Cited at the pin but absent there (IL-X-014).
- **CLP's 1.848 (resolved).** A normalization slip (C5; IL-X-015).
- **CI vs replay vs Cairn environments (source-dependent)** (IL-X-016).
- No contradiction with resolutions C1–C22 was found. C5's values for 555tery (2.219010) and Strjker (2.219927) are confirmed, and C19's walls are consistent with both imported blocks.

## Leads not followed
- **An independent Lean replay** of 555tery (b5741cbf) and of Strjker v2 (ee2f77f4), by a human or a non-Claude model. Not done: no toolchain, and the policy forbids installing one.
- **A finer 555tery rectangle certificate** (more strips, no 0.999² rounding), giving a formal C below 2.2156, and in the limit toward 2.2124. Not done: it would mean editing someone else's Lean proof, which is out of scope.
- **Running a 4-D trick on 555tery's 2-D block** (fibre upgrade over its own flat zones, as Strjker did for EHPS) [speculation]. Not done: time.
- **The full Strjker block condition** by exact LP or Farkas certificates over all 3,078 cell triples. Not done: it is a re-implementation of the author's verifier, beyond "small arithmetic".
- **Reading Lipnik's thesis and Proske's work**, and asking the Graz group whether D₂(5) = 10 or Z₇² blocks of size 19 are known. Not done: the thesis was not found, and no outreach is authorised.
- **Locating `RESULTS_INDEX.md`** on 555tery's `main` branch. Not done: time; low value.
- **Semantic Scholar retry for EPS citers with an API key.** Not done: no key, and the private-data rule applies.
- **A Cairn re-submission check of b5741cbf.** Not done: it would require acting on a third-party platform.

## Weird, opposite and distorted angles
- **A certificate that undersells itself.** The first formal improvement of Behrend–EHPS rounds its own density down to three decimals (0.29253 → 0.292) and leaves about 0.0066 of constant on the table. The "record" is an artefact of a rounding choice. [derived]
- **Rediscovery at AI speed.** Two AI pipelines (Strjker's subagents, then this dossier's note 24) proved the same reflection lemma about 12 hours apart, neither citing the other. Priority in this field is now measured in hours, on GitHub. [documentary]
- **"Kernel-verified" can mean the weaker statement.** Strjker's README headline is 2.666404, but the kernel-checked main theorem says only "some C below EHPS". 555tery's "six kernels" replay the same file they would be compared against. Strong words, narrower content. [documentary]
- **Two 73s, two meanings.** One is decimal rounding, the other is 72 + 1. Numerology across claims is noise. [derived]
- **Invisible records.** Every constant in §3 changes densities by a factor of 2 only beyond N ≈ 10^{3576} (555tery's block, if valid), 10^{1.97·10⁵} (555tery as stated) or 10^{1.65·10⁷} (Strjker). [numerical]
