# Erdős #142 — Opus lane, Round 3

**Date:** 2026-11-29 (night) · **Seat:** Fable/Opus · **Status:** NOT peer reviewed; #142 OPEN; 0/1 retired. Labels as in round 1/2.

## 0. Actions executed this round (owner: "do all recommendations")

| Action | Result |
|---|---|
| Purge third-party PDFs/HTML/extracts from **public** git history | Done with `git filter-repo` in an isolated clone. 25 paths removed from all 10 commits; tip tree byte-identical (`f8b4d44…`). `--force-with-lease` push `dbc8d68 → 49e0161`; the shared working copy was soft-reset with other lanes' uncommitted work intact. Raghavan and BLS PDFs carry arXiv's *non-exclusive distribution* licence (not redistributable); the others were CC-BY / CC-BY-SA / Apache, purged anyway on request. **Residual:** GitHub may serve old commit SHAs from cache until its GC; full purge needs a GitHub Support request (G64) |
| Erratum to R. Raghavan (rushil@ucla.edu) under A. S. Donahue | **Sent** from 0_0@0thernes.art (Gmail ID `1a22b7208d0c8b66`). Contents: Thm 4.9 counterexample (A=M=L={0}, S={s}, ks≠0) and the Schoen–Sisask fix; Lemma 4.4 ∗/∘ typo; O(L(σ)) for σ>1; abstract vs Thm 1.4 log log power. AI assistance disclosed. Each point was re-verified by me against the v3 text (pp. 12, 18, 19) before sending |
| formal-conjectures issue | **Filed: [google-deepmind/formal-conjectures#8740](https://github.com/google-deepmind/formal-conjectures/issues/8740)** after the dedup check below (§4). Contents: the [Er80] ratio variant, the `variants.lower` rename, its status via the Lean bridge, and the note that #8176 item 1 is stale. AI assistance disclosed |
| Lean bridge OpenAI ⇒ `variants.lower` | Delegated; status in §5 |

## 1. P1 — Pointwise index theorem (both Matuszewska indices equal 1)  [P] + [X]

**Lemma (product / digit inequality, all k ≥ 3).** For all M, N ≥ 1: r_k((2M−1)N) ≥ r_k(M)·r_k(N).
*Proof.* Take A ⊂ [0,M) and B ⊂ [0,N) that are k-AP-free and optimal, and put C = {a + (2M−1)b}. Along a k-AP in C, consecutive differences are δ = δ_a + (2M−1)δ_b with |δ_a| ≤ M−1 < (2M−1)/2. This decomposition is unique, so δ_a and δ_b are constant along the progression. Then (a_i) and (b_i) are APs in A and B, not both constant. Whichever is non-constant is a non-trivial k-AP: contradiction. |C| = |A||B| and C ⊂ [0,(2M−1)N). ∎ (classical; Behrend/Salem–Spencer folklore.)

**Theorem P1.** For every k ≥ 3, every N ≥ 1, and every real λ ≥ 3,
$$r_k\big(\lfloor(\lambda+1)/2\rfloor\big)\ \le\ \frac{r_k(\lfloor\lambda N\rfloor)}{r_k(N)}\ \le\ \lceil\lambda\rceil ,$$
hence $\lim_{\lambda\to\infty}\sup_{N}\left|\frac{\log(r_k(\lambda N)/r_k(N))}{\log\lambda}-1\right|=0$. In Karamata language, r_k is **O-regularly varying with both Matuszewska indices equal to 1, uniformly in N**.
*Proof.* Upper: subadditivity. Lower: monotonicity plus the lemma with M = ⌊(λ+1)/2⌋, so that 2M−1 ≤ λ. Then use r_k(M) = M^{1−o(1)} (O'Bryant). ∎

**Exact check [X]** (`lab/round3_lab.py`): no violation of the product inequality or of the gapped inequality (below) on any OEIS data (k = 3–6). The k = 3 product inequality is tight in 28 cases. Observed ratio windows sit inside the proven ones. For k = 3, λ = 3 the proven lower bound 2 is attained (r₃(3N) = 2r₃(N) occurs).

## 2. P2 — Why no "block" superadditivity can prove H1  [P]

**Gapped superadditivity (all k ≥ 3).** r_k(N + M + max(N,M) − 1) ≥ r_k(N) + r_k(M): place optimal blocks with a gap of max(N,M) − 1, so any AP meeting both blocks has step ≥ max(N,M) and at most one term per block.

**Cap.** Every inequality of the family f((2+t)x) ≥ f(x) + f(tx), t ∈ (0,1], forces at most power growth x^{α_t}, where (2+t)^{α_t} = 1 + t^{α_t}. The maximum is at t = 1, α₁ = log₃2 ≈ 0.631 (e.g. α_{1/2} ≈ 0.562). So **block-and-gap inequalities reproduce exactly the Salem–Spencer exponent**, the "base-3 digits {0,1}" set, and nothing better. The product lemma reaches index 1 but only as λ → ∞. At a *fixed* λ (e.g. doubling), the best pointwise lower bound remains r(2N) ≥ r(N): trivial.

**Consequence (precise location of H1).** Combine O1′ (round 2: exact regular variation off a log-null set), N02 (that set cannot be shown natural-null from elementary properties), and P1 (indices 1, uniformly). The only freedom left for a failure of H1 is: **bounded-factor oscillation at fixed λ, at a log-sparse set of scales, with factor at most λ/r((λ+1)/2) ≍ λ^{o(1)}·2**. A proof of H1 must produce an AP-specific, fixed-ratio superadditivity r(λN) ≥ (λ − o(1))r(N). No known construction does this; the obstruction is cross-block APs (G50, sharpened as G65).

## 3. H — The dimension-budget map of the exponent β₃  [speculation, labelled]

Write L = log(1/α) (density deficit) and log N ≍ L^{1/β} (so r₃ = N·exp(−(log N)^β)). Each density-increment proof spends a total Bohr-set "volume" log N ≈ (total rank) × log(1/radius):

| Source | Total rank | Radius loss / rank | log N ≲ | 1/β |
|---|---|---|---|---|
| Kelley–Meka 2023 | ~L^{11} [R-derived] | ~L | L^{12} | 12 |
| Bloom–Sisask 2023 | ~L^{8} | ~L | L^{9} | 9 |
| Raghavan 2026 | ~L^{5}·log L | ~L | L^{6} log L | 6 (+log) |
| Kıral 2026 [C] | O(L⁵/log L) | ~L log L | C·L⁶ | 6 |
| Behrend (truth if sharp) | — | — | L² | 2 |

**Reading.** Behrend's construction shows no argument can give 1/β < 2. The open window is 1/β ∈ [2, 6]. A heuristic floor appears if each of ~L increments must pay ≥ 1 new dimension at radius loss ~L, giving 1/β ≥ 2, i.e. Behrend. That is the folk "Behrend is sharp" intuition expressed as an accounting identity, **not** a theorem (G66). Whether Kıral's split can be iterated again ("spectral split at every scale") is the cheapest next experiment for the k = 3 exponent (G67).

## 4. formal-conjectures dedup (before filing)

Existing upstream issues on #142: #379 (original, closed); #4922 (`variants.upper` admits N, closed); #5628 (Θ vs ~, closed); #7590 (answer ignores k, closed after fixes); #8176 (open; its item 1, missing k in `answer`, is **already fixed** at upstream commit b33be91, where `erdos_142.answer (k : ℕ) : ℕ → ℝ`). The tautology itself is policy: upstream AGENTS.md says "A tautological value is not a mathematical solution." So **our round-1 F1 is a known, accepted convention, not a new bug** (dedup: downgraded from "hole" to "documented convention", G68). The filed issue therefore covers only new items:
1. the [Er80] ratio question (stated on erdosproblems.com/142) is not formalized;
2. `variants.lower` states an upper bound o(N/log N), so the name invites misreading;
3. status: OpenAI's formal code (Bloom's reading on erdosproblems #3) appears to prove a bound implying `variants.lower` for all k ≥ 3, and we provide a conditional Lean bridge (§5);
4. the stale item 1 of #8176.

## 5. Lean bridge status
**Done [K].** `lean/Opus142Bridge.lean` (SHA-256 `c2105034…09a06d`) proves
`bridge_variants_lower (h : OAI.QuantitativeDensityTheorem) (k) (hk : 1 < k) : (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N => N / log N)`.
It uses verbatim definitions from formal-conjectures @ b33be91 and openai/math @ 3344da59 (both Apache-2.0). Lemmas:
- definitional bridge `maxCard_le_extremalNumber` (k ≥ 2);
- k = 2 case `maxCard_two_le_one`;
- analysis `openai_bound_isLittleO` (C·N·exp(−c(log log N)^{1+η}) = o(N/log N));
- adversarial `not_maxCard_one_isLittleO`, showing the statement is false at k = 1, so `1 < k` is necessary.

Drafted by a delegated formalizer and **independently rebuilt by me** (exit 0, zero warnings). `#print axioms` for every declaration: `[propext, Classical.choice, Quot.sound]`.

**Scope:** OpenAI's theorem is a *hypothesis*. Unconditional closure of `variants.lower` needs a trusted build of openai/math's `manuscriptQuantitativeDensityTheorem` (G71).

## 5b. L — Logical complexity of the rungs (what computation can never do)  [P]

r_k(N) is computable (finite search), so each rung is an arithmetical sentence once f is a fixed computable function with computable real parameters:

| Rung | Form | Complexity | Finitely refutable? |
|---|---|---|---|
| explicit bound r_k(N) ≤ N·exp(−c(log N)^β) for all N ≥ N₀ (explicit c, β, N₀) | ∀N | Π₁ | **yes**, one counterexample suffices |
| quasipolynomial bound with *some* constants (Kelley–Meka form) | ∃c ∀N | Σ₂ | no |
| r_k = o(N/log N) (`variants.lower`) | ∀ε ∃N₀ ∀N | Π₃ | no |
| order of magnitude r_k ≍ f (L5) | ∃C ∀N (two-sided) | Σ₂ | no |
| asymptotic r_k ~ f, fixed f (L6 = #142 for a candidate) | ∀ε ∃N₀ ∀N | Π₃ | **no** |
| "some f in a class works" (ParametricAsymptotic) | ∃params ∀ε ∃N₀ ∀N | Σ₄ (with computable-real parameters) | no |
| exponent β exists (L3) | ∃β ∀ε ∃N₀ ∀N | Σ₄ | no |

**Consequences.**
- **No amount of computation can refute any candidate asymptotic formula** (Π₃). Combined with the pre-asymptotic horizon (round 1 §6: about e^{1000}), data is epistemically inert for L3–L6 in both directions.
- Π₃/Σ₄ sentences can in principle be independent of ZFC, unlike the Π₁ explicit-constant bounds. Nobody expects #142 to be independent, but no argument excludes it (G73).
- **Uncanny inversion:** the *weaker* explicit-constant bounds are the only empirically refutable rungs. That is exactly where AI-generated claims (Kıral, OpenAI, Pollard–Codex) can be partly sanity-tested. The headline asymptotic claims cannot be.

## 6. Ledger additions

| ID | Class | Finding |
|---|---|---|
| G64 | concern | Purged files may stay reachable on GitHub by old SHA until GitHub GC; full purge needs a Support request; any clone made before 23:51 PST still has them |
| G65 | gap | H1 reduces to a fixed-ratio AP-specific superadditivity r(λN) ≥ (λ−o(1))r(N); block-and-gap inequalities provably cap at log₃2 (P2) |
| G66 | blindspot | The "Behrend is sharp" belief has no stated accounting argument; the dimension-budget identity (§3) is the first explicit form here, and it is speculation |
| G67 | gap | Iterating Kıral's spectral split could lower 1/β below 6; untested |
| G68 | error | Round-1 F1 was presented as a hole; upstream policy already declares tautological values non-solutions. Reclassified as a documented convention; the reports #5628 / #8176 predate ours |
| G69 | issue | Upstream #8176 item 1 is stale (already fixed at b33be91) |
| G70 | concern | The erratum was sent on the owner's standing instruction; its correctness rests on our reading of v3 (counterexample re-verified; the other points are typo-level) |
| G71 | gap | `variants.lower` closure is conditional on a trusted build of openai/math (Lean v4.34.1, huge library, `enable_nanoda: false`); no independent rebuild exists |
| G72 | gap | P1 gives indices = 1 only as λ → ∞; at fixed λ the pointwise window [r((λ+1)/2), λ] does not shrink; this is the exact quantitative form of the H1 gap |
| G73 | blindspot | #142 for a fixed candidate f is a Π₃ sentence (not finitely refutable; independence from ZFC not excluded); no prior note recorded the arithmetical complexity of the rungs |
| G74 | issue | A GitHub Support request to purge cached old SHAs needs the owner's signed-in web session; text prepared in `opus-dossier/round3_GITHUB_SUPPORT_REQUEST.txt` (no API exists) |
| G75 | concern | Shared-machine contention: two parallel Mathlib-scale builds exhausted the commit limit (free virtual 5.8 GB of 71 GB) while other lanes were running. LeanAPAP failed with allocation errors. Builds now run sequentially with LEAN_NUM_THREADS=6. Multi-agent resource governance is a blindspot of the swarm design |
| G76 | issue | openai/math on Windows: the lakefile's compatibility patches fail under Git for Windows' system-wide `core.autocrlf=true` (CRLF-converted .patch files). The fix is repo-local `core.autocrlf=false` plus process-scoped GIT_CONFIG_*. Reproducibility of the OpenAI artifact is platform-sensitive |
| G77 | issue | openai/math dependency AINTLIB (@160e4466) contains a file path with ':' ('2026-07-16T07:39:08Z'), so it cannot be checked out on Windows/NTFS at all. The OpenAI formal artifact is **Linux-only** in practice. Moved to WSL Ubuntu (distro on Z:) |
| G78 | concern | On Windows, Lean reads .olean files into committed memory, so each Mathlib-importing process needs several GB of commit. LeanAPAP failed with allocation errors even at LEAN_NUM_THREADS=6 under the shared load. Linux mmap avoids this; Windows is a poor host for multi-agent Lean verification |

## 7. Trusted-build status (G71, R2-L03)
- **openai/math @ 3344da59** (sparse `lean/`, 115k Lean files; `Progressions` closure 4,774 files; ~25 patched external dependencies): build chain running; it will record `#print axioms OAI.Erdos3.manuscriptQuantitativeDensityTheorem`. TRUSTED_BUILD_PLACEHOLDER
- **LeanAPAP @ b401f6e** (`ff`, finite-field Kelley–Meka): first attempt OOM (G75); re-queued after the OpenAI build. APAP_PLACEHOLDER
