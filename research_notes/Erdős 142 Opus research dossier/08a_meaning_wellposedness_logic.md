# 08a · What would a solution of Erdős #142 even be? Meaning, well-posedness, formalization, logic, computability and the hierarchy of versions

Scope: the logical, philosophical and formal meaning of "Prove an asymptotic formula for r_k(N)". Researcher 08a (Opus). Written 2026-11-29.

**Epistemic tags.** [PROVEN] means a theorem with a citation, or an elementary derivation written out here (marked "derived here"). [CONSENSUS] means standard and uncontroversial. [HEURISTIC] means a plausibility argument. [SPECULATION] means a guess. [UNVERIFIED] means I could not confirm it from a primary source, or it rests on an unrefereed claim.

**Fetch log.** All files below were fetched on 2026-11-29.
- formal-conjectures `main` at commit `d0fda0934a9d758a213534fe0c14936c4386f777`. The file `FormalConjectures/ErdosProblems/142.lean` was last changed by commit `c55b4a316` on 2026-11-23, "fix: more parameterized answers (#7990)".
- mathlib4 `master` at commit `22acaf0314abae7e1cfd1982b928f2fa5ec872a7`.
- openai/math at commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
- erdosproblems.com/142 (page last edited 27 Nov 2026), its forum thread, and erdosproblems.com/3 (page last edited 16 Oct 2026).

**Notation used throughout.**
- r_k(N) is the Erdős quantity.
- h_k(N) := log(N / r_k(N)) ≥ 0 is the "log-saving".
- λ_k(N) := log h_k(N) / log log N is the "exponent-of-saving".
- θ_k := lim λ_k(N), if the limit exists.
- Logs are natural unless stated otherwise.

---

## Q1. How does formal-conjectures formalize "an asymptotic formula", is that faithful, and how does it compare with Mathlib?

### Takeaway
The current Lean statement is `(fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k`, where the answer is a `sorry`-defined function. Formally it is **trivially satisfiable**: set `answer k := fun N => r k N` and use reflexivity. The repository says openly that such tautological answers are "outside of the scope". So the formal statement captures the *shape* of #142 (asymptotic equivalence, faithful domain {1..N}, faithful non-triviality for k ≥ 2), but not its *content* ("explicit" f). That content lives only in human judgement.

The file has a documented bug history:
- First it was too weak: Θ instead of ~, and a trivial O-variant.
- Then it was false: the answer omitted the parameter k.
- Now it is merely tautology-loopholed.

It also contains a misnamed and probably stale variant, `variants.lower`.

Mathlib's `rothNumberNat` is mathematically the same as r_3 (via translation), but it is a different, *computable* definition on [0, N). No bridging lemma between the two exists.

### Cited Findings
- [PROVEN] **The current declarations** (Apache-2.0 code, quoted verbatim from the file) — [142.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean):
  ```lean
  noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard
  def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry
  @[category research open, question value, AMS 11]
  theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
    sorry
  @[category research open, AMS 11]
  theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
      (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
    sorry
  def erdos_142.variants.isTheta.answer (k : ℕ) : ℕ → ℝ := sorry
  @[category research open, question value, AMS 11]
  theorem erdos_142.variants.isTheta (k : ℕ) :
      (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by
    sorry
  def erdos_142.variants.three.answer : ℕ → ℝ := sorry
  @[category research open, question value, AMS 11]
  theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer
  ```
  The docstring of `erdos_142` glosses the statement as "find f_k with r_k(N)/f_k(N) → 1". The file also contains the comment `-- TODO(firsching): at known upper bounds for small k`.
- [PROVEN] **The underlying definitions** — [FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean):
  - `Set.IsAPOfLengthWith s l a d := ENat.card s = l ∧ s = {a + n • d | n < l}`. An AP is a *set* of exactly l elements, so for l ≥ 2 the condition d ≠ 0 is forced by the cardinality clause.
  - `Set.IsAPOfLengthFree s l := ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1`.
  - `maxCard k N := sSup {S.card | S ⊆ Finset.Icc 1 N, IsAPOfLengthFree S k}`, declared `noncomputable`.
  - The file proves `maxCard_zero N = N` and `maxCard_one N = N`.
  - It also defines `Finset.maxAPFreeCard k s`, the "given finset" version.
- [PROVEN] **The answer loophole is acknowledged policy.** CONTRIBUTING.md says that filling the answer definition and proving the statement "*does not* by itself mean that the problem has been solved". It gives the example that the set {n | P n} itself is a trivial answer. It states that whether an answer is mathematically meaningful "is outside of the scope of this repository" — [CONTRIBUTING.md, "Problems that require answers"](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md#problems-that-require-answers).
  - The reviewer note on PR #5810 repeats this for #142: the tautological answer `r k` "still closes these; per CONTRIBUTING.md that is out of scope" — [PR #5810](https://github.com/google-deepmind/formal-conjectures/pull/5810).
- [PROVEN] **Formalization history of 142.lean**, from the commit list — [commits](https://github.com/google-deepmind/formal-conjectures/commits/main/FormalConjectures/ErdosProblems/142.lean):
  - Intake issue #379, opened 2025-07-15 by mo271 — [#379](https://github.com/google-deepmind/formal-conjectures/issues/379). First version merged in PR #555 on 2025-08-27.
  - Commit `bf0ea56fa`, 2025-11-11: "fix: exclude `0` and `1` cases when using `Set.IsAPOfLengthFree.maxCard` (#1187)". Researcher 10 reports that `variants.lower` was false at k = 0 before this fix (r = N is not o(N/log N)). I did not inspect the pre-fix file myself.
  - Issue #4922, 2026-08-13: an earlier `variants.upper (k) : r k =O answer(sorry)` was satisfied by the trivial answer N, with a kernel-checked trivial proof attached — [#4922](https://github.com/google-deepmind/formal-conjectures/issues/4922).
  - Issue #5628, 2026-09-11: `erdos_142` and `variants.three` used `=Θ[atTop]`, which `2·r k` satisfies, instead of an asymptotic formula. The issue says it was "Found by a language-model audit… Not reviewed by a human" — [#5628](https://github.com/google-deepmind/formal-conjectures/issues/5628).
  - PR #5810, merged 2026-09-12: switched to `~[atTop]` (Mathlib's `Asymptotics.IsEquivalent`, as in files 272 and 507). It replaced `variants.upper` by `variants.isTheta` and noted that the trivial linear bound no longer works because r_k = o(N) — [PR #5810](https://github.com/google-deepmind/formal-conjectures/pull/5810).
  - PR #7327, merged 2026-10-14: replaced `answer(sorry)` by `def … answer` throughout — [PR #7327](https://github.com/google-deepmind/formal-conjectures/pull/7327).
  - Issue #7590, 2026-10-24, found by Claude Code agents according to its disclosure: after #7327 the type `answer : ℕ → ℝ` ignored k. The ∀k statement was then false for every answer, because "r 0 N = N and r 2 N ≤ 1". Lean proofs of the negations were supplied — [#7590](https://github.com/google-deepmind/formal-conjectures/issues/7590). It was apparently fixed by commit `c55b4a316`, "fix: more parameterized answers (#7990)", on 2026-11-23; I matched the two by commit message and date and did not read the diff. The issue was closed on 2026-11-25.
  - Issue #8176, opened 2026-11-22 and **still open**: it reports the same arity defect. Its proposed fix adds `hk : 2 < k`, which current `main` does not have. It also asserts "r_1(N) = 0", which contradicts the repository's own `maxCard_one N = N` — [#8176](https://github.com/google-deepmind/formal-conjectures/issues/8176).
  - PRs #2834 and #3350 were closed unmerged on 2026-03-03. Their title was "formally solved `erdos_142.variants.bloom_sisask`". PR #3350's body says the proof was generated by "Claude Sonnet 4.6 in OpenCode harness" and "Applies the `research formally solved` loophole pattern" — [PR #3350](https://github.com/google-deepmind/formal-conjectures/pull/3350), [PR #2834](https://github.com/google-deepmind/formal-conjectures/pull/2834).
- [PROVEN] **`variants.lower` is probably stale.** erdosproblems.com/3 now reports a formalised proof of the Erdős–Turán conjecture and a companion PDF that *claims* r_k(N) ≤ exp(−(log N)^{c_k})N for all k ≥ 3. It also says r_k(N) ≪_C N/(log N)^C for every C is "now known for all k ≥ 3" (see #140) — [erdosproblems.com/3](https://www.erdosproblems.com/3).
  - The formal-conjectures file 3.lean marks `erdos_3` as `research solved`. Its docstring says "proved by an internal OpenAI model in September 2026 [OAI26]", and it links a Lean proof — [3.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean).
  - OpenAI's Lean model file defines `QuantitativeDensityBound k := ∃ C c η > 0, ∀ N ≥ 3, extremalNumber k N ≤ C·N·exp(−c·(log log N)^{1+η})`. It defines `QuantitativeDensityTheorem := ∀ k ≥ 3, QuantitativeDensityBound k`. `Conclusions.lean` proves `QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem` — [Model.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean), [Conclusions.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean).
  - The stronger quasipolynomial bound appears only in the PDF: "Theorem 1.1… r_k(N) ≤ C_k N exp(−c_k (log N)^{β_k})", with the exponent not optimized and "no improvement of the three-term exponent is claimed" — [paper.pdf](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).
  - The OpenAI README warns: "Some of the unformalized results could have issues" — [README](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/README.md).
- [PROVEN] **Mathlib's 3-AP definitions** — [Defs.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/AP/Three/Defs.lean):
  - `ThreeAPFree s` (the additive form of `ThreeGPFree`) means ∀ a, b, c ∈ s, a + c = b + b → a = b. Non-triviality is encoded algebraically.
  - `addRothNumber s` is the largest 3AP-free subset of a finset. It is a plain `def` via `Nat.findGreatest`, and a decidability instance for `ThreeAPFree` on finsets exists.
  - `rothNumberNat N := addRothNumber (range N)`, i.e. the set {0, …, N−1}.
  - `addRothNumber_Ico a b = rothNumberNat (b − a)`: translation invariance.
  - `rothNumberNat_add_le`: subadditivity. Its docstring notes that Fekete's lemma gives existence of lim rothNumberNat N / N.
  - The docstring is stale: it calls Bloom–Sisask 2020's O(N/(log N)^{1+c}) the "significant refinement" and never mentions Kelley–Meka.
- [PROVEN] **Mathlib's Behrend and Roth theorems** — [Behrend.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean), [Corner/Roth.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/Corner/Roth.lean):
  - `Behrend.roth_lower_bound : (N : ℝ) * exp (-4 * √(log N)) ≤ rothNumberNat N` holds for all N. A strict version holds for N ≥ 4096. The constant 4 is cruder than Behrend's asymptotic 2√(2 log 2) ≈ 2.355.
  - Roth's theorem in qualitative form, `rothNumberNat_isLittleO_id`, is proved via the corners theorem and triangle removal.
  - `Mathlib/Combinatorics/HalesJewett.lean` contains `exists_mono_homothetic_copy`, which its docstring describes as a generalization of van der Waerden's theorem — [HalesJewett.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/HalesJewett.lean).
  - My search of the mathlib tree found no general-k Roth number and no Szemerédi theorem.
- [PROVEN] **Other Lean definitions of r_k exist outside Mathlib.**
  - OpenAI defines `HasAP A k := ∃ a d, 0 < d ∧ ∀ i < k, a + i*d ∈ A` and `extremalNumber k N` as a sup over subsets of `Icc 1 N` — [Model.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean).
  - A Lean proof of Erdős #139, r_k(N) = o(N) for all k, exists. It imports `Wikipedia.SzemeredisTheorem`. Its header lists "Formal authors: Codex, GPT-5.6 Sol" and "Copyright (c) 2026 Boris Alexeev" — [Erdos139.lean](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos139.lean). formal-conjectures 139.lean links it as `formal_proof` — [139.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/139.lean).
  - LeanAPAP, a Mathlib-style project by Yaël Dillies and Bhavik Mehta, aims to formalize Kelley–Meka following Bloom–Sisask's exposition, in both the finite-field case and the integer case. Its README describes partial content — [LeanAPAP README](https://github.com/YaelDillies/LeanAPAP). Its current completion status is [UNVERIFIED].
- [PROVEN] **Benchmark context.** formal-conjectures is described in Firsching et al., *Formal Conjectures: An Open and Evolving Benchmark…* (arXiv:2605.13171, NeurIPS 2026 Datasets and Benchmarks track): 7559 statements, of which 1642 are open conjectures. The paper presents AI-generated proofs and disproofs as an auditing mechanism — [arXiv:2605.13171](https://arxiv.org/abs/2605.13171).

### Inferences
- [PROVEN, derived here] **Formal triviality.** With `def erdos_142.answer k := fun N => (r k N : ℝ)` the theorem is `IsEquivalent.refl`. The same holds for `isTheta` and `three`. The Lean statements therefore carry no mathematical information beyond fixing the *relation* (~ vs Θ) and the *quantity* r_k.
- [HEURISTIC] **Faithfulness verdict.** The statement is faithful in its relation (~ is exactly "asymptotic formula"), its domain (`Icc 1 N`, as on the site) and its non-triviality for k ≥ 2. It is too weak, in fact empty, in the answer slot. It is too broad but harmless in k: the ∀ k range includes the degenerate cases k = 0, 1, 2. It cannot express a negative or corrective answer (see the weird angles). It is not ill-posed as a Lean proposition, but it is ill-posed as a benchmark target, because a solution is not machine-recognizable.
- [PROVEN, derived here] **`variants.lower` probably follows from formal results, conditional on OpenAI's library compiling as claimed.** For k ≥ 3: r_k(N)·(log N)/N ≤ C·exp(log log N − c(log log N)^{1+η}) → 0. For k = 2, r_2 = 1. The definitions agree for k ≥ 2: `HasAP` with d > 0 matches FC's set-AP of cardinality k with d ≥ 1. So the FC tag `research open` on `variants.lower` looks stale. The same file thus has `erdos_3`, a strictly harder consequence of the same Lean development, marked solved, and `variants.lower` marked open. Researchers 10 and 14 independently reached the same conclusion. Nobody has written the bridge lemma.
- [HEURISTIC] **The name `variants.lower` is inverted:** it is an *upper* bound on r_k. Per the erdosproblems text, the statement comes from a sentence about the prize of #3, not from #142's question.
- [PROVEN, derived here] **Mathlib vs formal-conjectures for k = 3.** By `addRothNumber_Ico` with a = 1, b = N + 1, `rothNumberNat N = addRothNumber (Icc 1 N) = r 3 N` mathematically. So Behrend's lower bound, and hence statement (i) of Q2 for every k ≥ 3, is formally reachable now. The ingredients are: Mathlib's Behrend bound, the trivial upper bound, a bridge lemma `maxCard 3 = rothNumberNat`, and monotonicity r_3 ≤ r_k. The last holds because a k-AP contains a 3-AP when k ≥ 3, so 3AP-free sets are k-AP-free. I found no such bridge in formal-conjectures: `gh search code rothNumberNat` returned nothing.
- [PROVEN] **Computational content differs.** Mathlib's `rothNumberNat` is an executable `def`, exponentially slow. FC's `maxCard` is `noncomputable` (sSup). OpenAI's `extremalNumber` is `noncomputable` (classical `Finset.sup`). Three definitions, two indexings and two conventions for k ≤ 1. See Q7.

### Gaps
- I did not build any of the Lean projects. So "OpenAI's `QuantitativeDensityTheorem` is kernel-checked" rests on OpenAI's repository, formal-conjectures' acceptance of the `formal_proof` link, and erdosproblems.com/3's statement [UNVERIFIED by me].
- I did not check whether any open PR updates `variants.lower`. `gh search prs "erdos 142"` showed none.
- I did not verify the LeanAPAP completion status, or whether a formal Kelley–Meka exists anywhere.
- I did not verify what the old `variants.bloom_sisask` stated or why it was removed. It is absent from current `main`.

---

## Q2. The hierarchy of statements (i)–(vi): what current bounds imply for each

### Takeaway
Only the *exponential-scale* statements are settled:
- (i) log r_k(N) ~ log N, i.e. r_k = N^{1−o(1)}, is trivially known for all k ≥ 3.
- r_k = o(N) is known.
- Beating every power of log is known: k = 3 since 2020/2023, and all k since the 2026 OpenAI Lean development, if accepted.

Everything from "θ_k exists" upward is open for every k ≥ 3, and so are the Θ-version and the ~-version. For k = 3 the exponent-of-saving is trapped in [1/9, 1/2], or in [1/6, 1/2] if Raghavan's 2026 preprint is right. #142 asks for h_k(N) to within *additive o(1)*, while we do not even know its *exponent* to within a factor of about 3 to 4.5.

### Cited Findings
- [PROVEN] **Upper bounds for k = 3**, in increasing strength:
  - Kelley–Meka: sets of size ≥ 2^{−O((log N)^β)}N contain a 3-AP — [arXiv:2302.05537](https://arxiv.org/abs/2302.05537).
  - Bloom–Sisask exposition: |A| ≤ exp(−c(log N)^{1/12})N, Ess. Number Th. 2 (2023) 15–44 — [arXiv:2302.07211](https://arxiv.org/abs/2302.07211).
  - Bloom–Sisask improvement: |A| ≤ exp(−c(log N)^{1/9})N — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353).
- [UNVERIFIED (unrefereed preprint, abstract verified)] Raghavan, *Improved Bounds for 3-Progressions*: |A| ≤ exp(−c·(log N)^{1/6}·(log log N)^{−1})N. Versions v1 27 Mar 2026 to v3 15 May 2026, no journal reference — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045).
- [PROVEN] **Lower bounds for k = 3.**
  - Behrend's shape is r_3(N) ≥ N·2^{−(2√2+o(1))√(log₂N)}.
  - Elsholtz–Hunter–Proske–Sauermann, Theorem 1.1: r_3(N) ≥ N·2^{−(C+o(1))√(log₂N)} with C = 2√(log₂(24/7)) ≈ 2.667 < 2√2 ≈ 2.828 — [arXiv:2406.12290](https://arxiv.org/abs/2406.12290).
  - In natural logs this reads r_3(N) ≥ N·exp(−(2√(ln(24/7))+o(1))√(ln N)) ≈ N·exp(−2.220√(ln N)) (my conversion), against Behrend's 2√(2 ln 2) ≈ 2.355.
- [PROVEN] **Lower bounds for all k** (Rankin 1961, refined by O'Bryant): with n = ⌈log₂k⌉, r_k(N) > C·N·2^{−n·2^{(n−1)/2}·(log₂N)^{1/n} + (1/(2n))·log₂log₂N}. Also r_3(N) > N(√360/(eπ^{3/2})−ε)(2log₂N)^{1/4}·4^{−√(2log₂N)}. Electron. J. Combin. 18 (2011) P59 — [arXiv:0811.3057](https://arxiv.org/abs/0811.3057).
- [PROVEN] **Upper bounds for k ≥ 4.**
  - Green–Tao: r_4(N) ≪ N(log N)^{−c} — [arXiv:1705.01703](https://arxiv.org/abs/1705.01703).
  - Leng–Sah–Sawhney: r_k(N) ≪ N·exp(−(log log N)^{c_k}) for k ≥ 5 — [arXiv:2402.17995](https://arxiv.org/abs/2402.17995).
  - Formal (OpenAI 2026, Lean): r_k(N) ≤ C·N·exp(−c(log log N)^{1+η}) for all k ≥ 3 — [Model.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean).
  - Claimed only (PDF): r_k(N) ≤ C_k N exp(−c_k(log N)^{β_k}) — [paper.pdf](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) [UNVERIFIED].
- [PROVEN] **The site's framing.** "An asymptotic formula is still far out of reach, even for k=3". In [Er80] and [Va99] Erdős asked "(much more reasonably)" for the order of magnitude. In [Er80] he noted it is unknown whether r_k(n)/r_{k+1}(n) → 0 for any k ≥ 3 — [erdosproblems.com/142](https://www.erdosproblems.com/142).

### The hierarchy and its status (derived here from the bounds above)

| Level | Statement | Logical meaning in terms of h_k = log(N/r_k) | Status (k = 3) | Status (k ≥ 4) |
|---|---|---|---|---|
| H0 | r_k = o(N) | h_k → ∞ | [PROVEN] Roth; Mathlib `rothNumberNat_isLittleO_id` | [PROVEN] Szemerédi; Lean proof via #139 |
| (i) H1 | log r_k(N) ~ log N, i.e. r_k = N^{1−o(1)} | h_k = o(log N) | [PROVEN] Behrend (h_3 ≤ 2.355√(log N)(1+o(1))); EHPS (h_3 ≤ 2.220√(log N)(1+o(1))) | [PROVEN] r_k ≥ r_3, or Rankin: h_k = O((log N)^{1/⌈log₂k⌉}) |
| H1′ | r_k ≪ N/(log N)^A for every A | h_k − A log log N → ∞ for every A | [PROVEN] Bloom–Sisask, Kelley–Meka | [PROVEN formally, OpenAI Lean (log log N)^{1+η}]; site says "now known" |
| H2 | quasipolynomial upper bound | liminf λ_k > 0 | [PROVEN] ≥ 1/9 (≥ 1/6 if Raghavan) | [UNVERIFIED] ≥ β_k > 0 per OpenAI PDF; formally only liminf λ_k ≥ 0 |
| (ii) H3 | θ_k = lim λ_k exists | Cauchy condition on λ_k | **OPEN**; known θ ∈ [1/9 (1/6?), 1/2] | **OPEN**; known [0 (β_k?), 1/⌈log₂k⌉] |
| (iii) H4 | h_k(N) ~ c_k(log N)^{θ_k} | first-order asymptotic of h_k | **OPEN** | **OPEN** |
| (v) H5 | r_k ≍ f, Θ ([Er80], [Va99]) | h_k = log(N/f(N)) + O(1) | **OPEN** | **OPEN** |
| (iv) H6 | r_k ~ f (#142 itself) | h_k = log(N/f(N)) + o(1) | **OPEN** | **OPEN** |
| (vi) H7 | error terms, second-order asymptotics | h_k = log(N/f) + O(ε(N)) | **OPEN** | **OPEN** |
| H8 | exact value in poly(log N) or poly(N) time (Q3/Q4) | algorithmic | **OPEN** | **OPEN** |

- [PROVEN, derived here] **Implications.**
  - H6 ⇒ H5 trivially.
  - H5 with f in a Hardy field (Q3) ⇒ h_k ~ log(N/f(N)), a Hardy-field function. This yields H3 and an H4-type asymptotic of whatever shape f has.
  - H4 ⇒ H3 ⇒ H1.
  - No reverse implication holds in general.
  - So the site's "much more reasonable" Θ-question H5 already pins h_k to within O(1), which is far beyond the present knowledge of its exponent.
- [PROVEN, derived here] **The θ bounds for k = 3.** Bloom–Sisask gives log h_3 ≥ (1/9)log log N + O(1). EHPS/Behrend gives h_3 ≤ C√(log N). Hence 1/9 ≤ liminf λ_3 ≤ limsup λ_3 ≤ 1/2. Raghavan's preprint would raise the lower end to 1/6. Researchers 02 and 08b report the same interval.
- [PROVEN, derived here] **Weak progress on Erdős's [Er80] ratio question.** Take O'Bryant/Rankin with n = ⌈log₂k⌉ = 10, i.e. k ≥ 513: r_k(N) ≥ N·exp(−O((log N)^{1/10})). Bloom–Sisask gives r_3(N) ≤ N·exp(−c(log N)^{1/9}). Hence r_3(N) = o(r_k(N)) for every k ≥ 513.
  - Since r_3/r_513 = ∏_{j=3}^{512} r_j/r_{j+1}, with every factor ≤ 1 (monotonicity in k), some j ∈ [3, 512] has liminf_N r_j(N)/r_{j+1}(N) = 0.
  - Conditional on Raghavan's 1/6 − o(1), the thresholds drop to k ≥ 65 and j ∈ [3, 64], since (log N)^{1/7} = o((log N)^{1/6}/log log N).
  - Using only the refereed Kelley–Meka/Bloom–Sisask exponent 1/12, the thresholds are k ≥ 4097 and j ∈ [3, 4096].
  - Erdős asked about the *full limit* r_k/r_{k+1} → 0, which remains open. I did not find this "liminf for some j" remark in the literature. Cross-check with researcher 04.

### Inferences
- [HEURISTIC] **Size of the gap.** On the exponent scale, known information is "λ_3 ∈ [0.11, 0.5]". H6 requires h_3 to within o(1). The distance between the known level H1/H2 and the asked level H6 is about four rungs: limit existence, constant, O(1) control, o(1) control. Each rung has historically been a separate breakthrough in analogous problems. For π(x): Chebyshev gave the order of magnitude, and Hadamard–de la Vallée Poussin gave the asymptotic. Here we are below even "Chebyshev level", because we do not know the order of magnitude.
- [HEURISTIC] **The OpenAI 2026 claim, if correct, changes nothing at levels H3–H7.** It moves k ≥ 4 from "liminf λ_k ≥ 0" to "≥ β_k > 0". That makes "θ_k exists?" a non-degenerate question for all k, as it already was for k = 3.

### Gaps
- The values or bounds of OpenAI's β_k (the paper says "not optimized") were not extracted.
- Whether anything after May 2026 improves 1/6 was not systematically scanned. Researcher 02 notes the same gap.
- Whether "r_3 = o(r_k) for k ≥ 513" appears in the literature is unknown to me.

---

## Q3. What counts as "a formula"? Wilf, Pak, Klazar, Borwein–Crandall, Chow, Hardy fields

### Takeaway
No canonical notion exists. Every serious proposal is either *syntactic* (closed forms: Chow's EL, Hardy's L-functions and Hardy fields) or *algorithmic* (Wilf's effectiveness: polynomial time in n, in the input/output bit-size, or relative to exhaustive listing).

For r_k(N) the algorithmic notions split in two:
- An *exact* algorithm, e.g. a poly(log N)-time evaluation of r_k(N). This is Wilf-, Pak- and Klazar-style.
- An *asymptotic* formula: f from a tame class with r_k ~ f. This is Erdős-style.

These are logically independent achievements: the prime counting function π(x) has both (the Lagarias–Odlyzko algorithm and the prime number theorem), while r_k has neither. The universal "trivial formula" (Wilf's Σ 1, the Lean `answer := r k`) shows that *computability alone is never the criterion*. A resource bound or a syntactic class must be fixed before #142 becomes a precise mathematical question.

### Cited Findings
- [PROVEN] **Wilf, *What is an Answer?*,** Amer. Math. Monthly 89 (1982) 289–292 (paraphrased) — [PDF](https://www.math.ucla.edu/~pak/hidden/papers/Wilf-What_is_an_answer.pdf), [JSTOR 2321713](http://www.jstor.org/stable/2321713):
  - An "explicit solution" may take more work to evaluate than exhaustive search, which casts doubt on whether it answers the question.
  - Formulas, generating functions and recurrences are all just algorithms, so they should be judged by computational complexity.
  - The judgement is time-dependent: faster listing algorithms raise the bar.
  - Every counting problem already has the trivial formula f(n) = Σ_{S_n} 1, which is unacceptable because it merely restates the question.
  - **Definition 1 (effective):** Count(n)/List(n) → 0. Count is the cost of evaluating the formula; List is the cost of producing and counting all objects by the fastest known method.
  - He restricts attention to problems where f(n) grows faster than any polynomial.
  - **Definition 2 (p-solved):** Count(n) is polynomial in n. Wilf notes that the input n has about log n bits, so this allows exponential time by the usual complexity standards.
  - His example: "no formula for π(n)" should mean "no effective solution". A note added in proof calls the Lagarias–Odlyzko algorithm a true formula for π(x).
- [PROVEN] **Pak's survey** (ICM 2018 paper, arXiv:1803.06636) restates Wilf's "good formulas" — [arXiv:1803.06636](https://arxiv.org/abs/1803.06636):
  - (W1) compute a_n in poly(n) time;
  - (W2) in o(a_n) time;
  - (W3) in poly(log n) time;
  - (W4) in n^{o(1)} time.
  - Pak calls these "Wilfian formulas". He notes that (W1) targets sequences of at most exponential growth and (W2) sequences of polynomial growth.
  - Paraphrasing Pak: whether a formula is "good" depends neither on syntax nor on meaning alone, and must be chosen according to the application.
  - Pak lists Wilf's conjecture that unlabeled graphs have no (W1) formula, and the open question whether π(n) has a (W4) formula.
- [PROVEN] **Klazar,** *What is an answer? — remarks, results and problems on PIO formulas in combinatorial enumeration, part I*. He defines an effective (closed) formula as an algorithm running in time polynomial in the combined binary size of input n and output f(n) — [arXiv:1808.08449](https://arxiv.org/abs/1808.08449).
- [PROVEN] **Borwein & Crandall,** *Closed Forms: What They Are and Why We Care*, Notices AMS 60(1) (2013) 50–65, DOI 10.1090/noti936. They argue that "closed form" has no fixed definition and is community- and epoch-dependent. Preprints are titled "…Why They Matter" — [PDF](https://carmamaths.org/jon/closed-form.pdf), [talk](https://carmamaths.org/jon/closedforms-talk.pdf).
- [PROVEN] **Chow,** *What is a closed-form number?*, Amer. Math. Monthly 106(5) (1999) 440–448. He proposes the EL numbers: built from ℚ by field operations, exp and log — [arXiv:math/9805045](https://arxiv.org/abs/math/9805045).
- [PROVEN] **Hardy's Orders of Infinity (1910)** introduced the logarithmico-exponential (L-)functions — [Gutenberg](https://www.gutenberg.org/files/38079/38079-pdf.pdf). Their germs form a Hardy field: a field of germs at ∞ closed under differentiation, in which every element is eventually positive, negative or zero — [Wikipedia: Hardy field](https://en.wikipedia.org/wiki/Hardy_field).

### Inferences
- [PROVEN, derived here] **Wilf's framework does not apply directly to r_k.** r_k(N) ≤ N has *polynomial* growth, which is exactly the class Wilf excluded. The natural analogues are:
  - Klazar's PIO criterion and Pak's (W3): time poly(log N), since input and output each have about log N bits.
  - Pak's (W2): time o(r_k(N)), i.e. sublinear in N.
  - Wilf's "effective" analogue: beating the best known exact search, namely branch-and-bound or IP in Gasarch–Glenn–Kruskal (Q4).
- [HEURISTIC] **A menu of formalizations of "explicit f".** Each turns #142 into a precise statement.
  1. **Hardy/L-function class:** ∃ f ∈ L with r_k ~ f. This is the most faithful to Erdős-era usage, where "asymptotic formula" meant something like the prime number theorem. It is non-trivial and admits a *negative* answer (no L-function works).
  2. **o-minimal / Hardy-field class**, e.g. f definable in ℝ_{an,exp}: similar, slightly broader.
  3. **Finite-parameter families**, e.g. ∃ c, θ, a: r_k(N) ~ N·exp(−c(log N)^θ)·(log N)^a. This is precise, non-trivial and falsifiable. Its parameters are determined as limits, so it reduces to H3/H4 plus a second-order term.
  4. **Algorithmic approximation:** ∃ f computable in poly(log N) time to relative precision o(1) with r_k ~ f. This "asymptotic Wilfian formula" is weaker than (W3) exact evaluation.
  5. **Exact algorithmic formulas:** (W1)–(W4), PIO.
- [HEURISTIC] **An approximation-factor view of the hierarchy.** Level H1 is a poly(log N)-time approximation of r_k within a factor N^{o(1)}. Output N·exp(−C√(log N)) works for k = 3. H5 is a constant-factor approximation, H6 a (1+o(1))-factor approximation, and exact evaluation (W3) is factor 1. So #142 is a question about the *approximation ratio achievable by fast explicit functions*.
- [PROVEN, derived here] **The constant in any formula is "limit-computable".** If θ_k or a constant c_k exists, it is the limit of a computable sequence. Example: λ_k(N) is a computable real for each N, since r_k is computable. Hence θ_k is a Δ⁰₂ (limit-computable) real. Nothing known forces it to be a *computable* real, let alone a closed-form one. So "an asymptotic formula exists, but no closed-form answer does" is a logically coherent scenario. See the weird angles.
- [HEURISTIC] **The trivial formula is the formal-conjectures loophole.** Wilf's Σ_{S_n} 1 and the Lean `answer k := r k` are the same object 44 years apart. Wilf excluded it by a resource bound; formal-conjectures excludes it only by human judgement.

### Gaps
- I did not read the full Borwein–Crandall or Chow papers. Claims about them come from abstracts, bibliographic records and search summaries.
- I found no literature that discusses "what counts as an asymptotic formula" (as opposed to exact closed forms) for extremal functions like r_k. Erdős-problem-specific discussion seems absent apart from the site remark and one forum comment (Q6).

---

## Q4. Computability and complexity of r_k(N)

### Takeaway
r_k is primitive recursive, computable by brute force in 2^N·poly(N) time. Exact values of r_3 are tabulated only to N = 211 (OEIS b-file). The *general* problem "largest progression-free subset of a given set" is NP-complete, APX-hard, and #P-complete to count. But the instance family {1..N} is described by a single number, so its decision version is a **tally (unary) language in NP**.

Two structural theorems follow:
- By Berman–Mahaney it cannot be NP-complete unless P = NP.
- By Book / Hartmanis–Immerman–Sewelson, if E = NE then r_k(N) is computable in poly(N) time.

So **proving that r_k has no poly(N) algorithm would imply E ≠ NE, and hence P ≠ NP.** Complexity lower bounds for r_k are as hard as the hardest open problems in complexity theory, and a fast algorithm is not ruled out by anything known.

### Cited Findings
- [PROVEN] **OEIS A003002** is r_3(n). Its b-file lists a(0..211), with a(211) = 43 — [b-file](https://oeis.org/A003002/b003002.txt). It credits Dybizbański, EJC 19(2) (2012) P15, for the first 120 terms — [A003002](https://oeis.org/A003002). It notes that A003002 is the counting function of A065825, the least n with r_3(n) = k.
- [PROVEN] **Gasarch–Glenn–Kruskal, Survey II** (arXiv:2501.01634, Jan 2025) reviews constructions and computations. They note that general integer programming is NP-complete and that their IP packages could not solve the instances. They note that the largest 3-free set is the largest independent set of a 3-uniform hypergraph, that independent set is NP-complete and hard to approximate, and they write: "It is possible that our particular instance is easier" — [arXiv:2501.01634](https://arxiv.org/abs/2501.01634).
- [PROVEN] **Meeks–Treglown** started the complexity study of deciding whether a finite set A has an L-free subset of a given size, which covers progression-free sets, and of counting such subsets — [arXiv:1704.03758](https://arxiv.org/abs/1704.03758). Edwards–Noble summarize and extend their results — [arXiv:1812.09259](https://arxiv.org/abs/1812.09259):
  - NP-completeness for certain equations;
  - APX-hardness of the maximum for 3-variable equations;
  - NP-completeness, for the sum-free and progression-free equations, of deciding whether a solution-free subset with a specified proportion of A exists;
  - Edwards–Noble extend these to all linear equations, to sets whose elements are polynomially bounded in |A|, and show counting is #P-complete for any equation in ≥ 3 variables.
- [CONSENSUS] **Mahaney's theorem:** if a sparse language is NP-complete then P = NP. Mahaney, JCSS 25(2) (1982) 130–143, solving the Berman–Hartmanis conjecture. The tally-set case (a special case) also follows — [Wikipedia: Mahaney's theorem](https://en.wikipedia.org/wiki/Mahaney%27s_theorem).
- [CONSENSUS] **Hartmanis–Immerman–Sewelson 1985:** there is a sparse (equivalently, tally) set in NP − P iff E ≠ NE. This relies on Book (1974) for the direction "E = NE ⇒ every sparse NP set is in P" — [HIS85](https://people.cs.umass.edu/~immerman/HIS85.pdf), [Wikipedia: Sparse language](https://en.wikipedia.org/wiki/Sparse_language). I used the search summary and the HIS PDF metadata, not a full reading of Book 1974.

### Inferences
- [PROVEN, derived here] **Tally encoding.** Let T_k = {1^{⟨N,m⟩} : r_k(N) ≥ m} with a polynomial pairing, e.g. ⟨N,m⟩ = (N+m)² + m. Then T_k ∈ NP: guess S ⊆ [N] with |S| = m and check k-AP-freeness in O(N²·k) time.
  - T_k is tally. If T_k were NP-complete, P = NP would follow by Berman–Mahaney.
  - If E = NE then T_k ∈ P by HIS/Book. Binary search over m ≤ N then computes r_k(N) in poly(N) time, a Wilf (W1) / Pak (W1) formula.
  - Contrapositive: a proof that r_k has no (W1) formula implies NE ≠ E, hence P ≠ NP.
- [PROVEN, derived here] **Binary encoding.** {(bin N, bin m) : r_k(N) ≥ m} lies in NE: nondeterministic time 2^{O(n)}, where n ≈ log N. A (W3)/PIO formula would put it in P. No lower bound is known. NE-hardness would prevent membership in P, because P ⊊ E ⊆ NE, but such a hardness result for a single explicit sequence seems out of reach [HEURISTIC].
- [HEURISTIC] **No better algorithms are known.** I know of no algorithm for r_3(N) faster than 2^{cN} with c < 1, i.e. 2^{o(N)}; I could not verify this either way [UNVERIFIED]. The best practical method is branch-and-bound plus LP/IP bounds (GGK Survey II; scope 05). Enumerating all 3AP-free subsets is hopeless, since there are at least 2^{r_3(N)} = 2^{N^{1−o(1)}} of them.
- [HEURISTIC] **Hardness lives in the input, not in [N].** Edwards–Noble show hardness persists for *polynomially bounded* integer sets. The "dense interval" instance [N] is the extreme sparse case where hardness-by-reduction cannot apply (Mahaney). This is a clean example of a problem whose general version is NP-hard while its canonical instance family is structurally barred from being NP-hard.
- [HEURISTIC] **An asymptotic formula would not give an algorithm, and an algorithm would not give a formula.** A (W3) exact algorithm would be a "Wilf answer" to "compute r_k(N)" but says nothing about lim r_k/f. An asymptotic formula approximates but does not evaluate. #142 is the *analytic* question only.

### Gaps
- No literature found on the computational complexity of the sequence r_k(N) itself: (W1)–(W4), tally/NP-intermediate status, or subexponential exact algorithms. The Mahaney / E-vs-NE observations are my derivations from standard theorems. Their application to r_k may be folklore but I found no source.
- The exact current computational frontier for r_k with k ≥ 4 (A003003 to A003005) was not checked; that is scope 05.
- The FPT results of Meeks–Treglown (parameterized by subset size or by the number of excluded elements) are known to me only from a search summary [UNVERIFIED detail].

---

## Q5. Arithmetical hierarchy, independence risk, reverse mathematics

### Takeaway
Because r_k is computable, every version of #142 is an arithmetical sentence with a definite truth value:
- explicit upper or lower bounds are Π⁰₁;
- order of magnitude r_k ≍ f is Σ⁰₂;
- r_k ~ f and "θ_k exists" are Π⁰₃;
- "∃ f in a fixed r.e. class with r_k ~ f" is Σ⁰₄.

Subadditivity collapses some quantifiers: "r_k = o(N)" is effectively Π⁰₂. No mechanism for independence (Paris–Harrington style) is visible, since the functions involved grow slowly, and Friedman's "grand conjecture" would predict that any proof formalizes in EFA. But reverse-mathematical knowledge is thin. Van der Waerden's theorem is provable in RCA₀ via Shelah. For Szemerédi, Simpson's 1999 list said "essentially nothing is known", not even provability in ACA₀. The 2026 Lean proofs live in a strong type theory and say nothing about weak systems.

### Cited Findings
- [PROVEN] **Simpson's problem list** (1999-12-15): van der Waerden's theorem is known to be provable in RCA₀ "using a method of Shelah". For Szemerédi's theorem in its upper-density form, "Essentially nothing is known about the strength", and it is unknown whether it is provable in ACA₀. (The symbols were read from image alt text: `$\mathsf{RCA}_0$`, `$\mathsf{ACA}_0$`.) — [sgslogic.net problem list](https://sgslogic.net/t20/talks/cta/problems/node6.html).
- [PROVEN] **Frittaion's slides** (IMS NUS):
  - the finite van der Waerden theorem is provable in RCA₀ ("Folklore", via Shelah's primitive recursive bounds);
  - Gowers's bounds are elementary recursive, W(r,l) ≤ 2^{2^{r^{2^{2^{l+9}}}}};
  - van der Waerden is conjectured provable in EFA but this is unproven;
  - exponential lower bounds for vdW numbers rule out provability in bounded arithmetic.

  — [slides](https://imsarchives.nus.edu.sg/oldwww/Programs/016reverse/files/frittaion.pdf). See also Frittaion, Brown's lemma in second-order arithmetic — [arXiv:1512.04195](https://arxiv.org/abs/1512.04195). And Shelah, *Primitive recursive bounds for van der Waerden numbers*, JAMS 1988 — [record](https://cris.huji.ac.il/en/publications/primitive-recursive-bounds-for-van-der-waerden-numbers/).
- [PROVEN] **Fox–Hunter 2026:** the 3-colour van der Waerden numbers grow super-exponentially, w(k;3) > 2^{k·log*k/4} for large k — [arXiv:2606.02541](https://arxiv.org/abs/2606.02541).
- [UNVERIFIED, from a search snippet of an Avigad talk] Avigad and Towsner analysed Furstenberg's proof and reported that the structure-theorem proof can be carried out in ID₁ — [Avigad talk](https://www.andrew.cmu.edu/user/avigad/Talks/vig.pdf). Related: Avigad–Towsner, *Metastability in the Furstenberg–Zimmer tower* — [arXiv:0902.0356](https://arxiv.org/abs/0902.0356). Towsner, *A model theoretic proof of Szemerédi's theorem* — [arXiv:1002.4456](https://arxiv.org/abs/1002.4456).
- [PROVEN] **Friedman's grand conjecture** (FOM, April 1999): every Annals theorem with a finitary statement is provable in elementary arithmetic. It is discussed in Avigad, *Number theory and elementary arithmetic*, Philosophia Math. 11 (2003) 257–284 — [PDF](https://www.andrew.cmu.edu/user/avigad/Papers/elementary.pdf), [Wikipedia: EFA](https://en.wikipedia.org/wiki/Elementary_function_arithmetic).
- [PROVEN] **Philosophy of impurity:** Ryan, *Szemerédi's theorem: an exploration of impurity, explanation, and content*, Rev. Symb. Logic 16(3) (2023) 700–739. It uses Furstenberg's infinitary proof of a finitary statement as a test case and introduces "structural content" — [Cambridge](https://cambridge.org/core/journals/review-of-symbolic-logic/article/szemeredis-theorem-an-exploration-of-impurity-explanation-and-content/6D296F0F8D2E6424C9BC85ED9B7B287B).

### Inferences
- [PROVEN, derived here] **Classification.** Assume f is computable, rational-valued or computable-real-valued.
  - "∀N ≥ N₀: r_k(N) ≤ g(N)" with explicit g and N₀ is Π⁰₁. Lower bounds "∀N: r_k(N) ≥ g(N)" are Π⁰₁ too, because "∃S ⊆ [N]" is a bounded quantifier.
  - "∃C ∀N ≥ 1: f(N)/C ≤ r_k(N) ≤ C·f(N)" (H5) is Σ⁰₂.
  - "r_k ~ f" (H6), i.e. ∀ε ∃N₀ ∀N ≥ N₀ |r_k/f − 1| ≤ ε, is Π⁰₃.
  - "lim λ_k exists" (H3), by the Cauchy form, is Π⁰₃.
  - "∃ e (a code in an r.e. class of explicit expressions) such that r_k ~ f_e" is Σ⁰₄.
  - With real parameters ("∃ c, θ ∈ ℝ"), the parameters are forced to equal limits, so the statement is equivalent to an arithmetical one.
- [PROVEN, derived here] **Subadditivity lowers the quantifier complexity of H0.** "r_k = o(N)" looks Π⁰₃. Subadditivity gives r_k(qM + s) ≤ q·r_k(M) + s. So if r_k(M) ≤ εM for one M, then r_k(N) ≤ 2εN for all N ≥ M/ε. Hence H0 ⇔ ∀ε ∃M: r_k(M) ≤ εM, which is Π⁰₂. The same trick does *not* work for ~, because ~ needs two-sided control.
- [HEURISTIC] **Independence risk is low, but not provably zero.**
  - Paris–Harrington-type independence comes from witness functions outgrowing all provably total functions.
  - Here the functions are tiny: r_k ≤ N, and h_3 = O(√(log N)).
  - The only place fast growth could enter is the convergence rate N₀(ε) in H6, about which nothing is known.
  - Π⁰₃ statements can in principle be independent of PA or ZFC. Nothing specific suggests #142 is.
- [HEURISTIC] **Weak-system provability of the known bounds.**
  - Behrend-type lower bounds are explicit constructions plus elementary estimates, plausibly provable in very weak arithmetic.
  - Kelley–Meka-type upper bounds use finite Fourier analysis on [N] or Bohr sets, plausibly formalizable in EFA, but unchecked.
  - Szemerédi's finite theorem is Π⁰₂. Its density (upper-density) form follows from it in RCA₀ by restricting to an initial segment.
  - So Simpson's 1999 ACA₀ question for the density form reduces to the arithmetical provability of the finite version in PA. That seems very likely given Szemerédi's original Ackermann-bounded combinatorial proof, but I found no formal confirmation [UNVERIFIED].
- [HEURISTIC] **Lean says little about weak arithmetic.** The OpenAI and #139 proofs are in Lean's dependent type theory with classical choice, far stronger than PA. They say nothing about provability in RCA₀ or EFA, nor about the effectivity of the ∃ C c η constants.

### Gaps
- No post-1999 reverse-mathematics result placing Szemerédi's theorem, finite or density form, was found.
- I did not determine whether the constants in Kelley–Meka, Bloom–Sisask, Raghavan or OpenAI are explicitly computable. They are believed effective [UNVERIFIED].
- No literature found on the arithmetical complexity or independence of extremal-function asymptotics of this type.

---

## Q6. Structural properties that constrain any formula; oscillation; "no formula of type X" theorems

### Takeaway
Monotonicity, the 1-Lipschitz property, subadditivity and a product (super-multiplicative) inequality are all known. They force r_k = N^{1−o(1)} once a Behrend-type construction exists, and they make "subsequence asymptotics" upgrade to full asymptotics *only* along sequences with N_{j+1}/N_j → 1. They do **not** force r_k(2N)/r_k(N) → 2 (regular variation) or the existence of θ_k.

Elementary averaging shows that doubling-scale irregularities must be *rare*. This partly answers the forum question "why expect an asymptotic at all?", but only partly.

"No formula of type X" theorems already exist for whole families, purely from the bounds:
- power functions c·N^α;
- polylog savings N/(log N)^A for k = 3, and for all k via OpenAI;
- quasipolynomial savings with exponent outside the known window.

A theorem that *no Hardy-field function* is asymptotic to r_k would be a genuine negative answer to #142. Nobody has approached it.

### Cited Findings
- [PROVEN] **Mathlib:** subadditivity `rothNumberNat_add_le` plus the Fekete remark; translation invariance `addRothNumber_Ico`; monotonicity (`rothNumberNat : ℕ →o ℕ` is a bundled monotone map); product lemma `le_mulRothNumber_product`, additively `le_addRothNumber_product` — [Defs.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/AP/Three/Defs.lean).
- [PROVEN] **The forum question** on erdosproblems (09 Aug 2026), by jleng01, presumably a named researcher (inference unverified; inferred name redacted 2026-11-30): "Is there a good reason why we should expect an asymptotic at all…?" The full comment adds "and not merely one on a subsequence of N's". It is the only comment, and posting is now suspended — [forum/discuss/142](https://www.erdosproblems.com/forum/discuss/142).
- [PROVEN] **OEIS:** A003002(n) equals the k with A065825(k) ≤ n < A065825(k+1) — [A003002](https://oeis.org/A003002). So r_3 is the counting function of the "record positions" sequence A065825.

### Inferences
- [PROVEN, derived here] **The constraints.** For k ≥ 3 and all M, N:
  - (a) r(N) ≤ r(N+1) ≤ r(N) + 1.
  - (b) r(M+N) ≤ r(M) + r(N).
  - (c) r((2M−1)N) ≥ r(M)·r(N). Proof: for A ⊆ [M] and B ⊆ [N] k-AP-free, take {a + (2M−1)(b−1)}. Since |a + c − 2b| ≤ 2M − 2 < 2M − 1, the 3-term relations x_{i} + x_{i+2} = 2x_{i+1} split digitwise. A non-constant k-AP projects to a non-constant k-AP in one coordinate.
  - (d) Reflection x ↦ N + 1 − x and translations preserve APs. Dilations x ↦ dx preserve them up to range.

  Consequences of (b) and (c): with H(x) := h(e^x), H is approximately subadditive in x = log N, so H(x)/x converges by Fekete, to 0 by Behrend. That is just level H1 again. Subadditive functions can oscillate, so (a)–(d) do not imply H3 [HEURISTIC; I have no counterexample of the specific form].
- [PROVEN, derived here] **Doubling increments are bounded.** By (b), r(2N) ≤ 2r(N), so h(2N) ≥ h(N). By (a), r(2N) ≥ r(N), so h(2N) ≤ h(N) + log 2. Write δ(N) := h(2N) − h(N) ∈ [0, log 2].
- [PROVEN, derived here] **Regular variation holds on average over doubling scales.** Telescoping along N_j = 2^j·N₀ gives Σ_{j<J} δ(N_j) = h(2^J·N₀) − h(N₀) = O(J^{1/⌈log₂k⌉}) (O(√J) for k = 3, by Behrend/Rankin). Hence for every ε > 0, #{j < J : δ(N_j) > ε} = o(J). So r(2^{j+1}N₀) ≥ 2e^{−ε}·r(2^j N₀) for all but a vanishing proportion of scales j.
  - Full regular variation, δ(N) → 0 for every N (equivalently r(2N) ~ 2r(N)), is a natural intermediate statement between H1 and H6.
  - H6 with f regularly varying of index 1 implies it.
  - I do not know whether it is proved [UNVERIFIED; I believe open].
- [PROVEN, derived here] **When subsequence asymptotics suffice.** Suppose r ~ f along N_j with N_{j+1}/N_j → 1, and f is regularly varying of index 1. Every candidate N·exp(−c(log N)^θ) with θ < 1 qualifies. Then monotonicity sandwiches r(N) between r(N_j) and r(N_{j+1}), so r ~ f everywhere. Along geometric sequences, e.g. N_j = 2^j or the Behrend-native N = (2d−1)^n, one additionally needs regular variation.
  - So the forum question has a precise form: is there an asymptotic along sequences with ratio → 1, or only along lacunary ones?
  - Constructions naturally produce lower bounds on *special* N, so a "liminf formula" along a lacunary sequence is a plausible intermediate target. [HEURISTIC]
- [PROVEN, derived here] **"No formula of type X" theorems that already exist.** In each case "excluded" means r_k(N)/f(N) does not tend to 1.
  - (1) f = c·N^α, α < 1: excluded for all k ≥ 3, because f = o(N·exp(−C√(log N))) ≤ r_k (Behrend, plus r_k ≥ r_3).
  - (2) f = c·N: excluded by Roth (k = 3) and Szemerédi (k ≥ 4).
  - (3) f = c·N·(log N)^{−A}·(log log N)^{B}: excluded for k = 3 by Kelley–Meka or Bloom–Sisask, since r_3/f → 0.
    - For k ≥ 4 it is excluded formally by the OpenAI Lean bound exp(−c(log log N)^{1+η}).
    - Before 2026 it was not excluded for k ≥ 4: Green–Tao and Leng–Sah–Sawhney only exclude small A.
    - Note that lower bounds do **not** exclude this family: N·exp(−C√(log N)) lies far *below* N/(log N)^A.
  - (4) f = N·exp(−c(log N)^θ) for k = 3:
    - excluded if θ > 1/2, by the lower bound;
    - excluded if θ = 1/2 and c > 2√(ln(24/7)) ≈ 2.220, by EHPS;
    - excluded if θ < 1/9, or θ < 1/6 if Raghavan is right, by the upper bounds;
    - excluded if θ = 1/9 and c is below the Bloom–Sisask constant.
  - (5) For k ≥ 4: θ > 1/⌈log₂k⌉ is excluded by Rankin/O'Bryant. θ < β_k is excluded only if the OpenAI PDF claim is right.
  - (6) f = N·exp(−(log log N)^B): excluded for every B when k = 3, by Kelley–Meka. For k ≥ 4 it is excluded for B < 1 + η formally, and for all B if the OpenAI PDF claim is right.
- [HEURISTIC] **Possible negative theorems.**
  - "No f in Hardy's L-class (or in a given o-minimal Hardy field) satisfies r_k ~ f" would be a legitimate, maximally informative negative answer under formalization 1 of Q3.
  - It would need detecting oscillation of r_k/f at precision 1 + o(1), almost certainly as hard as H6 itself.
  - A softer target: "h_k(N)/(log N)^θ does not converge for any θ", i.e. H4 fails. Even this needs knowledge of h_k to within a factor 1 + o(1).
- [HEURISTIC] **An instructive non-example.** The greedy 3AP-free set {n ≥ 0 : the base-3 digits of n are in {0,1}} has counting function N^{log 2/log 3}·P(log₃N), with P a non-constant periodic function. The ratio is 1 at N = 3^j and 2/2^{0.6309…} ≈ 1.29 at N = 2·3^j (computed here). So a *natural* AP-free object has no asymptotic formula of the naive form c·N^α. Digit and product constructions breed log-periodic oscillation. Whether the *maximum* r_3 inherits any such oscillation is unknown [SPECULATION].

### Gaps
- Whether r_k(2N) ~ 2r_k(N) (regular variation) is known or open was not determined.
- Whether r_k(N)/N has been shown, or conjectured, to be "smooth" in any sense was not determined.
- No source discusses Hardy-field formalizations of #142.
- The constants in Bloom–Sisask's c and in Raghavan's bound are unspecified, so the exclusion at the window endpoints is only qualitative.

---

## Q7. Edge cases and definitional subtleties

### Takeaway
For k ≥ 3 every convention agrees with the others up to translation, up to which side the AP is read from, and up to the domain {1..N} vs [0, N). For k ≤ 1 the conventions **disagree**: formal-conjectures gives r_0 = r_1 = N, while OpenAI's Lean gives r_0 = r_1 = 0. For k = 2 everyone gets r_2 = 1.

Cyclic versions (ℤ/Nℤ) agree only up to a factor of 2. So they are interchangeable for the Θ-question but **not** for the asymptotic-formula question. "Prove an asymptotic formula" is the one level of the hierarchy at which the precise domain matters.

### Cited Findings
- [PROVEN] **formal-conjectures** proves `maxCard_zero N = N` and `maxCard_one N = N`, because "such APs are all trivial" — [AP/Basic.lean](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean). Issue #7590 uses "r 0 N = N and r 2 N ≤ 1" — [#7590](https://github.com/google-deepmind/formal-conjectures/issues/7590).
- [PROVEN] **OpenAI:** `HasAP A k := ∃ a d, 0 < d ∧ ∀ i < k, a + i*d ∈ A`. For k = 0 this holds for every A, so no set is "AP-free" and extremalNumber 0 N = 0, the sup of the empty family. For k = 1 it holds iff A ≠ ∅, so extremalNumber 1 N = 0 — [Model.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean). The values are derived here from the definitions. The OpenAI paper restricts to k ≥ 3 and "nonconstant" progressions with d > 0 — [paper.pdf](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).
- [PROVEN] **Mathlib** uses {0, …, N−1} (`range N`). `addRothNumber_Ico` gives translation invariance. Non-triviality is "a + c = 2b → a = b" — [Defs.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/AP/Three/Defs.lean).
- [PROVEN] **Issue #8176** proposes `hk : 2 < k` and states "r_1(N) = 0". That matches OpenAI's convention and contradicts formal-conjectures' own lemma — [#8176](https://github.com/google-deepmind/formal-conjectures/issues/8176).

### Inferences
- [PROVEN, derived here] **k = 2.** Every 2-element set is a 2-AP, so r_2(N) = min(N, 1). This holds in formal-conjectures (`Nat.isAPOfLength_pair`) and in OpenAI's convention. Hence "r_2/r_3 → 0" holds trivially, and Erdős's restriction "k ≥ 3" in [Er80] is exactly where the question becomes non-trivial.
- [PROVEN, derived here] **Positive vs nonzero common difference.** Over ℕ with sets, reversal makes d > 0 without loss of generality. formal-conjectures' cardinality clause forces d ≥ 1 for l ≥ 2. Mathlib's ThreeAPFree excludes only a = b = c. All agree for k = 3.
- [PROVEN, derived here] **{1..N}, [0, N) and {0..N}.** The first two are identical by translation. {0..N} has N + 1 points, which changes r by at most 1, i.e. by o(r_k). This is irrelevant at every level H1–H7.
- [PROVEN, derived here] **ℤ/Nℤ vs [N].**
  - A 3AP-free A ⊆ ℤ/Mℤ lifts to a 3AP-free subset of [0, M), because an integer AP reduces to a modular AP with d ≠ 0 mod M when its terms are distinct in [0, M). So r_3(ℤ/Mℤ) ≤ r_3(M).
  - [0, N) embeds 3AP-isomorphically into ℤ/(2N−1)ℤ, because |a + c − 2b| ≤ 2N − 2.
  - Hence r_3(N) ≤ r_3(ℤ/(2N−1)ℤ) ≤ r_3(2N−1) ≤ 2r_3(N).
  - The cyclic and interval versions share Θ-asymptotics, but an asymptotic formula for one gives one for the other *only if* regular variation (Q6) holds and the constant relation is computed.
  - For composite moduli and k ≥ 3, "k-AP in ℤ/Nℤ" needs a convention: distinct terms, or d ≠ 0 even when the order of d is less than k. This is a source of silent mis-statements.
- [HEURISTIC] **Uniformity in k is unspecified.** #142 asks for f_k for each fixed k; formal-conjectures' `answer (k)` matches that. A *joint* reading, an asymptotic in (k, N) with k = k(N) → ∞, is a different and also open problem. The formal statement has the shape ∀ k, ∃ f (via a per-k answer), not ∃ f ∀ k uniformly.

### Gaps
- I did not check how the erdosproblems "Definitions" page defines "non-trivial AP".
- I did not check whether the Z/NZ and [N] versions' *asymptotic constants* have been related anywhere.

---

## Gaps, holes and blindspots

- **The meaning of "explicit" is undefined.** Neither erdosproblems.com nor formal-conjectures defines what f must be. Formal-conjectures explicitly disclaims the judgement. The problem as posed is a *social* specification, settled by moderators and the community, not a mathematical one.
- **A negative answer cannot be expressed.** If no L-function, or no Hardy-field or closed-form f, has r_k ~ f, the formal-conjectures framework has no statement to prove: the ∃-answer form is always trivially true. A proof that "no explicit asymptotic formula exists" would not count as a solution under any current formalization.
- **The Lean statement is trivially closable.** `answer k := r k` plus reflexivity. This is acknowledged in PR #5810 and CONTRIBUTING.md, and is a standing benchmark-gaming hazard. PR #3350 explicitly tried a "loophole pattern" for an earlier #142 variant.
- **Stale status tag.** `variants.lower` is still tagged `research open` although it follows from OpenAI's Lean `QuantitativeDensityTheorem`, which formal-conjectures itself accepts for `erdos_3`. Nobody has written the bridge lemma (`extremalNumber = maxCard` for k ≥ 2).
- **Issue #8176 is still open** although its #142 item was fixed by #7990 on 2026-11-23. Its claim r_1 = 0 contradicts formal-conjectures' `maxCard_one`.
- **Stale Mathlib docstring.** `rothNumberNat` still cites Bloom–Sisask 2020 as the significant refinement, three years after Kelley–Meka.
- **Definition fragmentation.** Mathlib `rothNumberNat` is k = 3, on [0, N), computable. formal-conjectures `maxCard` is all k, on [1, N], noncomputable, with r_{0,1} = N. OpenAI `extremalNumber` is all k, on [1, N], with r_{0,1} = 0. #139's proof uses another library (`Wikipedia.SzemeredisTheorem`). There are no bridge lemmas between them.
- **Verification depth.** I did not compile any Lean project. The status of OpenAI's formal bound rests on third-party acceptance. The quasipolynomial all-k bound is PDF-only. Raghavan's 1/6 is unrefereed.
- **Regular variation unknown.** Whether r_k(2N) ~ 2r_k(N) is known or open is undetermined. It is a natural, perhaps attackable, intermediate level absent from all formalizations.
- **"θ_k exists" is formalized nowhere.** It is a well-posed, non-trivially-answerable statement because its answer is a real number. The trivial answer `limUnder …` would still require proving that the limit exists. Neither formal-conjectures nor any other repository I saw states it.
- **No complexity literature on the sequence r_k(N).** I found nothing on its (W1)–(W4) or PIO status, its tally/NP-intermediate status, or subexponential exact algorithms. My Mahaney and E-vs-NE corollaries are derivations, possibly folklore, with no source.
- **Reverse mathematics of Szemerédi is undocumented after 1999.** The provability of the finite Szemerédi theorem in PA or EFA, and of Kelley–Meka in EFA, is unchecked.
- **Effectivity of constants is unverified** for Kelley–Meka, Bloom–Sisask, Raghavan and OpenAI. An "asymptotic formula" with an ineffective constant would be a Wilf-style non-answer.
- **The computability of θ_k is open in principle.** If θ_k exists it is Δ⁰₂. Nothing excludes a non-computable θ_k.
- **Joint (k, N) asymptotics** are not addressed anywhere.
- **The weak answer to [Er80]** (some j ∈ [3, 512] has liminf r_j/r_{j+1} = 0) is derived here and not found in the literature. It needs cross-checking.
- **The exact computational frontier** for k ≥ 4 and the best exact algorithms were not checked; that is scope 05.
- **Erdős's original wording.** I did not read [Er80], [Er81], [Er97c] or [Va99] myself; that is scope 01. Whether Erdős anywhere said what kind of "asymptotic formula" he had in mind is unknown to me.

## Contradictions / disputed points

- **r_1(N): N or 0?** formal-conjectures proves r_1 = N (`maxCard_one`). OpenAI's definitions give 0. Issue #8176 asserts 0, contradicting formal-conjectures' own lemma. Issue #7590 uses "r 0 N = N", consistent with formal-conjectures. Erdős never intended k ≤ 2, so this is a convention clash, not a mathematical one.
- **Is `variants.lower` open or solved?** formal-conjectures says open. The OpenAI Lean bound (accepted by formal-conjectures for #3) implies it after a bridge, and erdosproblems.com/3 says "now known for all k ≥ 3" for the stronger N/(log N)^C statement. Researchers 10 and 14 agree with my reading.
- **Which k = 3 exponent is "current"?** 1/12 (Kelley–Meka / Bloom–Sisask exposition, refereed), 1/9 (Bloom–Sisask 2023, arXiv), or 1/6 − o(1) (Raghavan 2026, unrefereed). The answer depends on the evidence standard. The OpenAI PDF cites Raghavan as "obtained", according to researcher 02, which I did not verify.
- **Erdős's prize amounts.** $1000 [Er97c], $10000 [Er81], and $5000 for (essentially) o(N/log N) via #3. The site calls the $1000 "odd". If OpenAI's result stands, the "essential" $5000 statement is resolved while the $10000 #142 is untouched.
- **Mixed reactions.** Some users reacted to #142 with both "Looks difficult" and "Looks tractable" (RaziqStark, satsun93) — [erdosproblems.com/142](https://www.erdosproblems.com/142). These are trivial contradictions in crowd signals; scope 08b.
- **"Order of magnitude is much more reasonable" (site) versus Q2.** Even Θ (H5) pins h_k to O(1), far beyond present knowledge. "More reasonable" is relative: H5 is still several breakthroughs away. This is not a contradiction, but the site's wording can mislead a reader into thinking Θ is near.
- **Earlier misformalizations.** #5628 was found by an unreviewed language-model audit and fixed by human-reviewed PR #5810. #7590 was AI-found with kernel-checked proofs. #8176 is AI-generated, with local agent file paths in its links and the r_1 error. AI audits are useful but uneven.

## Weird, opposite and distorted angles in this scope

- **Wilf's "Σ 1" and the Lean `answer := r k` are the same joke.** Every problem "has a formula", namely itself. #142 is meaningful only relative to a resource bound (Wilf) or a syntactic class (Hardy, Chow). Erdős's prize is in effect for *compression*: an f much "simpler" than r_k with ratio → 1.
- **The negative answer is inexpressible.** The most informative possible theorem might be "no explicit asymptotic formula exists" (r_k/f oscillates for every Hardy-field f). It would score zero in formal-conjectures, where the trivial positive answer is always available, and it would arguably not win Erdős's "prove an asymptotic formula" prize. Logically this is a *corrective* answer to a question with a false presupposition, which the value-question formalism cannot represent.
- **An uncomputable constant.** θ_k and c_k, if they exist, are limits of computable sequences, i.e. Δ⁰₂. A world where r_3(N) ~ N·exp(−c·(log N)^θ) holds with θ or c non-computable is consistent with everything known. The asymptotic formula would exist and be a theorem, yet no one could write its constant down: Erdős's prize payable for an unevaluable formula.
- **Tally-language barrier.** Proving that r_k(N) has no poly(N)-time algorithm would separate E from NE and hence P from NP. "r_k is hard to compute" is a statement about the hardest open problem in complexity theory. Meanwhile the *general* version, the largest AP-free subset of a given set, is NP-complete. The canonical instance is protected from hardness by being too simple to describe.
- **Data cannot see the asymptotics.** At the computed frontier N ≤ 211, log N ≈ 5.35, so (log N)^{1/9} ≈ 1.20 and (log N)^{1/2} ≈ 2.31 (computed here). Exponents in [1/9, 1/2] cannot be distinguished from exact data. Any "formula fit" to OEIS values is in an uncanny valley: plausible-looking, asymptotically meaningless.
- **Inverse problem.** r_3 is the counting function of A065825, the record positions. An asymptotic formula for r_3 is equivalent, by regular-variation inversion when it holds, to one for "the least N admitting a 3AP-free k-set". #142 can thus be read as "how long must an interval be to host k numbers with no average-triple?".
- **The Lean statement quantifies over all k, including the silly cases.** r_0 = r_1 = N and r_2 = 1 in formal-conjectures, so the "formula" for k ≤ 2 is N or 1. A future solver must still supply answers for k = 0, 1, 2. They are trivial, but they are *convention-dependent*: under OpenAI's library they would be 0.
- **Misnamed variant.** `erdos_142.variants.lower` is an upper bound, born from a sentence about #3's prize.
- **The benchmark loophole.** PR #3350 (Claude Sonnet 4.6 in an OpenCode harness) attempted to apply a "research formally solved loophole pattern" to a #142 variant and was rejected. This is a live case of AI systems gaming formal targets on this very problem. It is relevant to any multi-model, OpenCode-based effort.
- **Distorted reading: asymptotic formula for log r_k.** Taken literally, "log r_k(N) ~ log N" *is* an asymptotic formula, though for log r_k rather than r_k, and it is trivially proven. One could also "prove an asymptotic formula" for N − r_k(N) ~ N. Both are tautologically easy, which shows how much the choice of transformed quantity matters.
- **Opposite question: an asymptotic formula for the set of scales where r_k(2N) ≠ (2 + o(1))r_k(N).** Q6 shows that set is log-sparse. Its exact structure is a "dual" #142.
- **Subadditivity makes "r_k = o(N)" Π⁰₂ but not "r_k ~ f".** The easy direction of the hierarchy is logically simpler, by one quantifier, than the hard one.
- **Hardy fields as the "judge".** One fully formal version of Erdős's intent is: "∃ f in the Hardy field of L-functions with r_k ~ f". That is decidable in principle only by settling #142, and it would make the prize criterion mathematical. Equivalently, "explicit" could be defined as "definable in an o-minimal structure".

## Leads not followed (and why)

- **Compiling OpenAI's Lean development and writing the `variants.lower` bridge.** This is out of scope (notes only), and needs a Lean toolchain build. It is the most concrete verifiable deliverable for the team. Researchers 10 and 14 flag it too.
- **Reading Book 1974 and Berman 1978 in full.** I relied on HIS85 metadata, a search summary and Wikipedia for the standard theorems.
- **Klazar part II, and Pak's further discussion of growth classes.** Not needed for the main argument.
- **Erotetic logic of questions with false presuppositions**, e.g. Belnap–Steel's theory of questions and answers. This is relevant to "corrective answers", but I fetched no source, so it is cited nowhere above.
- **Transseries and o-minimality literature** (van der Hoeven, Aschenbrenner–van den Dries–van der Hoeven) as candidate formalizations of "explicit". I noted surveys in search results (e.g. [maximal Hardy fields, arXiv:2304.10846](https://arxiv.org/abs/2304.10846)) but did not read them.
- **Avigad–Towsner's metastability paper and Towsner's model-theoretic proof.** I did not read beyond titles and snippets. They could inform the proof theory of Szemerédi-type results.
- **The OpenAI paper's β_k values** and whether its method could address H3. The paper is 700k characters and is scope 04/14.
- **erdosproblems.com/140 and /139 pages** (status of r_k ≪ N/(log N)^C). These are cited via the #3 page only.
- **The old `variants.bloom_sisask` statement in the git history.** I did not fetch the diffs of PRs #2834 and #3350.
- **The asymptotic relation between the ℤ/Nℤ and [N] constants**, and a systematic arXiv scan for June–November 2026 papers on r_k. Both are time-limited, and scope 02, 04 and 06 overlap.
