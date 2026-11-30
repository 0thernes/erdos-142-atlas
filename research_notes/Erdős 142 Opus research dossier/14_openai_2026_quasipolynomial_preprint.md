# 14 · OpenAI's September 2026 preprint "Quasipolynomial Bounds for Arithmetic Progressions" (openai/math family 159): what it claims, what Lean actually verifies, how it was received, and what it means for Erdős #142

> **AI-assisted working document, not peer-reviewed.** Prepared for the user by `claude-opus-5-5` (Claude Opus 5.5, running as a Claude Code workflow research subagent) on 2026-11-29 PT. "I" means that model. Nothing here has been checked by a human specialist.

**Tag conventions.** [PROVEN] = established in refereed literature, or kernel-checked in Lean by independent third-party runs, or a fact I observed directly in a primary artifact (file contents, hashes, commit history). [CONSENSUS] = stated by several independent reputable sources but not proven. [HEURISTIC] = my inference from evidence, well supported but not proven. [SPECULATION] = a guess. [UNVERIFIED] = reported by a source I could not confirm. Labels like *paper proof (unrefereed)* or *kernel-checked* refine [PROVEN]/[UNVERIFIED] where it matters. Findings in the last four sections also carry one of the ten classes from `00_user_playbook_standards.md`: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.

**Source tiers.** Primary = OpenAI's own repository and blog, the Lean sources, erdosproblems.com (the problem owner's site), the teorth/erdosproblems database, google-deepmind/formal-conjectures, arXiv abstracts. Secondary = edited outlets (New Scientist, Retraction Watch, Cambridge feature). Weak = self-published trackers, AI-generated digests and aggregators (erdosproblemaday.com, Plectis Atlas, postcutoff.com, conjecture.ai, YouTube). Weak sources are flagged inline.

**What I did myself (2026-11-29 PT).**
- Read the local leads in `opus-dossier/sources/` read-only: the paper text (intro, §§1–2, §10–11, Appendix I.3 recurrence, bibliography, plus targeted greps) and the six Lean/JSON files.
- Confirmed the local PDF is byte-identical to the GitHub original: SHA-256 `481eaf7730dc4d581e5270cc4d514c6ee2ec386d5af643cf914e20b4d00c59be`, git-blob SHA-1 `491c9cdcb1ba3c9aa4e8054bd43fdbcf1e276d87`, which equals the blob on `main`. All six local Lean/JSON leads are identical (ignoring CRLF) to the repository versions.
- Made a sparse, blobless, depth-1 clone of `openai/math` (HEAD of `main` on 2026-11-29; latest commit `3344da59991e`) containing only `lean/OAI/Combinatorics/Progressions/`, the ErdosReciprocal challenge, lakefile, manifest and catalogue files. I ran **no build and no Lean**. I only grepped and read, and computed the import cone with a short Python script that reads files only.
- Fetched the online sources listed below. Tool caches sometimes carried older dates, which I note.

---

## 1. Primary source: where it is published, who is credited, date, versions, abstract, main theorems

### Takeaway
The paper exists only as an "OpenAI Math Release" preprint on GitHub: repository `openai/math`, family 159, credited solely to "OpenAI", dated 23 September 2026 and made public on 6 October 2026. It is 198 pages long and has had a single version: neither the paper folder nor the Lean folder has changed since the initial commit. I found no arXiv or journal version. It claims Theorem 1.1 (quasipolynomial Szemerédi bounds for every k ≥ 3) and Corollary 1.2 (Erdős #3), plus weighted consequences in §11. The credited "author" is an unnamed internal OpenAI model, working from two human-written prompts.

### Cited Findings
- **Official URLs.**
  - The paper PDF is at [paper.pdf on main](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf), pinned at the initial commit as [paper.pdf @ adc7f12](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).
  - The folder's README gives the citation: BibTeX `author = {{OpenAI}}`, howpublished "OpenAI Math Release preprint OAI:Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026" — [README.md](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/README.md). [PROVEN]
- **Catalogue entries.**
  - The repository overview lists it as result family 159, "Erdős's reciprocal-sum conjecture and quasipolynomial Szemerédi bounds" — [overview.tex](https://github.com/openai/math/blob/main/overview.tex).
  - The manuscript map has the same entry, with a "(Lean)" link to the scope note — [CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md), around line 3793 on 2026-11-29. [PROVEN]
- **Repository creation and versions.**
  - The repository was created 2026-10-06T21:47:02Z. The initial commit `adc7f1241b42` is dated 2026-10-06T21:58:50Z.
  - Later commits are dated 8 Oct, 12 Oct, 26 Oct, 29–30 Oct and 23–25 Nov 2026. None touches `preprints/Quasipolynomial-Bounds-…/` or `lean/OAI/Combinatorics/Progressions/`, according to the GitHub path histories: [paper folder history](https://github.com/openai/math/commits/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026), [Lean folder history](https://github.com/openai/math/commits/main/lean/OAI/Combinatorics/Progressions).
  - So there is exactly one public version as of 2026-11-29. [PROVEN]
- **No errata entry.** The repository's [history.md](https://github.com/openai/math/blob/main/history.md) records the 7 October withdrawals (three Weil-class/Hodge papers), 14 revisions, and the 26 Oct, 29 Oct and 23–24 Nov updates. It contains no entry for family 159. [PROVEN]
- **How the results were produced.** The repository README says the manuscripts were "produced by an unnamed internal OpenAI model". It says roughly 4,000 problems were posed, and each result used on average about three hours of ChatGPT Pro thinking compute. It also says OpenAI will "defer to the math community completely on matters of credit, precedence, and concurrent work", and calls the manuscripts "raw research data, rather than polished academic papers" — [README.md](https://github.com/openai/math/blob/main/README.md). [PROVEN that the README says this]
- **Release counts and context.**
  - At release there were 722 manuscripts in 372 families, plus 10 abridged reasoning summaries, and OpenAI said it had consulted the Institute for Advanced Study's Advisory Group on Mathematics and Artificial Intelligence — [OpenAI community announcement](https://community.openai.com/t/first-look-at-mathematics-manuscripts-from-an-internal-frontier-model-at-openai/1403886) and [OpenAI blog](https://openai.com/index/sharing-ai-progress-in-mathematics/).
  - The blog also announces $5 million for a Simons Foundation initiative and Lean formalizations of "many" proofs.
  - By 24 Nov 2026 the catalogue held 730 manuscripts in 375 families — [README](https://github.com/openai/math/blob/main/README.md). [PROVEN]
- **The human prompts.** The OpenAI reasoning summary for this result shows two prompts — [reasoning summary PDF](https://github.com/openai/math/blob/main/reasoning_traces/quasipolynomial-arithmetic-progressions.pdf), fetched 2026-11-29 PT from a 2026-10-09 cache:
  - Part I asks the model to prove or disprove the reciprocal-sum statement, for A ⊆ ℕ₀ and common difference d ≥ 1.
  - Part II asks: "Please give quasipolynomial bounds for k-th arithmetic progressions for all k>=3. Use the previous bounds you have done."
  - [PROVEN that the summary shows these prompts. UNVERIFIED whether any other human steps took place.]
- **No acknowledgements or Lean mention in the PDF.** A grep of the extracted text finds no acknowledgements, no mention of Lean or formalization, and no named human. [PROVEN — grep of the local text, which is identical to the original]
- **Abstract.** It opens: "We prove Erdős's conjecture that every set of positive integers with divergent reciprocal sum contains arithmetic progressions of every finite length" — [paper, abstract](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). It then states r_k(N) ≤ C_k N exp(−c_k (log N)^{ε_k}) for every fixed k ≥ 3, with C_k, c_k, ε_k > 0. [PROVEN that the paper states this]
- **Theorem 1.1 (§1, p. 4).**
  - For each fixed k ≥ 3 there are C_k, c_k, ε_k > 0 such that r_k(N) ≤ C_k N exp(−c_k (log N)^{ε_k}) for all N ≥ 2.
  - Equivalently (eq. 1.2), an α-dense subset of [N] contains a k-AP whenever log N ≥ A_k (2 + log(1/α))^{A_k}.
  - The paper adds: "The constants may depend on the fixed length k; the exponent is not optimized" — [paper §1](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).
  - [paper proof, unrefereed → UNVERIFIED as mathematics]
- **Corollary 1.2 (§1, p. 4).** Every A ⊆ ℕ with Σ_{a∈A} 1/a = ∞ contains nonconstant arithmetic progressions of every finite length. The proof sums the bound over dyadic blocks: Σ_m r_k(2^m)/2^m < ∞, because Σ_m exp(−d m^ε) converges — [paper §1](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN as a deduction from Theorem 1.1, which is elementary. The corollary itself is separately kernel-checked by a different route; see §2.]
- **§1.1 and §11 extras.** These are a uniform harmonic bound H_k = Σ_m 2^{−m} r_k(2^m) (Cor. 11.2), stretched-exponential weights (Cor. 11.3), and logarithmic weights with r_k(N) ≤ C_{k,B} N (log N)^{−B} for every B (Cor. 11.4). They also include a new proof of the Green–Tao dense-primes theorem, i.e. progressions in every positive-relative-density subset of the primes (§11.3), and harmonic tails ≤ C′_k (log x)^{1−ε_k} e^{−c_k (log x)^{ε_k}} (Cor. 11.5) — [paper §11](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [paper proof, unrefereed]
- **Colouring consequence (§1.4).** W_r(k) ≤ ⌈exp(A_k (2 + log r)^{A_k})⌉. The paper cites a companion OpenAI preprint, "Quantitative Superexponential Bounds for van der Waerden Numbers" (family 160), for the complementary bound W_r(k) > exp((log r)²/(64 log 2)) for r ≥ 256 and k ≥ 3 — [paper §1.4 and ref. 37](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf), [overview entry 160](https://github.com/openai/math/blob/main/overview.tex). [paper proof, unrefereed]
- **Erdős sources the paper cites.** Erdős, *Problems*, Math. Balkanica 4 (1974), Problem 4.33.6 ([renyi.hu PDF](https://www.renyi.hu/~p_erdos/1974-27.pdf)), and Erdős–Turán 1936, as listed in the paper's bibliography. I did not open these. [PROVEN that the paper cites them]

### Inferences
- "Publication" here means self-publication on a company GitHub repository. There is no peer review, no arXiv record and no named human authors. In Lean, `formal-conjectures` cites it as "[OAI26] OpenAI … OpenAI Math Release preprint (2026)", pinned to commit `adc7f12` ([3.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean)). [HEURISTIC]
- Humans chose the problem and explicitly asked for the stronger, quasipolynomial bound in Part II. The "OpenAI" credit therefore covers both the model and unnamed staff. [HEURISTIC]
- The dossier should cite the pinned commit `adc7f12…`, not `main`, because `main` can change. [HEURISTIC]

### Gaps
- Which internal model was used, and what internal checking OpenAI did on this paper: unknown (gap). The README says only that results are "at different stages of verification".
- I found no arXiv or journal submission, and no statement of intent to submit (gap).
- The two prompts are "excerpts". The full transcript is not public (gap).

---

## 2. The Lean formalization: definitions, statement fidelity, the Comparator challenge, axioms, freedom from `sorry`, independent checks

### Takeaway
OpenAI's Lean library proves Erdős #3 exactly as stated. The setup is: Lean `v4.34.1`, Mathlib pinned at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, Comparator challenge `ErdosReciprocal`, theorem `OAI.Erdos3.manuscriptReciprocalProgressionTheorem`, permitted axioms `propext`, `Quot.sound` and `Classical.choice`. Third-party comparator runs accepted it. I grepped the library and found no `sorry`, axiom or escape hatch.

The **quantitative** theorem that Lean proves along the way, `QuantitativeDensityTheorem`, is **not** the paper's Theorem 1.1. It is the much weaker bound r_k(N) ≤ C·N·exp(−c (log log N)^{1+η}). That bound is just past the dyadic-summability threshold, and is new for every k ≥ 4 if the library is sound. The 198-page quasipolynomial argument is not formally verified.

### Cited Findings
- **The challenge file.** [ErdosReciprocal.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.lean) imports only `Mathlib` and defines the following. Its `theorem manuscriptReciprocalProgressionTheorem : ReciprocalProgressionTheorem` is left as `sorry` by design. [PROVEN]
  ```lean
  def HasAP (A : Set ℕ) (k : ℕ) : Prop := ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A
  noncomputable def reciprocalTerm (A : Set ℕ) (n : ℕ) : ℝ := if n ∈ A then (n : ℝ)⁻¹ else 0   -- (classical)
  def ReciprocalProgressionTheorem : Prop :=
    ∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k : ℕ, HasAP A k
  ```
- **The configuration.** [ErdosReciprocal.json](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.json):
  - `solution_module` is `OAI.Combinatorics.Progressions.Main`
  - `theorem_names` is `["OAI.Erdos3.manuscriptReciprocalProgressionTheorem"]`
  - `definition_names` is `[]`
  - `permitted_axioms` is `propext`, `Quot.sound`, `Classical.choice`
  - `enable_nanoda` is `false`
  - The repository's [Comparator README](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/README.md) says to run it with `comparator`, `landrun` and `lean4export` via `lake env comparator …`. The tool itself is [leanprover/comparator](https://github.com/leanprover/comparator).
  - [PROVEN]
- **Versions.** [lean-toolchain](https://github.com/openai/math/blob/main/lean/lean-toolchain) is `leanprover/lean4:v4.34.1`. [lakefile.lean](https://github.com/openai/math/blob/main/lean/lakefile.lean) pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`, matching `inputRev` in [lake-manifest.json](https://github.com/openai/math/blob/main/lean/lake-manifest.json). [PROVEN]
- **Dependency patches.** The lakefile applies 27 `*-lean4341.patch` compatibility patches to third-party dependencies (iut, carleson, PrimeNumberTheoremAnd and others). None of them patches Mathlib. The Progressions code imports nothing except Mathlib and itself (my import scan), so these patches are outside this proof's trusted base — [lakefile.lean](https://github.com/openai/math/blob/main/lean/lakefile.lean), [lean/patches](https://github.com/openai/math/tree/main/lean/patches). [PROVEN — static reading]
- **The solution's model file.** [Model.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Model.lean) has been unchanged since `adc7f12`. It defines `HasAP`, `reciprocalTerm` and `ReciprocalProgressionTheorem` with bodies textually identical to the challenge file (my diff). It also defines the following. [PROVEN — read directly]
  ```lean
  def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k
  noncomputable def extremalNumber (k N : ℕ) : ℕ :=   -- max card of S ⊆ Icc 1 N with APFree S k
    (((Finset.Icc 1 N).powerset).filter fun S ↦ APFree (S : Set ℕ) k).sup Finset.card
  def QuantitativeDensityBound (k : ℕ) : Prop :=
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))
  def QuantitativeDensityTheorem : Prop := ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k
  ```
- **How the final theorem is proved.** [Results/Conclusions.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean) proves `manuscript_main_theorems : QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem` and sets `manuscriptReciprocalProgressionTheorem := manuscript_main_theorems.2` (line 38, the declaration that `formal-conjectures` links).
  - In [Estimates/UniformRelativePatchSource.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean), the reciprocal theorem is derived *from* the quantitative one (`reciprocalProgressionTheorem_of_quantitativeDensityTheorem`).
  - The same file proves `QuantitativeDensityBound.logarithmic`: r_k(N) ≤ C·N/(log N)^B for every B > 0 and N ≥ 3.
  - [PROVEN — read directly]
- **Where the weaker exponent comes from (definitions only, not traced lemma by lemma).**
  - `SubquadraticPatchSource` requires A₀·p^β + C ≤ log log(length), where p = `densityParameter α` = max(2, log(2/α)) and β = 1 − (ν − μ)/2.
  - The final call uses q = 1, so μ = levelCoefficient K · log 1 = 0 and β = 1 − ν/2. Here ν = `gainExponent K` = log 2/(4 log K), with hypothesis K ≥ 2.
  - Density gains are amplified by `amplificationGain κ H₀ (j+1) = κ · (amplificationGain κ H₀ j)^2`.
  - Sources: [AmplificationFinalCostGrowth.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Estimates/AmplificationFinalCostGrowth.lean), [RelativeSourceDensityParameter.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Probability/RelativeSourceDensityParameter.lean), [UniformRelativePatchSource.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean). [PROVEN that the definitions read this way]
- **OpenAI's own scope note.** It says the formalization proves the reciprocal-sum statement, and that "The paper's quantitative upper bound for the largest progression-free subset of {1,…,N} is outside this statement" — [lean/docs/159.md](https://github.com/openai/math/blob/main/lean/docs/159.md). [PROVEN]
- **OpenAI's catalogue of formalized main results.** It contains no entry for this paper or for `ErdosReciprocal` (grep, 2026-11-29) — [lean/formalization.yaml](https://github.com/openai/math/blob/main/lean/formalization.yaml). A third-party tracker reports the same — [erdosproblemaday (weak)](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed). [PROVEN]
- **My static audit** of [lean/OAI/Combinatorics/Progressions](https://github.com/openai/math/tree/main/lean/OAI/Combinatorics/Progressions), at HEAD on 2026-11-29 (unchanged since `adc7f12`). [PROVEN — static. This is not a build.]
  - Size: 4,774 `.lean` files, 1,122,983 lines.
  - Import cone of `Results.Conclusions`, which over-approximates the logical dependencies: 4,136 files, about 1,021,060 lines. The other 638 files enter only through `Main`/`FullLibrary`.
  - Zero occurrences of: `sorry`, `admit`, `axiom` declarations, `native_decide`, `implemented_by`, `@[extern`, `unsafe`, `opaque`, `ofReduceBool`, `sorryAx`, `decide := true`, `@[csimp`, `Lean.Elab`/`Lean.Meta`/`addDecl` metaprogramming, `elab`/`macro`/`syntax`/`macro_rules` commands, and any `set_option` of debug/trust/maxRecDepth/maxHeartbeats.
  - The 13 hits for `#eval|run_cmd|initialize` are all identifiers containing "initialized" or "initializer".
  - `local notation` appears in 720 files. It is harmless for kernel soundness.
- **Independent checks** (reported by third parties; I ran none):
  - The oai-math-revised maintainers ran the comparator on 25–26 Oct 2026 over a `lean/` folder identical to OpenAI's commit `fd4aeeb`: Lean v4.34.1, comparator v4.34.0, lean4export v4.34.0, landrun 0.1.18. `ErdosReciprocal`: **accepted**. Overall 414 of 416 accepted, 2 unfinished, none rejected.
    - Caveat 1: the proof modules were compiled in the same workspace before the comparator ran, which the comparator docs advise against for adversarial proofs.
    - Caveat 2: an AI agent (Claude Code) set up and monitored the run.
    - Sources: [LEAN_CHECKS.md](https://github.com/mathcommunity/oai-math-revised/blob/main/docs/LEAN_CHECKS.md), [results.tsv](https://github.com/mathcommunity/oai-math-revised/blob/main/checks/comparator-2026-10-26/results.tsv).
    - [PROVEN that this is reported; the mathematics is kernel-checked if the report is accurate]
  - Plectis Atlas aggregates three more runs — [Plectis Atlas family 159 (weak aggregator)](https://wcook04.github.io/plectis-atlas/families/159.html). [UNVERIFIED individually]
    - MathVet: "comparator-pass" (8 Oct).
    - Neal McBurnett (openai-math-lean-tooling): "accepted" (10 Oct). The check took 2,472 s at 14.3 GiB peak memory.
    - cert-machine (Carlos Toledo): "REFUSED" (10 Oct). Per Plectis, this means the job stopped before the comparator ran, so there was no verdict.
  - erdosproblemaday.com (weak, apparently automated) reports a source audit and its own kernel replay: 13,697 jobs in 14.3 hours, "the three standard axioms" printed, and the statement identical to the challenge — [erdosproblemaday day/3](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed). [UNVERIFIED]
  - Its reported file and line counts (4,774 and 1,122,983) match my own count. [PROVEN that they match]
- **No second kernel and no lean4checker.** nanoda (the second kernel) is disabled for this challenge (`enable_nanoda: false`). I found no lean4checker report — [ErdosReciprocal.json](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.json). [PROVEN for nanoda; gap for lean4checker]
- **Downstream adoption.**
  - The Formal Conjectures [PR #6898](https://github.com/google-deepmind/formal-conjectures/pull/6898), merged 2026-10-11 by `mo271`, marks `erdos_3` as `research solved` and links `Conclusions.lean#L38 @ adc7f12`.
  - That repository states `erdos_3` with `∃ᶠ k in atTop, ∃ S ⊆ A, S.IsAPOfLength k` and summability over the subtype `A` ([3.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean)). OpenAI's statement implies this.
  - [PROVEN for the PR; the implication is HEURISTIC, by inspection]
- **Community database status.** The teorth/erdosproblems database records #3 as formal_status `Lean` (2026-10-16), linking Conclusions.lean#L38. Its status is `open (Lean)`, with the note that the proof is not yet digested by a human reader, so the informal status stays open — [data/problems.yaml](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml). [PROVEN]

### Inferences
- **The reciprocal theorem rests on the weaker bound.** The comparator target is defined as `.2` of a conjunction whose proof derives the reciprocal statement from `QuantitativeDensityTheorem`. A kernel check of the target therefore also checks the proof of the (log log N)^{1+η} bound as a subterm. That bound's statement was never compared against a trusted challenge, but its definitions sit in Model.lean, which I read. [HEURISTIC — strong]
- **The exponent η.** If 1+η is essentially 1/β, then K ≥ 2 gives β ≥ 7/8 and 1+η ≤ 8/7. The verified bound would then cross the summability threshold (exponent 1 on log log N) only narrowly. [HEURISTIC; I did not trace the final constants]
- **The Lean formalizes a route the PDF does not present.**
  - The Lean's `amplificationGain` recursion (H_{j+1} = κH_j²) is exactly the recurrence that the reasoning summary attributes to the *earlier* Part I argument. §28 of the summary describes the Part I recurrences H_{j+1} = κH_j² and P_{j+1} = P_j + (2+P_j)^E as amplifying density rapidly but leaving resource losses that grow by a fixed power — [reasoning summary §28](https://github.com/openai/math/blob/main/reasoning_traces/quasipolynomial-arithmetic-progressions.pdf).
  - A grep of the paper for "amplif", "subquadratic" and "(log log N)^{1+…}" finds no such route. The paper's only log log N appearances are in its survey of prior bounds and its weight examples.
  - So the formal proof certifies something like the Part I argument (absolute rule plus relative lifting plus amplified increments on subprogressions), **not** the paper's triangular-cell iteration of §§3–10. [HEURISTIC — strong; consistent with [Bloom's reading](https://www.erdosproblems.com/forum/thread/blog:10)]
- **Statement-fidelity table.** No model may fill in the sign-off column.

| # | Formal statement | Informal claim | Anchor | Fidelity notes (mine) | Status | User sign-off |
|---|---|---|---|---|---|---|
| F1 | `ReciprocalProgressionTheorem` | Erdős #3: Σ_{n∈A} 1/n = ∞ ⇒ arbitrarily long APs | erdosproblems.com/3 | (a) `A : Set ℕ` may contain 0; `reciprocalTerm A 0 = 0`, and for A ⊆ ℤ_{>0} the AP lies in A anyway. (b) `Summable` of nonnegative reals ⇔ the series converges. (c) d > 0 for every k (k = 0, 1 trivial). (d) For k ≥ 1 it gives a k-AP, which is stronger than "arbitrarily long". | Match (kernel-checked by third parties; not formalized by me) | pending |
| F2 | `QuantitativeDensityBound k` | r_k(N) ≤ C N exp(−c (log log N)^{1+η}), N ≥ 3 | Bloom's blog; docs/159.md | `extremalNumber` = r_k(N) on {1,…,N} with d > 0. log log N > 0 for N ≥ 3, so no junk values. Not a comparator target. | Match (not compared against a challenge) | pending |
| F3 | none | Paper Theorem 1.1: r_k(N) ≤ C_k N exp(−c_k (log N)^{ε_k}) | paper §1 | No formal statement exists. | Open (paper only) | pending |

- **Falsifiers.**
  - F1/F2 would be refuted by a kernel rejection, a `#print axioms` line beyond the three standard axioms, or a soundness bug in Lean v4.34.1 or Mathlib `d13f23b`. Checks that could find them: rerun the comparator in a fresh sandbox, enable nanoda or lean4lean, run lean4checker.
  - F2-as-meaning would be refuted by a definitional mismatch between `extremalNumber` and r_k(N). I found none.

### Gaps
- I did not build the library or run `#print axioms` (constraint: no Mathlib cache). All kernel acceptance is reported by third parties (hole).
- No second-kernel (nanoda, lean4lean) check and no lean4checker run has been reported for this challenge (hole).
- The commit date of Mathlib `d13f23b…` and the Lean v4.34.1 release notes are unread (gap).
- Lean does not expose explicit values of C, c, η; they are existentially quantified (gap).
- How much of the paper's §§3–10 machinery is formalized at all is unclear. 57 files in the import cone mention "triangular"-like terms, but the top-level derivation does not use a triangular-cell schedule (blindspot).

---

## 3. Quantitative content: ε_k, c_k, C_k, and comparison with Kelley–Meka, Bloom–Sisask, Green–Tao and Leng–Sah–Sawhney

### Takeaway
None of ε_k, c_k, C_k is explicit. ε_k = 1/A_k, where A_k comes from a composition of k-dependent polynomial recurrences that the paper never evaluates, and the paper says the exponent is "not optimized".
- **k = 3:** the paper is (by its own statement) no improvement and almost certainly far weaker than the known exponents: 1/12 (Kelley–Meka), 1/9 (Bloom–Sisask), 1/6 up to a log log factor (Raghavan, preprint 2026).
- **k = 4:** if correct, it replaces Green–Tao's N/(log N)^c with a stretched-exponential saving.
- **k ≥ 5:** it replaces Leng–Sah–Sawhney's exp(−(log log N)^{c_k}) with exp(−c_k (log N)^{ε_k}).
- **The Lean-verified bound** exp(−c (log log N)^{1+η}) also beats Green–Tao (k = 4) and LSS (k ≥ 5) asymptotically, but not Kelley–Meka.

### Cited Findings
- **How ε_k arises.** Proposition 10.4 (§10.4, p. 81): a progression-free subset of [N] of density α cannot satisfy log N ≥ C_k (2 + log(1/α))^{A_k}. Inverting this, the proof of Theorem 1.1 gets α < e² exp(−C_k^{−1/A_k} (log N)^{1/A_k}) and then renames constants. So ε_k = 1/A_k and c_k = C_k^{−1/A_k} up to renaming — [paper §10.4](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN that the text says this; paper proof]
- **The ingredients of A_k.** [paper §2.3, §10.3, App. I.3](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) [PROVEN that these are the stated ingredients]
  - Theorem 2.1 (§2.3, p. 10) has a fixed D = D_k ≥ s = k − 2, a gain η_k > 0, d₀ = (2 + p)^{C_k} fresh slots, and polynomials P_i, P′_i "with degrees depending only on k".
  - Width envelopes are defined by descending recursion through the D levels: V_D = Q_D(0) + T·R_D(p, d*), then V_i = Q_i(0) + T·R_i(p, d*, V_{i+1}, …, V_D), with T = O_k(p) rounds (§2.3 and Prop. 10.3, p. 80).
  - Appendix I.3 (p. 195) gives F_q(p) ≤ (2 + p + F_{q−1}((2+p)^{c_s}))^{C_s} for q ≤ s, with "one exponent E" bounding everything.
- **Normalization in §11.** The paper allows decreasing ε and enlarging C so that 0 < ε < 1 — [paper §11](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN that the text says this]
- **The k = 3 concession.** §1.2 (p. 6): "no improvement of the three-term exponent is claimed" — [paper §1.2](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN that the text says this]
- **Prior bounds as the paper lists them (§1.2).** Each comes from the paper's bibliography; I did not re-open these papers unless noted. [CONSENSUS, as published or preprint literature]
  - Roth: N/log log N. Heath-Brown and Szemerédi: a power of log N. Bourgain. Sanders and Bloom: near-logarithmic.
  - Bloom–Sisask: N/(log N)^{1+c} ([arXiv 2007.03528](https://arxiv.org/abs/2007.03528)).
  - Kelley–Meka: N exp(−c (log N)^{1/12}) ([arXiv 2302.05537](https://arxiv.org/abs/2302.05537)).
  - Bloom–Sisask: exponent 1/9 ([arXiv 2309.02353](https://arxiv.org/abs/2309.02353)).
  - Gowers: N/(log log N)^{c_k} ([GAFA 2001](https://doi.org/10.1007/s00039-001-0332-9)).
  - Green–Tao: r_4(N) ≪ N/(log N)^c ([Mathematika 2017](https://doi.org/10.1112/S0025579317000316)).
  - Leng–Sah–Sawhney: r_k(N) ≪_k N exp(−(log log N)^{c_k}) with 0 < c_k < 1 for k ≥ 5 ([arXiv 2402.17995](https://arxiv.org/abs/2402.17995)); their quasipolynomial U^{s+1}[N] inverse theorem is [arXiv 2402.17994](https://arxiv.org/abs/2402.17994).
  - The same list appears on [erdosproblems.com/3](https://www.erdosproblems.com/3).
- **Raghavan (2026), confirmed today.** "Improved Bounds for 3-Progressions" proves |A| ≤ exp(−c (log N)^{1/6} (log log N)^{−1}) N; v1 is 27 Mar 2026 and v3 15 May 2026 — [arXiv 2603.27045](https://arxiv.org/abs/2603.27045). The paper cites it as (log N)^{1/6−o(1)}. [UNVERIFIED as refereed; PROVEN that it exists]
- **The Lean bound.** For every k ≥ 3, r_k(N) ≤ C N exp(−c (log log N)^{1+η}); see §2 — [Model.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Model.lean). [PROVEN if the reported kernel checks are accurate]

### Inferences
- **The size of A_k.** There are D_k ≥ k − 2 levels of descending substitution, and an s-fold composition F_q of polynomials of degree C_s. A_k is therefore at least exponential in the depth: roughly (deg)^{D_k}, times exponents coming from the Leng–Sah–Sawhney inverse theorem. ε_k is probably minuscule, and nobody has computed it. [SPECULATION]
- **k = 3.** ε_3 is not stated. Given how the recurrences compose, it is almost certainly ≪ 1/9, so the paper does not improve r_3. The Lean bound for k = 3, exp(−c (log log N)^{1+η}), is far weaker than Kelley–Meka. [HEURISTIC]
- **k = 4.** exp(−c (log log N)^{1+η}) = (log N)^{−c (log log N)^η}, which eventually beats every N/(log N)^B. So even the kernel-checked bound strictly improves Green–Tao asymptotically, and the paper's claimed bound improves it enormously. [PROVEN for the algebra; the improvement holds if the Lean is sound]
- **k ≥ 5.** The Lean exponent 1+η > 1 > c_k. The verified bound therefore beats LSS asymptotically, and the paper's bound is far stronger again. [PROVEN algebra, conditional as above]
- **Where the improvements show.** The crossover N, where any of these bounds numerically beats Green–Tao or LSS, is likely astronomically large. The constants are ineffective in practice. [SPECULATION]
- **Naming.** "Quasipolynomial" refers to the *density threshold*: N quasipolynomial in 1/α, i.e. log N ≤ poly(log 1/α). It does not mean r_k(N) is quasipolynomial in N. [PROVEN — §1.1 wording]

### Gaps
- There is no explicit formula or numerical value for ε_k, c_k or C_k, and no statement on whether ε_k could be made uniform in k, e.g. ≥ c/k (gap).
- The best published or preprint upper bounds for k = 4 and k ≥ 5 between April and October 2026 were not searched exhaustively. I relied on erdosproblems.com/3 (edited April 2026: "current best … Leng, Sah, and Sawhney") and the paper's survey (blindspot).

---

## 4. Reception and verification status as of 2026-11-29

### Takeaway
- **Lean status.** The reciprocal-sum statement is treated as formally proved: erdosproblems.com/3 links the Lean as a formalised proof of the original conjecture, Formal Conjectures marks it solved, and the community database lists it "open (Lean)".
- **Paper status.** The quantitative 198-page paper is unrefereed. No human expert has published a check of it, and no errata, disputes of correctness, journal submission or human expositions have appeared.
- **Expert verdicts.** The few on record (Bloom; a forum user `jleng01`, whom Bloom addresses by a first name; name redacted 2026-11-30) describe it as a synthesis of existing techniques and suggest looking for a simpler proof.

### Cited Findings
- **erdosproblems.com/3.** Last edited 16 Oct 2026; tool cache from 21 Nov — [erdosproblems.com/3](https://www.erdosproblems.com/3). [PROVEN]
  - The page now says a formalised proof of Erdős's original conjecture is available (it links ErdosReciprocal.lean), and that a companion PDF *claims* the stronger bound |A| ≤ exp(−(log N)^{c_k}) N for all k ≥ 3.
  - It states that Erdős's stronger [Er81] conjecture r_k(N) ≪_C N/(log N)^C is "now known for all k≥3" (see #140).
  - Prize $5,000; Comments (2), Proof claims (0), Proof expositions (0).
  - No solved/open status label appears in the fetched text.
- **The #3 forum thread.** The cached copy (July 2026) shows two comments from 2025; Bloom's comment disproves a "consecutive terms" variant using residues 0, 1 mod 3 — [forum/discuss/3](https://www.erdosproblems.com/forum/discuss/3). [PROVEN]
- **Bloom's blog post, 8 Oct 2026** ("Erdős problems in the OpenAI proofs") — [erdosproblems.com/forum/thread/blog:10](https://www.erdosproblems.com/forum/thread/blog:10). [PROVEN that he wrote this]
  - He lists #3 among 25 Erdős problems with claims, disclaims having checked any proofs or Lean, and calls them claims, not endorsements. He also notes plagiarism accusations in general terms.
  - On #3: the challenge file states only Erdős's conjecture, and the Lean code *appears* to prove the weaker bound exp(−(log log N)^{1+c_k}) N.
  - He says the 198-page PDF appears to use essentially all existing techniques: density increments, almost-periodicity, Kelley–Meka ideas, Gowers inverse theory, and LSS's efficient inverse results.
- **Replies in that thread** (paraphrased):
  - `MalekZ` (8 Oct) found overloaded notation and much back-tracking after about an hour of reading. He mislabels it the "157'th" paper.
  - `jleng01` (9 Oct) dismissed the ~200 pages as mainly useful for another AI to explain to a human. On 12 Oct he suggested waiting for a simpler proof, calling the proof largely a synthesis of previous work.
  - Bloom (12 Oct) agreed. In his words the AI proof shows the statement is true and that existing techniques "pushed sufficiently far" can prove it, so a simpler alternative proof is more appealing than digesting this one.
  - [PROVEN that these comments exist; `jleng01` = a named researcher is UNVERIFIED; inferred name redacted 2026-11-30]
- **Expert sentiment on the release in general.**
  - Terence Tao's reaction (8 Oct) was mixed. He welcomed new ideas, but was frustrated that no human is available to take questions, give talks or submit to journals. This was not specific to #159 — [Proofs and Prompts, "100+ reactions"](https://proofsandprompts.com/2026/10/08/100-reactions-to-100-solutions/). [PROVEN]
  - Other reactions on the same page criticize the unnamed authorship, the absence of journal submission, and being asked to referee for free. [PROVEN]
- **Press coverage** (none specific to #159). [PROVEN]
  - New Scientist (Jacob Aron, 7 Oct): formalization is incomplete across the release, and Kevin Buzzard is quoted on formalization simply taking time — [New Scientist](https://www.newscientist.com/article/2592684-openai-has-dumped-722-maths-papers-now-it-must-clean-up-the-mess/).
  - Retraction Watch (8 Oct): three withdrawals, none of them #159 — [Retraction Watch](https://retractionwatch.com/2026/10/08/openai-withdraws-preprints-722-manuscripts-unsolved-math-problems).
  - Ben Green convened a Royal Society meeting on AI and mathematics — [Cambridge DPMMS feature](https://www.maths.cam.ac.uk/features/revolution-mathematics).
  - No Quanta article on #159 turned up in my searches.
- **Third-party readers and trackers** (weak or self-published):
  - erdosproblemaday (12 Oct) ran "seven seats" of adversarial reading, all reporting "HOLDS AS READ IN SCOPE", no fatal flaws or gaps, and about 40 exposition notes. Examples: Table 1 mislocates the proof of F.2(1), which is Cor. F.9; D, η and C_k are each used for several things; Appendices F–H use s as a generic degree. One seat did not check Lemmas 4.2–4.3, Theorem 3.4, Theorem 8.2 or Proposition 9.1 — [erdosproblemaday](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed). [UNVERIFIED; the reviewers appear to be automated]
  - Masataka Iwai's AI-generated digest (Osaka University, 15 Oct) checked selected passages. It lists constrained sampling, active globalization, the extraction numerics and Appendices B–I as unchecked — [OpenAI Math Digest 159](https://masataka123.github.io/OpenAI-Math-Digest/pdf/catalog-159-en.pdf). [PROVEN that it says this]
  - Bogdan Grechuk (2 Nov) wrote an exposition of the claim and says independent verification of the quantitative estimates is still needed — [functor.network](https://functor.network/user/3333/entry/2044).
  - Plectis Atlas labels: MathVet "partial", cert-machine "NARROWER — DECLARED" (the quantitative bound is not stated in Lean) — [Plectis Atlas](https://wcook04.github.io/plectis-atlas/families/159.html).
  - postcutoff.com: "No expert has published a check of the 198 pages" — [postcutoff](https://postcutoff.com/e/2026-10-06-openai-erdos-arithmetic-progressions-conjecture-claim).
  - oai-math-revised lists a reading group ("people interested in meeting to work on digestion"), with notes still a work in progress — [paper page](https://mathcommunity.github.io/oai-math-revised/papers/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026).
- **Site policy changes** (secondary). On 6 Oct, per secondary reports, Bloom hid solved/unsolved status displays, dropped attributional wording and froze new proof claims — [redreamality blog](https://redreamality.com/blog/ai-math-verification-lean-faithfulness/), [matweb.cz](https://www.matweb.cz/en/erdos-problems-and-artificial-intelligence/). [UNVERIFIED — not read on erdosproblems.com itself. The missing status label in my fetch is consistent with it.]

### Inferences
- **Two-track consensus.** (a) The qualitative Erdős #3 is believed true and formally proved, modulo trust in the kernel and the toolchain. (b) The quantitative Theorem 1.1 is plausible but unread by experts. Specialists currently prefer to look for a simpler human proof than to referee 198 machine-written pages. [CONSENSUS for (a) among the sources above; HEURISTIC for (b)]
- **No disputes about #159's mathematics.** The only disputes are about *scope* (what Lean proves) and about the release's ethics and norms. [HEURISTIC]

### Gaps
- I found no specific comments on #159 from Tao, Gowers, Green, Sawhney, Sah, Kelley, Meka or Sisask (gap; my searches may have missed Mathstodon, Lean Zulip or blogs).
- The identity of `jleng01` is unverified (gap).
- Journal submission: none found (gap).
- Refereeing by humans: none found (gap).
- The erdosproblems.com FAQ or policy page is unread (gap).

---

## 5. The method in outline, and what is new relative to Kelley–Meka, Bloom–Sisask, Green–Tao and Leng–Sah–Sawhney

### Takeaway
The proof is a density increment run on **triangular polynomial cells**: integer blocks b_h are determined successively by narrow constraints whose polynomials have weighted degree ≤ h. It comes with a **descending precision recurrence**: the width loss at weight h depends only on higher weights, so O_k(p) increments cost only poly(p) in log N.

Each absolute increment uses three things: the Leng–Sah–Sawhney quasipolynomial inverse theorem; a new **shift-comparison** theorem, whose degree-one case is Kelley–Meka unbalancing and sifting on Bohr sets in the style of Bloom–Sisask, combined with Schoen–Sisask almost-periodicity; and positive counting. **Relative lifting** keeps the number of fresh slots additive. Returning the increment to the original cell uses **rank cuts**, **niltests** (nilsequence tests), constrained affine sampling and cube densification à la Conlon–Fox–Zhao.

By the paper's own account and Bloom's, the novelty is quantitative bookkeeping, not a new analytic input. The Lean appears to certify only the absolute and relative-lifting rules plus a cruder iteration.

### Cited Findings
- **The cell and certificate setup.** §1.3 and §2.2 (pp. 6, 9): constraints are ‖b_h − C_h(u, b_{<h}) − l_h‖_∞ ≤ w_h with 0 < w_h ≤ 1/32. The spatial variable has weight 1 and b_h has weight h. Coefficients of C_h are unbounded. The precision is Q_h = log(2/w_h), and the certificate is E f B⁻ > a E B⁺ — [paper §§1.3, 2.2](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN that the text says this]
- **The key point of Theorem 2.1** (§2.3, p. 10): the bound (2.4) on the width loss Q′_i − Q_i depends on p, the dimension forecasts and Q_{i+1}, …, Q_D only. The paper says: "The main point is the absence of Q_i, Q_{<i} from the right-hand side of (2.4)" — [paper §2.3](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN that the text says this]
- **Lemma 2.2, dimension-independent fresh rank** (§2.5, p. 11): a degree-s polynomial patch with at most d₀ = (2+p)^C slots, independent of the box dimension n, with score at target (1+ξ)a — [paper §2.5](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [paper proof]
- **The inputs, by the paper's account (§1.3, §1.5).** The two principal external analytic inputs are the LSS interval inverse theorem and the radius-sensitive almost-periodicity theorem of Schoen and Sisask (Theorem 5.4). Others: Leng's efficient equidistribution, to remove top-degree frequencies; Green–Tao's quantitative Leibman theory; cube Conlon–Fox–Zhao densification for passive layers; exact projections for active layers. The box and product-cyclic reductions of the inverse theorem are proved in appendices A–I. Section structure: §3 niltests and constrained paths; §4 rank cuts; §§5–9 detection, sampling, return, active globalization, extraction; §10 iteration — [paper §§1.3–1.5 and table of contents](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN that the text says this]
- **How the paper places itself against prior work (§1.2).** Kelley–Meka combined positivity, dependent-random-choice sifting and almost-periodicity, for three terms only. LSS combined a quasipolynomial inverse theorem with density increments, but "the cost of localizing and iterating that correlation remains a separate issue". That cost is what this paper says it fixes — [paper §1.2](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN that the text says this]
- **What the reasoning summary shows.** [reasoning summary](https://github.com/openai/math/blob/main/reasoning_traces/quasipolynomial-arithmetic-progressions.pdf) [PROVEN that the summary says this]
  - Abandoned routes: sparse counting with Filmus–Hatami–Hosseini–Kelman, Green–Tao and Zhao transference, the quasipolynomial corners bound, entropy and slice-rank ideas, Rankin and Keleti constructions as counterexample attempts.
  - Part I targeted r_k ≪ N/(log N)^2, then N/(log N)^3, through relative lifting, packets of increments and the LSS Schmidt-decomposition reset.
  - Part II arrived at the triangular proposal (§§35–39 of the summary).
  - It also used "cube lifting" from another OpenAI manuscript, "Monochromatic finite sums and products in the positive integers".
- **Assessments of novelty.** Bloom said the paper uses essentially all existing techniques. `jleng01` called it largely a synthesis — [blog:10](https://www.erdosproblems.com/forum/thread/blog:10). [CONSENSUS among the two on-record commenters]

### Inferences
- The claimed genuinely new component is the precision and dimension bookkeeping: exact integer reparametrization of old constraints, plus a strictly descending dependence of width losses. Everything analytic is imported or adapted. [HEURISTIC]
- The Lean formalizes the shared "absolute rule plus relative lifting" core, but not the triangular return. So the paper's most novel part is also its least verified. [HEURISTIC]

### Gaps
- I did not read §§3–9 or Appendices A–I in detail, and no human has publicly reported doing so (gap).
- Whether "polynomial cells", "niltests" and "rank cuts" have precedents in the literature (for example structured-increment schemes in Green–Tao's "Yet another proof", or Gowers–Wolf) has not been assessed (blindspot).

---

## 6. Consequences for Erdős Problem #142

### Takeaway
The asymptotic formula for r_k(N) (#142, $10,000) and the order of magnitude are untouched. The #142 page, last edited 27 Nov 2026, still says an asymptotic formula is far out of reach even for k = 3. Erdős's question whether r_k/r_{k+1} → 0 remains open, and the new bounds cannot address it.

What changes is the "exponent of the exponent" window for E_k(N) := log(N/r_k(N)) when k ≥ 4:
- **Paper claim (unverified):** E_k ≥ c_k (log N)^{ε_k}. That would give, for the first time, a positive log-power saving for every k.
- **Kernel-checked:** only E_k ≥ c (log log N)^{1+η} − O(1). This settles #3 and Erdős's [Er81] ≪_C N/(log N)^C variant, but in the (log N)^θ scale it is still θ = o(1).

The paper makes no remark on #142, on asymptotics or on lower bounds, beyond noting that Behrend rules out a power saving in N.

### Cited Findings
- **The #142 page.** [erdosproblems.com/142](https://www.erdosproblems.com/142) (tool cache 2026-11-27, page "last edited 27 November 2026") [PROVEN]
  - It asks for an asymptotic formula for r_k(N); prize $10,000 ([Er81]), with $1,000 in [Er97c]. Erdős called it "probably unattackable at present" and "probably enormously difficult".
  - For upper bounds it refers to #3, and adds that an asymptotic formula is still far out of reach even for k = 3.
  - It records that Erdős ([Er80], [Va99]) asked more reasonably for the order of magnitude, and in [Er80] remarked that it is not even known whether r_k(n)/r_{k+1}(n) → 0 for any k ≥ 3. Comments (1).
  - Users TerenceTao, msawhney, TFBloom and jleng01 have marked it "looks difficult".
- **Database status of #142.** `open` with formal_status `unformalized`, last updated 2025-08-31 — [teorth/erdosproblems problems.yaml](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml). [PROVEN]
- **The Formal Conjectures file for #142.** On `main`, fetched 2026-11-29 and **not pinned**, [142.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean) contains four statements, all tagged `research open`. [PROVEN]
  - `erdos_142`: r_k ~ answer.
  - `erdos_142.variants.lower`: r_k(N) = o(N/log N) for k > 1.
  - `erdos_142.variants.isTheta`: order of magnitude.
  - `erdos_142.variants.three`: the k = 3 asymptotic.
- **Lower bounds** (Behrend–Rankin type).
  - Behrend: r_3(N) ≥ N exp(−C√log N) ([PNAS 1946](https://doi.org/10.1073/pnas.32.12.331), via the paper's bibliography).
  - O'Bryant: r_k(N) > C N 2^{−n 2^{(n−1)/2} (log N)^{1/n} + (1/(2n)) log log N} with n = ⌈log₂ k⌉ and base-2 logs — [arXiv 0811.3057](https://arxiv.org/abs/0811.3057) (Electron. J. Combin. 18 (2011) P59), confirmed today.
  - So E_k(N) ≪_k (log N)^{1/⌈log₂ k⌉}. [PROVEN, refereed]
- **The paper on lower bounds.** It cites Behrend only to say that a fixed power saving in N is impossible even for k = 3 (§1.2, pp. 5–6). A grep finds no "asymptotic" and no discussion of #142 or of r_k/r_{k+1} — [paper §1.2](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN]
- **The Lean logarithmic lemma.** `QuantitativeDensityBound.logarithmic` gives r_k(N) ≤ C_B N/(log N)^B for every B > 0 and all k ≥ 3 — [UniformRelativePatchSource.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean). [PROVEN if the library is sound; it sits in the compiled library]

**Updated bounds table for E_k(N) = log(N / r_k(N))**, as of 2026-11-29. "+O(1)" is suppressed.

| k | Upper bound on E_k (constructions) | Best lower bound on E_k before 6 Oct 2026 | Kernel-checked lower bound (OpenAI Lean, unrefereed) | Paper-only claim (OpenAI Thm 1.1) |
|---|---|---|---|---|
| 3 | ≪ (log N)^{1/2} (Behrend) | ≫ (log N)^{1/6}/log log N (Raghavan, arXiv preprint v3, May 2026). Refereed or older: 1/9 (Bloom–Sisask), 1/12 (Kelley–Meka) | ≫ (log log N)^{1+η}, far weaker than known | ≫ (log N)^{ε_3}, ε_3 unstated; no improvement claimed |
| 4 | ≪ (log N)^{1/2} (Behrend, or O'Bryant with n = 2) | ≫ log log N (Green–Tao: N/(log N)^c) | ≫ (log log N)^{1+η}: **new if sound** | ≫ (log N)^{ε_4} |
| 5–8 | ≪ (log N)^{1/3} (O'Bryant, n = 3) | ≫ (log log N)^{c_k}, c_k < 1 (LSS) | ≫ (log log N)^{1+η}: **new if sound** | ≫ (log N)^{ε_k} |
| 9–16 | ≪ (log N)^{1/4} (n = 4) | LSS | same | same |
| general k | ≪_k (log N)^{1/⌈log₂ k⌉} | LSS (k ≥ 5); Gowers ≫ log log log N for all k | ≫ (log log N)^{1+η_k} | ≫ (log N)^{ε_k} |

### Inferences
- **The window.** Write E_k(N) = (log N)^{θ_k(N)}. Before the release, the proven lower bound for every k ≥ 4 was θ = o(1), with the upper bound 1/⌈log₂ k⌉ coming from constructions. The kernel-checked result keeps θ = o(1). The paper, if correct, lifts the lower bound to ε_k > 0 for every k. Only the paper answers "is log(N/r_k(N)) ≥ (log N)^c for every k?" with yes, and that answer is unverified. For k = 3 the window is [1/6, 1/2], from a preprint and Behrend respectively. [PROVEN for the bookkeeping; the paper claim is UNVERIFIED]
- **r_k/r_{k+1} → 0.**
  - Proving it from bounds needs an upper bound on r_k below a lower bound on r_{k+1}, i.e. an upper-bound exponent for r_k larger than the construction exponent for r_{k+1}.
  - The construction exponent 1/⌈log₂ k⌉ drops only at k = 2^n + 1, i.e. between k = 4 and 5, 8 and 9, and so on. Even the first case, r_4/r_5 → 0, would need E_4 ≫ (log N)^{θ} with θ > 1/3, while the paper claims only a tiny ε_4.
  - For k = 3 vs 4 the construction exponents coincide (1/2), so the method gives nothing even in principle.
  - Nothing changes here. [HEURISTIC]
- **Asymptotic formula and Behrend-sharpness.** These are untouched. All new results are one-sided upper bounds whose exponents sit far below the constructions. No new lower-bound construction appears in the paper or the Lean. [HEURISTIC]
- **A concrete formal lead for #142.**
  - `erdos_142.variants.lower` (r_k = o(N/log N), still tagged `research open` on Formal Conjectures `main`) appears to follow for k ≥ 3 from OpenAI's `QuantitativeDensityBound.logarithmic` with B = 2.
  - For k = 2 it is trivial: any two elements form a 2-term AP, so r_2 ≤ 1.
  - A short bridging lemma between `Set.IsAPOfLengthFree.maxCard` and `OAI.Erdos3.extremalNumber` might be all that is needed.
  - Falsifier: a definitional mismatch, such as a different ground set, counting d = 0, or ℤ vs ℕ.
  - [HEURISTIC — not checked in Lean]
- **Erdős's [Er81] conjecture.** The conjecture r_k ≪_C N/(log N)^C, which the #3 page now calls known for all k ≥ 3, is in the kernel-checked library. This does not depend on the paper's Theorem 1.1. [HEURISTIC, strong]

### Gaps
- No expert has commented on #142-specific implications (gap).
- The one #142 forum comment was not read (gap).
- The Formal Conjectures 142.lean was read at `main`, not at a pinned commit (issue).
- Whether any 2026 work improved the Behrend constant or the O'Bryant/Rankin constructions was not searched in this file (blindspot; outside this note's scope).

---

## Gaps, holes and blindspots

1. **gap**: No human specialist has publicly verified or refereed the 198-page proof of Theorem 1.1. All reported readings are partial, AI-assisted or self-described as unreviewed.
2. **hole**: The trust base for the kernel-checked part is a single kernel (Lean v4.34.1). nanoda is disabled for this challenge, and I found no lean4checker or lean4lean replay. A kernel or Mathlib soundness bug would pass unnoticed.
3. **hole**: I did not build or run any Lean. Kernel acceptance and the `#print axioms` output are taken from third-party reports: oai-math-revised, Plectis-aggregated runs, and erdosproblemaday. One of these deviated from the comparator's strictest setting (compiling in the same workspace).
4. **gap**: ε_k, c_k, C_k, D_k and the Lean's η are not explicit. Nobody has computed them.
5. **gap**: No arXiv or journal version and no named human authors. The full prompts and transcript are not public; only excerpts are.
6. **blindspot**: How much of the paper's §§3–10 (triangular return) exists in Lean at all. Its top-level derivation uses an amplification iteration that the PDF does not contain.
7. **concern**: The formally verified argument corresponds to an unpublished stage (Part I of the reasoning summary), not to the written paper. Readers of the PDF are reading an argument that the formal proof does not certify.
8. **issue**: OpenAI's [CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md) puts a "(Lean)" link right after the quantitative bound, while [docs/159.md](https://github.com/openai/math/blob/main/lean/docs/159.md) says the bound is outside the formal statement and [formalization.yaml](https://github.com/openai/math/blob/main/lean/formalization.yaml) omits the family. Readers can be misled about what is formalized.
9. **gap**: I found no family-specific statements from Tao, Gowers, Green, Sawhney, Sah, Kelley, Meka or Sisask. I did not search the Lean Zulip archive or Mathstodon directly.
10. **blindspot**: The novelty of "triangular polynomial cells" against older structured-increment schemes has not been assessed. Plagiarism or priority accusations against the release exist in general terms; none was found specifically for #159.
11. **gap**: The statement-fidelity sign-off for F1–F3 is pending with the user. I am an AI, and my reading is not independent confirmation.
12. **blindspot**: The intended meaning of erdosproblems.com's current text is not fully known, given the reported status freeze: "formalised proof" on the page versus "open (Lean)" in the database.
13. **gap**: For the tables I relied on the paper's bibliography for most prior bounds (Kelley–Meka, Bloom–Sisask, Green–Tao, LSS, Gowers, Behrend) and did not re-open them. Only Raghavan and O'Bryant were fetched today.

## Contradictions / disputed points

1. **conflict**: *What is proved?* The paper's headline says Theorem 1.1, with exponent (log N)^{ε_k}. The Lean proves r_k ≤ CN exp(−c (log log N)^{1+η}) plus Erdős #3. OpenAI's catalogue juxtaposes "Lean" with the stronger bound. Bloom, docs/159.md, MathVet ("partial") and cert-machine ("NARROWER") agree that the Lean is narrower. Nobody disputes that.
2. **conflict (apparent; resolved)**: cert-machine's "REFUSED" against the other groups' "accepted". Per Plectis, the cert-machine job stopped before the comparator ran, so this is a run failure, not a rejection.
3. **conflict**: erdosproblems.com/3 calls the Lean "a formalised proof of the original conjecture of Erdős", while the community database keeps the informal status "open" with an "open (Lean)" status. Formal Conjectures marks it `research solved`. The three status vocabularies are inconsistent.
4. **conflict (minor)**: Release counts differ by date and source: 722 manuscripts and 372 families (6 Oct), 730 and 375 (24 Nov), "721" (Cambridge feature), "772" (a Proofs and Prompts commenter). Lean-coverage counts also differ: New Scientist gives 162 papers or 235 families; the README says about 42% of top-line results.
5. **conflict (minor)**: The exact shape of the weaker bound. Bloom writes exp(−(log log N)^{1+c_k}) N; Lean writes C·N·exp(−c (log log N)^{1+η}). These are equivalent up to constants for large N.
6. **dispute (norms, not mathematics)**: Whether the community should referee AI "dumps" at all. Proofs and Prompts commenters object to unnamed authors, the absence of journal submission and unpaid refereeing. Bloom and jleng01 prefer to seek a simpler proof.
7. **issue (unverified attribution)**: matweb.cz attributes to Bloom a view that the proofs are very poorly written but probably correct. I could not find the original statement.

## Weird, opposite and distorted angles

- **Verified but "open".** A statement with an accepted kernel-checked proof is listed "open (Lean)" because no human has digested it. "Proved" and "understood" have split into separate statuses, a new category in mathematical bookkeeping.
- **The certificate certifies a ghost.** The kernel-checked proof is (strong inference) the model's earlier, weaker Part I argument, which was never written up. The written 198-page paper argues something stronger that no kernel has seen. The proof that exists is unreadable; the readable text is unproved.
- **Barely over the line.** The verified exponent on log log N is 1+η, plausibly ≤ 8/7. The summability threshold is exactly exponent 1, and LSS sat just below it (c_k < 1). Erdős #3 thus fell with a margin of perhaps 1/7 in an exponent of an iterated logarithm.
- **A weaker theorem is still a new theorem.** Even the "weaker" Lean bound beats every pre-release bound for k ≥ 4 (Green–Tao for k = 4, LSS for k ≥ 5). It also proves Erdős's [Er81] N/(log N)^C conjecture for all k, without the 198 pages.
- **"Quasipolynomial" is quasipolynomial in 1/α, not in N.** Read naively, the title suggests r_k(N) is polynomial-like. In fact the bound N·exp(−c (log N)^{ε_k}) is only a stretched-exponential saving in log N, and for k = 3 it is weaker than what was known in 2023.
- **Opposite reading.** If ε_k is astronomically small, then for every N a physicist could name, LSS's or Green–Tao's bound may be numerically better. The asymptotic win could be invisible in any finite universe. [SPECULATION]
- **The prompt is the hidden co-author.** "Use the previous bounds you have done" (Part II prompt) is a human research direction. Credit to "OpenAI" covers unnamed human problem selection and escalation.
- **Portal to colourings.** For fixed k, the paper and its companion together give exp(c (log r)²) < W_r(k) ≤ exp(A_k (2 + log r)^{A_k}). That is an "exponent of the exponent" window [2, A_k] in log log W / log log r: the same shape of open problem as #142, moved from densities to colourings.
- **Portal to finite fields.** In 𝔽_q^n, cap-set and slice-rank methods give power savings, while Behrend forbids them in [N]. Nothing in this paper narrows that structural gap. It works entirely in the "power-saving impossible" regime. [HEURISTIC]
- **Portal to primes.** Erdős thought #3 the only way to get primes in AP. Here the dense-primes Green–Tao theorem falls out as a corollary (§11.3), reversing the historical order.
- **Game-theoretic angle.** With truth established by Lean, a human's payoff now comes from a *simpler* proof (as Bloom suggests), not from verifying this one. That creates a race to simplify, while the incentive to referee the original 198 pages falls toward zero. [HEURISTIC]
- **Distortion risk in the ecosystem.** AI-run "referee seats", AI-generated digests and AI-run comparator runs make up most of the "independent" checking. Agreement between correlated AI readers is not independent confirmation, and that includes this note.

## Leads not followed (and why)

- **Running comparator, lean4checker or nanoda myself.** Not done: the constraints forbid Mathlib caches and large lake builds. Recommended for a human or a sandboxed machine with the pinned toolchain.
- **Reading §§3–9 and Appendices A–I in full** to check Theorem 2.1, the shift comparison (App. C), constrained sampling (F–H) and relative lifting (I). Not done because of length (about 190 pages) and scope.
- **Formal Conjectures `erdos_142.variants.lower` bridge.** Not attempted. It needs Lean work beyond a static audit. This is the highest-value concrete follow-up for #142 in this note.
- **Tracing the Lean's actual η and the constant K** through `exists_subquadratic_patch_source_of_uniform_relative_lifting`. Not done; it needs deeper code reading or elaboration.
- **The companion papers.** "Quantitative Superexponential Bounds for van der Waerden Numbers" (family 160) and "Monochromatic finite sums and products in the positive integers" (cited in the reasoning summary for cube lifting) were not opened; they are outside the #142 scope.
- **erdosproblems.com/140, its history page, the #142 forum comment and the site FAQ** (status policy). Not opened, to stay within the tool budget. #140's exact statement and its link to the #3 page's "now known for all k ≥ 3" remain unconfirmed.
- **Palomar registry entry for this proof, if any.** Not checked. Reportedly erdosproblems.com links Palomar-registered formalizations; the #3 page links GitHub directly.
- **Lean Zulip archive, Mathstodon, Tao's blog, Quanta.** Only general web searches were done. Tao's general reaction was found; nothing specific to #159.
- **Full erdosproblemaday "seven seats" report, the MathVet review CSV, the plasma-ai/erdosproblems.ai claim page, the OfficeChai article, YouTube explainers, kingy.ai.** Weak sources, only skimmed via search snippets.
- **The Mathlib commit date for `d13f23b…` and the Lean v4.34.1 release notes and known kernel issues.** Not fetched.
- **Raghavan's refereeing status** and any 2026 improvements to Behrend or Rankin constructions. Not searched; they belong to the lower-bound dossier file.
